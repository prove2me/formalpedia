-- Prove2me | solution 1 for OAI.Analysis.PDE.Dirichlet.exists_uniform_moore_second_source_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:01:13.640845+00:00
-- url     : https://prove2.me/submissions/a2f084fb-3986-471b-bc97-59ace12064b0

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UnitInterval
import Definitions.hex_ad.hex_0d.Def_OAIQ538LSB004
import Definitions.hex_91.hex_82.Def_OAIQ538LSB008
import Theorems.hex_04.hex_dc.Thm_OAI_Analysis_PDE_Dirichlet_SecondSourceData_jet_actual
import Theorems.hex_dd.hex_0a.Thm_OAI_Analysis_PDE_Dirichlet_exists_moore_second_source_bound_of_jet

section
-- module Solutions.OAIQ538LS.Moore_Smooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the signed determinant, its differential, and its cofactor,
including at singular matrices. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_skewComplexify_entry {n : ℕ} (k : ℕ∞ω) (i j : Fin n × Fin 2) :
    ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).contDiff.comp
    (contDiff_apply_apply ℝ (Quaternion ℝ) i.1 j.1)

theorem contDiff_mooreDifferential_left (n : ℕ) (k : ℕ∞ω)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ContDiff ℝ k (fun A ↦ mooreDifferential n A D) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffianDifferential n (skewComplexify A) (skewComplexify D))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffianDifferential
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro j _
  exact contDiff_skewComplexify_entry k (σ (j, 0)) (σ (j, 1))

theorem quaternionDualVector_eq (L : Quaternion ℝ →ₗ[ℝ] ℝ) :
    quaternionDualVector L = L 1 • (1 : Quaternion ℝ) +
      L qeI • qeI +
      L qeJ • qeJ +
      L qeK • qeK := by
  ext <;> simp [quaternionDualVector, qeI, qeJ, qeK] <;> rfl

theorem contDiff_rawCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (rawCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [rawCofactor, quaternionDualVector_eq]
  apply quaternionStarCLM.contDiff.comp
  change ContDiff ℝ k (fun A ↦
    mooreDifferential n A (single j i 1) • (1 : Quaternion ℝ) +
      mooreDifferential n A (single j i qeI) • qeI +
      mooreDifferential n A (single j i qeJ) • qeJ +
      mooreDifferential n A (single j i qeK) • qeK)
  exact (((contDiff_mooreDifferential_left n k _).smul contDiff_const).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const) |>.add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)

theorem contDiff_mooreCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (mooreCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ k (fun A ↦ (1 / 2 : ℝ) •
    (rawCofactor n A i j + star (rawCofactor n A j i)))
  have h₁ := (contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) i)) j
  have h₂ := quaternionStarCLM.contDiff.comp
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) j)) i)
  exact (contDiff_const : ContDiff ℝ k (fun _ : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    (1 / 2 : ℝ))).smul (h₁.add h₂)

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Composition
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F G : Type*} [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}

/-- A smooth finite-dimensional coefficient function takes bounded Hölder
fields to bounded Hölder fields. The norm control is uniform on each ball. -/
theorem exists_compose_contDiff_bound {f : F → G} (hf : ContDiff ℝ 1 f)
    (hα : 0 ≤ α) {R : ℝ} (_ : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : HolderMap X F α, ‖a‖ ≤ R →
      ∃ b : HolderMap X G α,
        (∀ x, HolderMap.value b x = f (HolderMap.value a x)) ∧ ‖b‖ ≤ C * (1 + ‖a‖) := by
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : F) R) (isCompact_closedBall (0 : F) R)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  let C : ℝ := max M 0 + L
  have hC : 0 ≤ C := add_nonneg (le_max_right _ _) L.coe_nonneg
  refine ⟨C, hC, ?_⟩
  intro a ha
  have haR (x : X) : HolderMap.value a x ∈ closedBall (0 : F) R := by
    rw [mem_closedBall, dist_zero_right]
    exact (HolderMap.norm_value_le a x).trans ha
  let v : X →ᵇ G := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ f (HolderMap.value a x)) (hf.continuous.comp (HolderMap.value a).continuous) (max M 0)
    (fun x ↦ (hM _ (haR x)).trans (le_max_left _ _))
  have hv (x y : X) : ‖v x - v y‖ ≤ ((L : ℝ) * ‖a‖) * (dist x y) ^ α := by
    calc
      ‖v x - v y‖ = dist (f (HolderMap.value a x)) (f (HolderMap.value a y)) := (dist_eq_norm _ _).symm
      _ ≤ L * dist (HolderMap.value a x) (HolderMap.value a y) := hL.dist_le_mul _ (haR x) _ (haR y)
      _ ≤ L * (‖a‖ * (dist x y) ^ α) := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (HolderMap.norm_sub_le a x y) L.coe_nonneg
      _ = _ := by ring
  let b : HolderMap X G α := HolderMap.ofBounded hα v hv
  refine ⟨b, fun _ ↦ rfl, ?_⟩
  apply HolderMap.norm_le_of_bounds hα (mul_nonneg hC (by positivity))
  · intro x
    have hx : ‖HolderMap.value b x‖ ≤ max M 0 := (hM _ (haR x)).trans (le_max_left _ _)
    have hMC : max M 0 ≤ C := le_add_of_nonneg_right L.coe_nonneg
    exact hx.trans (hMC.trans (le_mul_of_one_le_right hC (by linarith [norm_nonneg a])))
  · intro x y
    have hLC : (L : ℝ) ≤ C := le_add_of_nonneg_left (le_max_right _ _)
    have hnorm : (L : ℝ) * ‖a‖ ≤ C * (1 + ‖a‖) :=
      (mul_le_mul_of_nonneg_right hLC (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC)
    exact (hv x y).trans (mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_DirichletFourthSourceHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative Hölder calculus for finite-jet expressions. Constants are chosen
before the input fields. In particular, differentiating a smooth expression in
lower jets only asks for Hölder bounds on the next jets, not their derivatives. -/

noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X E F G : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}

theorem norm_pair_le (hα : 0 ≤ α) (a : HolderMap X E α) (b : HolderMap X F α) :
    ‖HolderMap.pair a b‖ ≤ max ‖a‖ ‖b‖ := by
  apply HolderMap.norm_le_of_bounds hα (le_trans (norm_nonneg a) (le_max_left _ _))
  · intro x
    rw [HolderMap.value_pair, Prod.norm_def]
    exact max_le_max (HolderMap.norm_value_le a x) (HolderMap.norm_value_le b x)
  · intro x y
    rw [HolderMap.value_pair, HolderMap.value_pair, Prod.norm_def]
    apply max_le
    · exact (HolderMap.norm_sub_le a x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    · exact (HolderMap.norm_sub_le b x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

theorem norm_pair_le_of_le (hα : 0 ≤ α) {a : HolderMap X E α} {b : HolderMap X F α}
    {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖HolderMap.pair a b‖ ≤ R :=
  (HolderMap.norm_pair_le hα a b).trans (max_le ha hb)

attribute [local instance] OAI.Analysis.Normed.Function.Holder.HolderMap.sourceHolderOperatorGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.HolderMap.sourceHolderOperatorSpace
theorem norm_action_le_of_norm_le (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R)
    (a : HolderMap X (E →L[ℝ] F) α) (v : HolderMap X E α)
    (ha : ‖a‖ ≤ R) (hv : ‖v‖ ≤ R) : ‖HolderMap.action hα a v‖ ≤ 2 * R ^ 2 := by
  calc
    _ ≤ 2 * ‖a‖ * ‖v‖ := HolderMap.norm_action_le hα a v
    _ ≤ 2 * R * R := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
      hv (norm_nonneg _) (by positivity)
    _ = _ := by ring

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_Matrix
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped Topology Matrix Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.Normed.Function.Holder

theorem contDiff_mooreRealMatrix (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreRealMatrix (n := n)) := by
  apply contDiff_pi.mpr
  intro p
  apply contDiff_pi.mpr
  intro q
  exact (OAI.Analysis.PDE.Green.realCoefficientCLM OAI.Analysis.Calculus.Quaternion.fourSlots p q).contDiff.comp (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n k)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_CoefficientJet
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual Moore cofactor and its spatial derivative as smooth functions
of the second and third jets, with uniform Hölder bounds on bounded jet sets. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ}
local notation "E" => CoordinateSpace n 4
local notation "H2" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "H3" => (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetCLMGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetCLMSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetMatrixValueGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetMatrixValueSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetSecondSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetThirdGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetThirdSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetMatrixSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetDerivativeGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.coefficientJetDerivativeSpace
theorem contDiff_mooreCoefficientJetMap (k : WithTop ℕ∞) :
    ContDiff ℝ k (mooreCoefficientJetMap (n := n)) :=
  (contDiff_mooreRealMatrix n k).comp (secondJetToQuaternionCLM (m := n) OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff

theorem contDiff_mooreCoefficientDerivativeJetMap (k : WithTop ℕ∞) :
    ContDiff ℝ k (mooreCoefficientDerivativeJetMap (n := n)) := by
  have hd : ContDiff ℝ k (fderiv ℝ (mooreCoefficientJetMap (n := n))) :=
    (contDiff_mooreCoefficientJetMap ⊤).fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  exact (hd.comp contDiff_fst).clm_comp contDiff_snd

theorem mooreCoefficientDerivativeJetMap_actual (u : E → ℝ) (hu : ContDiff ℝ 3 u) (x : E) :
    mooreCoefficientDerivativeJetMap
      (fderiv ℝ (fderiv ℝ u) x, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) =
        fderiv ℝ (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) x := by
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  exact (((contDiff_mooreCoefficientJetMap (n := n) 1).differentiable one_ne_zero _).hasFDerivAt.comp x
    (hH.differentiable one_ne_zero x).hasFDerivAt).fderiv.symm

theorem exists_mooreCoefficient_jet_holder_bound {X : Type*} [MetricSpace X]
    {α R : ℝ} (hα : 0 ≤ α) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X H2 α) (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X H3 α),
      ‖U2‖ ≤ R → ‖U3‖ ≤ R →
      ∃ (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
        (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = mooreCoefficientJetMap (OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x)) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = mooreCoefficientDerivativeJetMap (OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U3 x)) ∧
        ‖A‖ ≤ C ∧ ‖DA‖ ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound (X := X)
    (contDiff_mooreCoefficientJetMap (n := n) 1) hα hR
  obtain ⟨C2, hC2, h2⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound (X := X)
    (contDiff_mooreCoefficientDerivativeJetMap (n := n) 1) hα hR
  refine ⟨(C1 + C2) * (1 + R), by positivity, ?_⟩
  intro U2 U3 hU2 hU3
  obtain ⟨A, hA, hAn⟩ := h1 U2 hU2
  obtain ⟨DA, hDA, hDAn⟩ := h2 (OAI.Analysis.Normed.Function.Holder.HolderMap.pair U2 U3) (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU2 hU3)
  refine ⟨A, DA, hA, ?_, ?_, ?_⟩
  · intro x
    simpa only [OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair] using hDA x
  · exact hAn.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  · apply hDAn.trans
    exact mul_le_mul (by linarith) (by linarith [OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU2 hU3])
      (by positivity) (by positivity)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_CoefficientActual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
local notation "E" => CoordinateSpace n 4
attribute [local instance] coefficientJetMatrixValueGroup coefficientJetMatrixValueSpace
  coefficientJetFirstGroup coefficientJetFirstSpace coefficientJetSecondGroup coefficientJetSecondSpace
  coefficientJetThirdGroup coefficientJetThirdSpace coefficientJetMatrixGroup coefficientJetMatrixSpace

/-- The smooth finite-jet bounds applied to actual potential derivatives. -/
theorem exists_actual_mooreCoefficient_jet_holder_bound {R : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → ℝ), ContDiff ℝ 3 u → ∀ (ι : X → E)
      (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
      (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α),
      ‖U2‖ ≤ R → ‖U3‖ ≤ R →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x = fderiv ℝ (fderiv ℝ u) (ι x)) →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (ι x)) →
      ∃ (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
        (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (ι x))) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ
          (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) (ι x)) ∧
        ‖A‖ ≤ C ∧ ‖DA‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := exists_mooreCoefficient_jet_holder_bound (n := n) (X := X) hα hR
  refine ⟨C,hC,?_⟩
  intro u hu ι U2 U3 hU2 hU3 eU2 eU3
  obtain ⟨A,DA,eA,eDA,nA,nDA⟩ := hbound U2 U3 hU2 hU3
  refine ⟨A,DA,?_,?_,nA,nDA⟩
  · intro x
    rw [eA x,eU2 x,mooreCoefficientJetMap_actual]
  · intro x
    rw [eDA x,eU2 x,eU3 x,mooreCoefficientDerivativeJetMap_actual u hu]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_SourceBound
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform bounds for the twice-tangential source from bounded lower jets. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {I X : Type} [Fintype I] [DecidableEq I] [MetricSpace X] {α : ℝ}
local notation "E" => EuclideanSpace ℝ I

attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixValueGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixValueSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar2Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar3Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar3Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector2Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector3Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector3Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundRestGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundRestSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFullGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFullSpace
local instance sourceBoundScalar1Proper_r3502c8_1 : ProperSpace (E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar2Proper_r3502c8_1 : ProperSpace (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar3Proper_r3502c8_1 : ProperSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundVector1Proper_r3502c8_1 : ProperSpace (E →L[ℝ] E) := inferInstance
local instance sourceBoundVector2Proper_r3502c8_1 : ProperSpace (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceBoundMatrixProper_r3502c8_1 : ProperSpace (E →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (ProperSpace (E →L[ℝ] (I → I → ℝ)))
local instance sourceBoundFirstProper_r3502c8_1 : ProperSpace (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
local instance sourceBoundRestProper_r3502c8_1 : ProperSpace (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance sourceBoundFullProper_r3502c8_1 : ProperSpace (SecondFieldSourceJet I) := inferInstance
omit [DecidableEq I] in
theorem norm_firstFieldJetHolder_le (hα : 0 ≤ α) {R : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X E α)
    (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (hA : ‖A‖ ≤ R) (hU1 : ‖U1‖ ≤ R) (hU2 : ‖U2‖ ≤ R) (hT0 : ‖T0‖ ≤ R)
    (hT1 : ‖T1‖ ≤ R) (hT2 : ‖T2‖ ≤ R) (hF1 : ‖F1‖ ≤ R) :
    ‖firstFieldJetHolder A U1 U2 T0 T1 T2 F1‖ ≤ R :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα
    (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hA hU1) (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU2 hT0))
    (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hT1 hT2) hF1)

omit [DecidableEq I] in
theorem norm_secondFieldJetHolder_le (hα : 0 ≤ α) {R : ℝ} (hR : 1 ≤ R)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] Matrix I I ℝ) α)
    (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (T3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (S0 : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (S1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (S2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (F2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (hA : ‖A‖ ≤ R) (hDA : ‖DA‖ ≤ R) (hU1 : ‖U1‖ ≤ R) (hU2 : ‖U2‖ ≤ R)
    (hU3 : ‖U3‖ ≤ R) (hT0 : ‖T0‖ ≤ R) (hT1 : ‖T1‖ ≤ R) (hT2 : ‖T2‖ ≤ R)
    (hT3 : ‖T3‖ ≤ R) (hS0 : ‖S0‖ ≤ R) (hS1 : ‖S1‖ ≤ R) (hS2 : ‖S2‖ ≤ R)
    (hF1 : ‖F1‖ ≤ R) (hF2 : ‖F2‖ ≤ R) :
    ‖secondFieldJetHolder hα A DA U1 U2 U3 T0 T1 T2 T3 S0 S1 S2 F1 F2‖ ≤ 2 * R ^ 2 := by
  have hR0 : 0 ≤ R := le_trans (by norm_num) hR
  have hRR : R ≤ 2 * R ^ 2 := by nlinarith
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα
  · apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα
    · exact (norm_firstFieldJetHolder_le hα A U1 U2 T0 T1 T2 F1
        hA hU1 hU2 hT0 hT1 hT2 hF1).trans hRR
    · have h1 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 DA S0 hDA hS0
      have h2 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 U2 S0 hU2 hS0
      have h3 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 U3 S0 hU3 hS0
      have h4 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 T1 S0 hT1 hS0
      have h5 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 T2 S0 hT2 hS0
      have h6 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 T3 S0 hT3 hS0
      have h7 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 F2 S0 hF2 hS0
      exact norm_firstFieldJetHolder_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα DA S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U2 S0)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U3 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T1 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T2 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T3 S0)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα F2 S0) h1 h2 h3 h4 h5 h6 h7
  · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU3 hDA)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hS0 (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hS1 hS2))).trans hRR

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_SourceUniform
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform control of the genuine second tangent source by lower jets only. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
local notation "E" => CoordinateSpace n 4
attribute [local instance] sourceBoundMatrixValueGroup sourceBoundMatrixValueSpace
  sourceBoundScalar1Group sourceBoundScalar1Space sourceBoundScalar2Group sourceBoundScalar2Space
  sourceBoundScalar3Group sourceBoundScalar3Space sourceBoundVector1Group sourceBoundVector1Space
  sourceBoundVector2Group sourceBoundVector2Space sourceBoundVector3Group sourceBoundVector3Space
  sourceBoundMatrixGroup sourceBoundMatrixSpace sourceBoundFirstGroup sourceBoundFirstSpace
  sourceBoundRestGroup sourceBoundRestSpace sourceBoundFullGroup sourceBoundFullSpace

attribute [local instance] suG1 suS1
attribute [local instance] suG2 suS2
attribute [local instance] suG3 suS3
attribute [local instance] suV1 suW1
attribute [local instance] suV2 suW2
attribute [local instance] suV3 suW3

theorem SecondSourceData.Bounded.mono {a : SecondSourceData n X α} {R Q : ℝ}
    (h : a.Bounded R) (hRQ : R ≤ Q) : a.Bounded Q := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact ⟨h1.trans hRQ,h2.trans hRQ,h3.trans hRQ,h4.trans hRQ,h5.trans hRQ,h6.trans hRQ,
    h7.trans hRQ,h8.trans hRQ,h9.trans hRQ,h10.trans hRQ,h11.trans hRQ,h12.trans hRQ⟩

theorem SecondSourceData.norm_jet_le (a : SecondSourceData n X α) (hα : 0 ≤ α)
    {Q : ℝ} (hQ : 1 ≤ Q) (ha : a.Bounded Q)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (hA : ‖A‖ ≤ Q) (hDA : ‖DA‖ ≤ Q) : ‖a.jet hα A DA‖ ≤ 2*Q^2 := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact norm_secondFieldJetHolder_le hα hQ A DA a.U1 a.U2 a.U3 a.T0 a.T1 a.T2 a.T3
    a.S0 a.S1 a.S2 a.F1 a.F2 hA hDA h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

/-- The constant is chosen before the potential, forcing and tangent fields.
The potential is controlled only through its first three actual derivatives. -/
theorem exists_uniform_moore_second_source_bound_oai (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u f : E → ℝ) (T S : E → E),
      ContDiff ℝ 3 u → ContDiff ℝ 2 f → ContDiff ℝ 3 T → ∀ (ι : X → E)
      (a : SecondSourceData n X α), a.Bounded R → a.Realizes u f T S ι →
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreSecondFieldForcing u f T S (ι x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨B,hB,hcoef⟩ := exists_actual_mooreCoefficient_jet_holder_bound (n := n) (X := X) hα hR
  let Q := 1 + R + B
  have hQ : 1 ≤ Q := by dsimp [Q] <;> linarith
  have hRQ : R ≤ Q := by dsimp [Q] <;> linarith
  have hBQ : B ≤ Q := by dsimp [Q] <;> linarith
  obtain ⟨C,hC,hsource⟩ := exists_moore_second_source_bound_of_jet (n := n) (X := X)
    hα (show 0 ≤ 2 * Q^2 by positivity)
  refine ⟨C,hC,?_⟩
  intro u f T S hu hf hT ι a ha ea
  obtain ⟨A,DA,eA,eDA,hA,hDA⟩ :=
    hcoef u hu ι a.U2 a.U3 ha.2.1 ha.2.2.1 ea.2.1 ea.2.2.1
  exact hsource u f T S hu hf hT ι (a.jet hα A DA)
    (a.norm_jet_le hα hQ (ha.mono hRQ) A DA (hA.trans hBQ) (hDA.trans hBQ))
    (a.jet_actual hα u f T S ι ea A DA eA eDA)

end OAI.Analysis.PDE.Dirichlet
end
end

theorem solution : type_of% @OAI.Analysis.PDE.Dirichlet.exists_uniform_moore_second_source_bound_oai := @OAI.Analysis.PDE.Dirichlet.exists_uniform_moore_second_source_bound_oai
