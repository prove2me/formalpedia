-- Prove2me | solution 1 for OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_tangent_C2Holder_of_classical_estimate
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:02:30.004269+00:00
-- url     : https://prove2.me/submissions/2661da69-2829-470e-bb47-fde75d5c5ca5

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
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
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.Data.Pi.Interval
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
import Mathlib.MeasureTheory.Function.Floor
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
import Theorems.hex_a1.hex_81.Thm_OAI_Analysis_PDE_Schauder_InteriorThirdPathData_uniform_second_background_forcing_half

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Hessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix

theorem quaternionHessian_isHermitian {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiffAt ℝ 2 f x) :
    (quaternionHessian e f x).IsHermitian :=
  OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian e _ (realHessian_isSymm hf)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_ThirdDerivatives
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual third Fréchet derivatives and the derivative of the quaternionic Hessian. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.Analysis.PDE.Dirichlet
open scoped Matrix Matrix.Norms.Elementwise

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

theorem fderiv_second_apply (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp

end General

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Moore_Cofactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine quaternionic Hermitian cofactor matrix representing the first
variation, and its positivity on the closed positive cone. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped MatrixOrder ComplexOrder

theorem quaternionDualVector_apply (L : Quaternion ℝ →ₗ[ℝ] ℝ) (q : Quaternion ℝ) :
    (star (quaternionDualVector L) * q).re = L q := by
  have hq : q = q.re • (1 : Quaternion ℝ) + q.imI • ⟨0, 1, 0, 0⟩ +
      q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩ := by
    ext <;> simp
  have hL : L q = q.re * L 1 + q.imI * L ⟨0, 1, 0, 0⟩ +
      q.imJ * L ⟨0, 0, 1, 0⟩ + q.imK * L ⟨0, 0, 0, 1⟩ := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hL]
  simp [quaternionDualVector]
  ring

theorem quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (s.sum f).re = s.sum (fun i ↦ (f i).re) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem realTrace_mul_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A * B) = realTrace (B * A) := by
  change (∑ i, (A * B) i i).re = (∑ i, (B * A) i i).re
  simpa only [quaternion_re_sum] using quaternionRealTrace_mul_comm n A B

theorem realTrace_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace Aᴴ = realTrace A := by
  simp [realTrace, Matrix.trace_conjTranspose]

theorem realTrace_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A + B) = realTrace A + realTrace B := by simp [realTrace]

theorem realTrace_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (c • A) = c * realTrace A := by simp [realTrace]

theorem rawCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (rawCofactor n A * D) = mooreDifferential n A D := by
  change (∑ i, (rawCofactor n A * D) i i).re = mooreDifferentialLinear n A D
  conv_rhs => rw [Matrix.matrix_eq_sum_single D]
  simp only [map_sum, quaternion_re_sum, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact quaternionDualVector_apply ((mooreDifferentialLinear n A).comp (quaternionEntryLinear i j))
    (D i j)

theorem realTrace_star_left {n : ℕ} (C D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (Cᴴ * D) = realTrace (C * D) := by
  have hDe : Dᴴ = D := hD
  calc
    realTrace (Cᴴ * D) = realTrace (D * C)ᴴ := by rw [Matrix.conjTranspose_mul, hDe]
    _ = realTrace (D * C) := realTrace_conjTranspose _
    _ = realTrace (C * D) := realTrace_mul_comm _ _

theorem mooreCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (mooreCofactor n A * D) = mooreDifferential n A D := by
  rw [mooreCofactor, Matrix.smul_mul, Matrix.add_mul, realTrace_smul, realTrace_add,
    realTrace_star_left _ _ hD, rawCofactor_pairing]
  ring

theorem quaternion_re_mul_comm (p q : Quaternion ℝ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring

end OAI.LinearAlgebra.Moore
end
end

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
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Derivative
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

section Directional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_directionalDerivative {f : E → F} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (directionalDerivative f v) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

theorem directionalDerivative_twice {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold directionalDerivative
  rw [fderiv_clm_apply (hD x) (differentiableAt_const w)]
  simp

theorem directionalDerivative_comm {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      directionalDerivative (directionalDerivative f v) w x := by
  rw [directionalDerivative_twice hf, directionalDerivative_twice hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

theorem directionalDerivative_triple_comm {f : E → F} (hf : ContDiff ℝ 3 f) (v i j x : E) :
    directionalDerivative (directionalDerivative (directionalDerivative f j) i) v x =
      directionalDerivative (directionalDerivative (directionalDerivative f v) j) i x := by
  have hj : ContDiff ℝ 2 (directionalDerivative f j) := contDiff_directionalDerivative hf (by norm_num) j
  rw [directionalDerivative_comm hj]
  have heq : directionalDerivative (directionalDerivative f j) v =
      directionalDerivative (directionalDerivative f v) j := by
    funext y
    exact directionalDerivative_comm (hf.of_le (by norm_num)) v j y
  rw [heq]

theorem hasDerivAt_directional_path {f : E → F} (hf : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (directionalDerivative f v (x + t • v)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  exact (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl

end Directional

theorem realHessian_eq_directional {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) (i j : Fin n × Fin s) :
    realHessian f x i j = directionalDerivative
      (directionalDerivative f (coordinateVector j)) (coordinateVector i) x :=
  (directionalDerivative_twice hf _ _ _).symm

theorem hasDerivAt_realHessian_path {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s) (t : ℝ) (i j : Fin n × Fin s) :
    HasDerivAt (fun a : ℝ ↦ realHessian f (x + a • v) i j)
      (realHessian (directionalDerivative f v) (x + t • v) i j) t := by
  have hj : ContDiff ℝ 2 (directionalDerivative f (coordinateVector j)) :=
    contDiff_directionalDerivative hf (by norm_num) _
  have hji : ContDiff ℝ 1 (directionalDerivative (directionalDerivative f (coordinateVector j)) (coordinateVector i)) :=
    contDiff_directionalDerivative hj (by norm_num) _
  have hpath := hasDerivAt_directional_path (hji.differentiable (by norm_num)) x v t
  rw [directionalDerivative_triple_comm hf] at hpath
  have hv : ContDiff ℝ 2 (directionalDerivative f v) := contDiff_directionalDerivative hf (by norm_num) v
  simpa only [realHessian_eq_directional (hf.of_le (by norm_num)), realHessian_eq_directional hv] using hpath

theorem hasDerivAt_quaternionHessian_path {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun a : ℝ ↦ quaternionHessian e f (x + a • v) i j)
      (quaternionHessian e (directionalDerivative f v) (x + t • v) i j) t := by
  unfold quaternionHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  convert HasDerivAt.sum
    (u := Finset.univ) (fun α _ ↦ HasDerivAt.sum (u := Finset.univ)
      (fun β _ ↦ (hasDerivAt_realHessian_path hf x v t (i, α) (j, β)).smul_const (e α * star (e β)))) using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  simp only [Finset.sum_apply]

theorem hasDerivAt_mooreHessian_path {n : ℕ} {f : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n 4) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f (x + a • v)))
      (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) (x + t • v)) t :=
  OAI.LinearAlgebra.Moore.hasDerivAt_mooreDet_path n _ _ t (hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hf x v t)

/-- Differentiating an actual local Monge–Ampère equation gives its actual
linearized equation, including commutation of the third derivatives. -/
theorem mooreLinearization_directional_eq {n : ℕ} {f F : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {x : CoordinateSpace n 4} (v : CoordinateSpace n 4)
    (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y)) =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) x =
      directionalDerivative F v x := by
  have hc : Continuous (fun a : ℝ ↦ x + a • v) := by fun_prop
  have ht : Tendsto (fun a : ℝ ↦ x + a • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hD := (hasDerivAt_mooreHessian_path hf x v 0).congr_of_eventuallyEq (heq.comp_tendsto ht).symm
  have hFx : DifferentiableAt ℝ F (x + (0 : ℝ) • v) := by simpa using hF
  have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hFD := hFx.hasFDerivAt.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, directionalDerivative] using hD.unique hFD

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_AffineField
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_affineDerivative {f : E → ℝ} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (e : E) (A : E →L[ℝ] E) :
    ContDiff ℝ m (affineDerivative f e A) :=
  (hf.fderiv_right hmn).clm_apply (contDiff_const.add A.contDiff)

theorem directionalDerivative_affineDerivative {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (e : E) (A : E →L[ℝ] E) (v x : E) :
    directionalDerivative (affineDerivative f e A) v x =
      fderiv ℝ f x (A v) + (fderiv ℝ (fderiv ℝ f) x v) (e + A x) := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  unfold directionalDerivative affineDerivative
  rw [fderiv_clm_apply (hD x) (hX x)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

/-- The exact second-derivative commutator for a local affine vector field.
This is the calculus input to the rigid-motion mixed boundary estimate. -/
theorem hessian_affineDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e : E) (A : E →L[ℝ] E) (v w x : E) :
    (fderiv ℝ (fderiv ℝ (affineDerivative f e A)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) (e + A x) +
        (fderiv ℝ (fderiv ℝ f) x v) (A w) +
        (fderiv ℝ (fderiv ℝ f) x w) (A v) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hXf : ContDiff ℝ 2 (affineDerivative f e A) := contDiff_affineDerivative hf (by norm_num) e A
  have hD1 := (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y ↦ fderiv ℝ f y (A w)) :=
    hD1.clm_apply (differentiable_const (A w))
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  have hfirst : directionalDerivative (affineDerivative f e A) w =
      fun y ↦ fderiv ℝ f y (A w) + (fderiv ℝ (fderiv ℝ f) y w) (e + A y) := by
    funext y
    exact directionalDerivative_affineDerivative hf2 e A w y
  rw [← directionalDerivative_twice hXf v w x, hfirst]
  unfold directionalDerivative
  have hadd : fderiv ℝ (fun y ↦ fderiv ℝ f y (A w) +
      (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (A w)) x +
        fderiv ℝ (fun y ↦ (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x :=
    ((hQ x).hasFDerivAt.add ((hP x).clm_apply (hX x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (differentiableAt_const (A w)),
    fderiv_clm_apply (hP x) (hX x),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm]

/-- Constant-direction differentiation is the zero-linear-part case. -/
theorem hessian_directionalDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e v w x : E) :
    (fderiv ℝ (fderiv ℝ (directionalDerivative f e)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) e := by
  have heq : affineDerivative f e 0 = directionalDerivative f e := by
    funext y
    simp [affineDerivative, directionalDerivative]
  have h := hessian_affineDerivative hf e 0 v w x
  rw [heq] at h
  simpa using h

end Calculus
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LevelSet
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem real_linear_form_range_top (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : g.range = ⊤ := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative g hg
  apply LinearMap.range_eq_top.mpr
  intro t
  refine ⟨(t / g w) • w, ?_⟩
  change g ((t / g w) • w) = t
  simp only [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hw.ne

/-- The derivative of a function vanishing on a regular level set kills every
tangent vector. The tangent parametrization is supplied by the implicit
function theorem, rather than assumed. -/
theorem level_set_derivative_zero [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} {r' : E →L[ℝ] ℝ} {f : E → F} {f' : E →L[ℝ] F} {x v : E}
    (hr : HasStrictFDerivAt r r' x) (hrne : r' ≠ 0)
    (hf : HasFDerivAt f f' x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → f y = 0) (hv : r' v = 0) : f' v = 0 := by
  let hsurj := real_linear_form_range_top r' hrne
  let I : r'.ker → E := hr.implicitFunction r r' hsurj (r x)
  have hIx : I 0 = x := hr.implicitFunction_apply_image hsurj
  have hI : HasFDerivAt I r'.ker.subtypeL 0 := (hr.to_implicitFunction hsurj).hasFDerivAt
  have hIt : Tendsto I (𝓝 0) (𝓝 x) := hIx ▸ hI.continuousAt.tendsto
  have hp : Tendsto (fun z : r'.ker ↦ (r x, z)) (𝓝 0) (𝓝 (r x, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hlevel : ∀ᶠ z : r'.ker in 𝓝 0, r (I z) = r x :=
    hp.eventually (hr.map_implicitFunction_eq hsurj)
  have heq : (fun z : r'.ker ↦ f (I z)) =ᶠ[𝓝 0] (fun _ ↦ (0 : F)) := by
    filter_upwards [hIt.eventually hzero, hlevel] with z hz hl
    exact hz hl
  have hfI : HasFDerivAt f f' (I 0) := by simpa only [hIx] using hf
  have hcomp : HasFDerivAt (fun z ↦ f (I z)) (f'.comp r'.ker.subtypeL) 0 := hfI.comp 0 hI
  have hder : f'.comp r'.ker.subtypeL = 0 := by
    rw [← hcomp.fderiv, heq.fderiv_eq]
    simp
  have heval := congrArg (fun L : r'.ker →L[ℝ] F ↦ L ⟨v, hv⟩) hder
  simpa using heval

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Real coefficient contractions for the quaternionic Green identities. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

theorem quaternion_re_triple_cycle (p q r : Quaternion ℝ) :
    (p * (q * r)).re = (r * p * q).re := by
  rw [← mul_assoc, OAI.LinearAlgebra.Moore.quaternion_re_mul_comm]
  rw [mul_assoc]

theorem realTrace_hessianMap_transpose {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.Calculus.Quaternion.hessianMap e H) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * H q p := by
  simp only [OAI.LinearAlgebra.Moore.realTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.hessianMap,
    Finset.mul_sum, mul_smul_comm, OAI.LinearAlgebra.Moore.quaternion_re_sum, Quaternion.re_smul,
    OAI.Analysis.Calculus.Quaternion.realCoefficients, Fintype.sum_prod_type, quaternion_re_triple_cycle]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, ∑ α, ∑ β, H (j, α) (i, β) * (star (e β) * A i j * e α).re) =
        ∑ j, ∑ β, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ β, ∑ j, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re :=
      Finset.sum_comm
    _ = _ := by simp_rw [mul_comm]

theorem realTrace_hessianMap {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (hH : H.IsSymm) :
    OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.Calculus.Quaternion.hessianMap e H) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * H p q := by
  rw [realTrace_hessianMap_transpose]
  have he (p q : Fin n × Fin s) : H q p = H p q := congrFun (congrFun hH p) q
  simp_rw [he]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenCofactor
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual quaternionic cofactor Green identity for compactly supported tests. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem contDiff_quaternionHessian_one {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 1 (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hH : ContDiff ℝ 1 (OAI.Analysis.PDE.Dirichlet.realHessian ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (OAI.Analysis.Calculus.Quaternion.hessianCLM e).contDiff.comp hH

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_Divergence
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace _root_.MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.PDE.Elliptic

theorem mooreRealMatrix_linearization_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {w : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hw : ContDiffAt ℝ 2 w x) :
    indexedNondivergenceOperator (fun y ↦ mooreRealMatrix (A y)) w x =
      mooreLinearization A w x := by
  change (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.LinearAlgebra.Moore.mooreCofactor n (A x)) p q *
    realHessian w x p q) = _
  rw [← OAI.Analysis.PDE.Green.realTrace_hessianMap _ OAI.Analysis.Calculus.Quaternion.fourSlots _ (realHessian_isSymm hw)]
  exact OAI.LinearAlgebra.Moore.mooreCofactor_pairing n (A x) _ (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hw)

end OAI.Analysis.PDE.Dirichlet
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
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Stability
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative stability of the actual Newtonian solution and its first two derivatives. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem second_fderiv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.sub
      (hg.differentiable (by norm_num) y).hasFDerivAt).fderiv
  rw [he]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.sub
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_HolderComponents
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Finite directional Hölder estimates control the full derivative tensor. -/

noncomputable section
open Set Metric
open scoped Topology ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet

theorem third_derivative_directional_hessian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v = fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x := by
  ext i j
  have he : OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u j) i =
      fun y => fderiv ℝ (fderiv ℝ u) y i j := by
    funext y
    exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (hu.of_le (by norm_num)) i j y
  have ht := OAI.Analysis.PDE.Dirichlet.directionalDerivative_triple_comm hu v i j x
  rw [he, OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) v)] at ht
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y i j) x v = _ at ht
  rwa [OAI.Analysis.Calculus.Quaternion.fderiv_second_apply hu.contDiffAt v i j] at ht

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_Equation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact differentiated equations used in the fourth-order bootstrap. -/

noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

private theorem directional_sum {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] (a : I → E → ℝ) (v x : E)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) :
    directionalDerivative (fun y => ∑ i, a i y) v x =
      ∑ i, directionalDerivative (a i) v x := by
  unfold directionalDerivative
  have he : (fun y => ∑ i, a i y) = ∑ i, a i := by
    funext y
    simp only [Finset.sum_apply]
  rw [he]
  simpa only [Finset.sum_apply, sum_apply] using
    congrArg (fun L : E →L[ℝ] ℝ => L v) (fderiv_sum (u := Finset.univ) (fun i _ => ha i))

private theorem directional_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E → ℝ) (v x : E) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    directionalDerivative (fun y => a y * b y) v x =
      a x * directionalDerivative b v x + directionalDerivative a v x * b x := by
  unfold directionalDerivative
  change (fderiv ℝ (a * b) x) v = _
  rw [fderiv_mul ha hb]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

attribute [local instance] OAI.Analysis.PDE.Dirichlet.fourthEquationFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.fourthEquationFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.fourthEquationSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.fourthEquationSecondSpace
/-- Differentiation of the actual coefficient-contracted Hessian. -/
theorem indexedNondivergence_directional {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) (v x : EuclideanSpace ℝ I) :
    directionalDerivative (indexedNondivergenceOperator A u) v x =
      indexedNondivergenceOperator A (directionalDerivative u v) x +
      indexedNondivergenceOperator
        (fun y i j => directionalDerivative (fun z => A z i j) v y) u x := by
  have hentry (i j : I) : ContDiff ℝ 1 (fun y => A y i j) :=
    (contDiff_pi.mp (contDiff_pi.mp hA i)) j
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hh (i j : I) : ContDiff ℝ 1 (fun y => fderiv ℝ (fderiv ℝ u) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    (hH.clm_apply contDiff_const).clm_apply contDiff_const
  unfold indexedNondivergenceOperator
  rw [directional_sum _ v x (fun i =>
    (ContDiff.sum (fun j _ => (hentry i j).mul (hh i j))).differentiable one_ne_zero x)]
  simp_rw [directional_sum _ v x (fun j =>
    ((hentry _ j).mul (hh _ j)).differentiable one_ne_zero x)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [directional_mul _ _ v x ((hentry i j).differentiable one_ne_zero x)
    ((hh i j).differentiable one_ne_zero x)]
  congr 1
  congr 1
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x v = _
  rw [OAI.Analysis.Calculus.Quaternion.fderiv_second_apply hu.contDiffAt,
    OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FieldCalculus
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Dirichlet.firstFieldExpression_jet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact second-order commutator for a variable tangent vector field. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet InnerProductSpace

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_fieldDerivative {u : E → ℝ} {T : E → E} {m n : WithTop ENat}
    (hu : ContDiff ℝ n u) (hT : ContDiff ℝ m T) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (fieldDerivative u T) :=
  (hu.fderiv_right hmn).clm_apply hT

theorem directionalDerivative_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (v x : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (fieldDerivative u T) v x =
      fderiv ℝ u x (fderiv ℝ T x v) + fderiv ℝ (fderiv ℝ u) x v (T x) := by
  unfold OAI.Analysis.PDE.Dirichlet.directionalDerivative fieldDerivative
  rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x) (hT x)]
  rfl

theorem hessian_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (v w x : E) :
    fderiv ℝ (fderiv ℝ (fieldDerivative u T)) x v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w (T x) +
      fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ T x w) +
      fderiv ℝ (fderiv ℝ u) x w (fderiv ℝ T x v) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x v w) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf : ContDiff ℝ 2 (fieldDerivative u T) := contDiff_fieldDerivative hu hT (by norm_num)
  have hD1 := (hu.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDT := (hT.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y => fderiv ℝ T y w) :=
    hDT.clm_apply (differentiable_const w)
  have hfirst : OAI.Analysis.PDE.Dirichlet.directionalDerivative (fieldDerivative u T) w =
      fun y => fderiv ℝ u y (fderiv ℝ T y w) + fderiv ℝ (fderiv ℝ u) y w (T y) :=
    funext (directionalDerivative_fieldDerivative hu2 (hT.differentiable (by norm_num)) w)
  have hconst : fderiv ℝ (fun _ : E => w) x = 0 := by
    simp
  rw [← OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hf v w x, hfirst]
  unfold OAI.Analysis.PDE.Dirichlet.directionalDerivative
  have hadd : fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w) +
      fderiv ℝ (fderiv ℝ u) y w (T y)) x =
      fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w)) x +
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w (T y)) x :=
    (((hD1 x).clm_apply (hQ x)).hasFDerivAt.add
      ((hP x).clm_apply (hT.differentiable (by norm_num) x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (hQ x), fderiv_clm_apply (hP x) (hT.differentiable (by norm_num) x),
    fderiv_clm_apply (hDT x) (differentiableAt_const w),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [hconst, ContinuousLinearMap.comp_zero, zero_add, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm, add_assoc]

end Calculus

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_FieldEquation
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.firstFieldExpression_jet _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Two variable-field derivatives of the actual Moore equation. The source
is expressed using at most third derivatives of the potential. -/

noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

section Indexed
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem indexed_field_correction (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : EuclideanSpace ℝ I) :
    indexedNondivergenceOperator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) x =
      indexedNondivergenceOperator A (directionalDerivative u (T x)) x +
        indexedFieldCorrection A u T x := by
  unfold indexedNondivergenceOperator indexedFieldCorrection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT, hessian_directionalDerivative hu]
  ring

theorem indexed_field_equation (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u f : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T)
    (x : EuclideanSpace ℝ I) (heq : indexedNondivergenceOperator A u =ᶠ[𝓝 x] f) :
    indexedNondivergenceOperator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) x =
      OAI.Analysis.PDE.Elliptic.fieldDerivative f T x + indexedFieldCommutator A u T x := by
  have hd := congrArg (fun L : EuclideanSpace ℝ I →L[ℝ] ℝ => L (T x))
    (heq.fderiv_eq (𝕜 := ℝ))
  change directionalDerivative (indexedNondivergenceOperator A u) (T x) x = _ at hd
  rw [indexedNondivergence_directional A u hA hu] at hd
  have hc := indexed_field_correction A u T hu hT x
  have ht : indexedNondivergenceOperator
      (fun y i j => directionalDerivative (fun z => A z i j) (T x) y) u x =
      indexedNondivergenceOperator
        (fun y i j => OAI.Analysis.PDE.Elliptic.fieldDerivative (fun z => A z i j) T y) u x := rfl
  rw [ht] at hd
  unfold indexedFieldCommutator
  change _ = OAI.Analysis.PDE.Elliptic.fieldDerivative f T x at hd
  linarith

end Indexed

theorem moore_first_field_equation {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T)
    (x : CoordinateSpace n 4) (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    indexedNondivergenceOperator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) x = mooreFirstFieldForcing u f T x := by
  rw [indexed_field_correction _ u T hu hT x]
  unfold mooreFirstFieldForcing
  congr 1
  rw [mooreRealMatrix_linearization_at _
    (contDiff_directionalDerivative hu (m := 2) (by norm_num) (T x)).contDiffAt]
  exact mooreLinearization_directional_eq hu (T x) hf heq

theorem moore_second_field_equation {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hf : ContDiff ℝ 1 f) (x : CoordinateSpace n 4)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    indexedNondivergenceOperator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S) x = mooreSecondFieldForcing u f T S x := by
  apply indexed_field_equation
    (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) (OAI.Analysis.PDE.Elliptic.fieldDerivative u T)
    (mooreFirstFieldForcing u f T) S
    ((contDiff_mooreRealMatrix n 1).comp
      (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots (hu.of_le (by norm_num))))
    (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hu hT (by norm_num)) hS x
  filter_upwards [heq.eventuallyEq_nhds] with y hy
  exact moore_first_field_equation u f T (hu.of_le (by norm_num))
    (hT.of_le (by norm_num)) y (hf.differentiable one_ne_zero y) hy

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_FieldPeriodic
attribute [-simp] _root_.OAI.Analysis.PDE.Dirichlet.firstFieldExpression_jet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Periodic second tangent derivatives have genuine Hölder forcing without
assuming Hölder regularity of the fourth derivative. -/

noncomputable section
open Set Module Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
theorem LatticePeriodic.fieldDerivative {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {u : E → ℝ} {T : E → E} (hu : LatticePeriodic e b u) (hT : LatticePeriodic e b T) :
    LatticePeriodic e b (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) := by
  intro x l
  unfold OAI.Analysis.PDE.Elliptic.fieldDerivative
  rw [hu.fderiv x l, hT x l]

theorem fieldDerivative_zero_on_level [CompleteSpace E]
    {r u : E → ℝ} {T : E → E} (hr : ContDiff ℝ 1 r) (hu : Differentiable ℝ u)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (hT : ∀ x, r x = 0 → fderiv ℝ r x (T x) = 0)
    {x : E} (hx : r x = 0) : OAI.Analysis.PDE.Elliptic.fieldDerivative u T x = 0 := by
  apply level_set_derivative_zero (hr.contDiffAt.hasStrictFDerivAt one_ne_zero)
    (hreg x hx) (hu x).hasFDerivAt
  · filter_upwards [] with y hy
    exact hzero y (hy.trans hx)
  · exact hT x hx

theorem twice_fieldDerivative_zero_on_level [CompleteSpace E]
    {r u : E → ℝ} {T S : E → E} (hr : ContDiff ℝ 1 r) (hu : ContDiff ℝ 2 u)
    (hTc : ContDiff ℝ 1 T) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (hT : ∀ x, r x = 0 → fderiv ℝ r x (T x) = 0)
    (hS : ∀ x, r x = 0 → fderiv ℝ r x (S x) = 0)
    {x : E} (hx : r x = 0) :
    OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x = 0 := by
  apply fieldDerivative_zero_on_level hr
    ((OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hu hTc (by norm_num)).differentiable one_ne_zero) hreg
    (fun y hy => fieldDerivative_zero_on_level hr (hu.differentiable (by norm_num))
      hreg hzero hT hy) hS hx

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FieldRemainder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The prescribed nonzero boundary data contribute a fixed smooth forcing
term; they are subtracted explicitly from the differentiated equation. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem fieldDerivative_sub {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (T : E → E) : fieldDerivative (fun x => f x - g x) T =
      fun x => fieldDerivative f T x - fieldDerivative g T x := by
  funext x
  unfold fieldDerivative
  rw [show fderiv ℝ (fun x => f x - g x) x = fderiv ℝ f x - fderiv ℝ g x from
    ((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).fderiv]
  rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_FieldBackground
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.firstFieldExpression_jet _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Removing the prescribed boundary value in the second tangent equation. -/

noncomputable section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

theorem indexedNondivergence_sub {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u v : EuclideanSpace ℝ I → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ I) :
    indexedNondivergenceOperator A (fun y => u y - v y) x =
      indexedNondivergenceOperator A u x - indexedNondivergenceOperator A v x := by
  unfold indexedNondivergenceOperator
  rw [OAI.Analysis.PDE.Schauder.second_fderiv_sub u v hu hv x]
  simp only [sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem moore_second_background_equation {n : ℕ} (u B f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hB : ContDiff ℝ 4 B)
    (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S) (hf : ContDiff ℝ 1 f)
    (x : CoordinateSpace n 4)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u)
      (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative (fun y => u y - B y) T) S) x =
        mooreSecondBackgroundForcing u B f T S x := by
  have huT : ContDiff ℝ 3 (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) := OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hu hT (by norm_num)
  have hBT : ContDiff ℝ 3 (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) := OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hB hT (by norm_num)
  have huTS : ContDiff ℝ 2 (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S) :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative huT hS (by norm_num)
  have hBTS : ContDiff ℝ 2 (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) S) :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hBT hS (by norm_num)
  rw [OAI.Analysis.PDE.Elliptic.fieldDerivative_sub (hu.differentiable (by norm_num)) (hB.differentiable (by norm_num)),
    OAI.Analysis.PDE.Elliptic.fieldDerivative_sub (huT.differentiable (by norm_num)) (hBT.differentiable (by norm_num)),
    ← mooreRealMatrix_linearization_at _ (huTS.sub hBTS).contDiffAt,
    indexedNondivergence_sub _ _ _ huTS hBTS x,
    moore_second_field_equation u f T S hu hT hS hf x heq]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_PathEquation
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.firstFieldExpression_jet _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual twice-tangential derivative is an admissible classical
solution of the differentiated zero-Dirichlet equation. -/
noncomputable section
open Set Module Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4

theorem SmoothPathSolution.second_tangent_classical_equation
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : E → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : E → E) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0) :
    ContDiff ℝ 2 (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) ∧
      LatticePeriodic e lat (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) ∧
      (∀ x, r x=0 → OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x=0) ∧
      (∀ x, r x<0 →
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y))
          (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x =
        mooreSecondBackgroundForcing (fun y => B₀ y+s.u y) B₀
          (densityPath F₀ F₁ s.t) T S x) := by
  refine ⟨OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative s.smooth hT (by norm_num))
      hS (by norm_num), (s.periodic.fieldDerivative hTp).fieldDerivative hSp, ?_, ?_⟩
  · intro x hx
    exact twice_fieldDerivative_zero_on_level hr (s.smooth.of_le (by norm_num))
      (hT.of_le (by norm_num)) hreg s.zero hTtan hStan hx
  · intro x hx
    have he := moore_second_background_equation (fun y => B₀ y+s.u y) B₀
      (densityPath F₀ F₁ s.t) T S (hB₀.add s.smooth) hB₀ hT hS
      ((contDiff_densityPath hF₀ hF₁ s.t).of_le (by norm_num)) x
      (show ∀ᶠ y in 𝓝 x,
        OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => B₀ z+s.u z) y) =
          densityPath F₀ F₁ s.t y from by
        filter_upwards [(isOpen_lt hr.continuous continuous_const).mem_nhds hx] with y hy
        exact s.equation y hy)
    have hsub : (fun y => B₀ y+s.u y-B₀ y) = s.u := by funext y; ring
    simpa only [hsub] using he

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_TangentSolver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic

theorem exists_norm_bound_mono {X : Type*} [Norm X] {P : X → Prop}
    {a b : ℝ} (h : ∃ x : X, ‖x‖ ≤ a ∧ P x) (hab : a ≤ b) :
    ∃ x : X, ‖x‖ ≤ b ∧ P x := by
  obtain ⟨x,hx,hP⟩ := h
  exact ⟨x,hx.trans hab,hP⟩

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace (n+1) 4
attribute [local instance] uniformClassicalFirstGroup uniformClassicalFirstSpace
  uniformClassicalSecondGroup uniformClassicalSecondSpace

theorem UniformPathClassicalEstimate.second_tangent
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} {C : ℝ}
    (hsolve : UniformPathClassicalEstimate e lat d C)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : E → E) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat)
    (hF : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing
      (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
      ‖U‖ ≤ C*‖F‖ ∧ U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
      (∀ x : {x | r x ≤ 0},
        fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
      (∀ x : {x | r x ≤ 0},
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)) x =
          OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  obtain ⟨hw,hwp,hwzero,heq⟩ := s.second_tangent_classical_equation
    hr hreg hB₀ hF₀ hF₁ T S hT hS hTp hSp hTtan hStan
  exact hsolve s F (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)
    hw hwp hwzero (fun x hx => (heq x hx).trans (hF ⟨x,hΩK hx⟩).symm)

theorem UniformPathClassicalEstimate.uniform_second_tangent
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} {C B : ℝ}
    (hsolve : UniformPathClassicalEstimate e lat d C) (hC : 0 < C) (hB : 0 < B)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : E → E) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (hsource : ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing
          (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ B) :
    ∃ M > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)) x =
            OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  refine ⟨C*B,mul_pos hC hB,?_⟩
  intro s
  obtain ⟨F,eF,nF⟩ := hsource s
  exact exists_norm_bound_mono
    (OAI.Analysis.PDE.Dirichlet.UniformPathClassicalEstimate.second_tangent
      (n := n) (e := e) (lat := lat) (r := r) (B₀ := B₀) (F₀ := F₀) (F₁ := F₁)
      (hΩK := hΩK) (d := d) (C := C) hsolve s hr hreg hB₀ hF₀ hF₁
      T S hT hS hTp hSp hTtan hStan F eF)
    (mul_le_mul_of_nonneg_left nF hC.le)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_PathTangent
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform true fourth-order tangential jets, obtained without a fourth-order
Hölder hypothesis on the solution. -/
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local notation "E" => CoordinateSpace (n+1) 4
attribute [local instance] uniformClassicalFirstGroup uniformClassicalFirstSpace
  uniformClassicalSecondGroup uniformClassicalSecondSpace

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem _root_.OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_tangent_C2Holder_of_classical_estimate_oai
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (_ : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : E → E) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (hclassical : ∃ C > 0, UniformPathClassicalEstimate e lat d C) :
    ∃ M > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)) x =
            OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  obtain ⟨B,hB,hsource⟩ := d.uniform_second_background_forcing_half (by omega) e lat hK hr
    hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁ hbounded
    (by obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0}); exact ⟨x,x.property⟩)
    hreg hpos₀ hpos₁ T S hT hS hTp hSp
  obtain ⟨C,hC,hsolve⟩ := hclassical
  exact OAI.Analysis.PDE.Dirichlet.UniformPathClassicalEstimate.uniform_second_tangent
    (n := n) (e := e) (lat := lat) (r := r) (B₀ := B₀) (F₀ := F₀) (F₁ := F₁)
    (hΩK := hΩK) (d := d) (C := C) (B := B) hsolve hC hB
    (hr.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hreg (hB₀.of_le (by norm_num))
    (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) T S
    (hT.of_le (by norm_num)) (hS.of_le (by norm_num)) hTp hSp hTtan hStan hsource

end OAI.Analysis.PDE.Dirichlet
end
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_tangent_C2Holder_of_classical_estimate_oai.{u_1, u_2, u_3} := @OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_tangent_C2Holder_of_classical_estimate_oai.{u_1, u_2, u_3}
