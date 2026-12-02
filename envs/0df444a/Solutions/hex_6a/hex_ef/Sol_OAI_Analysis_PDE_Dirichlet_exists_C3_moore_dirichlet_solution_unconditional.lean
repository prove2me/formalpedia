-- Prove2me | solution 1 for OAI.Analysis.PDE.Dirichlet.exists_C3_moore_dirichlet_solution_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:01:12.453935+00:00
-- url     : https://prove2.me/submissions/0b36b40e-7aa8-45d0-99b6-db2ecc373882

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
import Definitions.hex_95.hex_ea.Def_OAIQ538LSB007
import Definitions.hex_91.hex_82.Def_OAIQ538LSB008
import Theorems.hex_1f.hex_a9.Thm_OAI_Analysis_PDE_Dirichlet_exists_smooth_moore_dirichlet_solution
import Theorems.hex_13.hex_01.Thm_OAI_Analysis_PDE_Dirichlet_uniform_periodic_moore_schauder

section
-- module Solutions.OAIQ538LS.Moore_Rank_One
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Rank-one affineness of the signed quaternionic determinant polynomial. -/

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix

/-- A product is affine in a perturbation supported at at most one factor. -/
theorem prod_affine_of_sparse {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (f g : I → R)
    (hg : ∀ i j, i ≠ j → g i = 0 ∨ g j = 0) (t : R) :
    (∏ i, (f i + t * g i)) =
      (∏ i, f i) + t * ((∏ i, (f i + g i)) - ∏ i, f i) := by
  classical
  by_cases hz : ∀ i, g i = 0
  · simp [hz]
  · obtain ⟨k, hk⟩ := not_forall.mp hz
    have hzero (i : I) (hi : i ≠ k) : g i = 0 := (hg i k hi).resolve_right hk
    have hp (s : R) : (∏ i, (f i + s * g i)) =
        (f k + s * g k) * ∏ i ∈ Finset.univ.erase k, f i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [hzero i (Finset.ne_of_mem_erase hi), mul_zero, add_zero]
    have hbase : (∏ i, f i) = f k * ∏ i ∈ Finset.univ.erase k, f i :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    have hone := hp 1
    simp only [one_mul] at hone
    rw [hp, hone, hbase]
    ring

theorem pairedPerturbation_support (n : ℕ) (k : Fin n)
    (i j : Fin n × Fin 2) (h : pairedPerturbation n k i j ≠ 0) :
    i = (k, 0) ∨ j = (k, 0) := by
  by_contra hh
  simp only [not_or] at hh
  simp [pairedPerturbation, hh.1, hh.2] at h

theorem pairedPerturbation_sparse (n : ℕ) (k : Fin n)
    (σ : Equiv.Perm (Fin n × Fin 2)) (i j : Fin n) (hij : i ≠ j) :
    pairedPerturbation n k (σ (i, 0)) (σ (i, 1)) = 0 ∨
      pairedPerturbation n k (σ (j, 0)) (σ (j, 1)) = 0 := by
  by_contra hh
  simp only [not_or] at hh
  have hi := pairedPerturbation_support n k _ _ hh.1
  have hj := pairedPerturbation_support n k _ _ hh.2
  rcases hi with hi | hi <;> rcases hj with hj | hj
  all_goals
    have he := σ.injective (hi.trans hj.symm)
    exact hij (congrArg Prod.fst he)

/-- Affine dependence of the Pfaffian on one distinguished skew pair. -/
theorem pfaffian_add_paired (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (k : Fin n) (t : ℂ) :
    pfaffian n (M + t • pairedPerturbation n k) =
      pfaffian n M + t * (pfaffian n (M + pairedPerturbation n k) - pfaffian n M) := by
  unfold pfaffian
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [prod_affine_of_sparse _ _ (pairedPerturbation_sparse n k _)]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm _ t]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem skewComplexify_coordinateProjector (n : ℕ) (k : Fin n) :
    skewComplexify (coordinateProjector n k) = pairedPerturbation n k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    fin_cases a <;> fin_cases b <;>
    simp [coordinateProjector, pairedPerturbation, skewComplexify, skewQuaternion,
      quaternionMatrix, symplecticUnit, Matrix.mul_apply, Fin.sum_univ_two, hi, hj] <;> rfl

/-- The signed Moore determinant is affine in each real diagonal coordinate. -/
theorem mooreDet_add_coordinate (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (k : Fin n) (t : ℝ) :
    mooreDet n (A + t • coordinateProjector n k) =
      mooreDet n A + t * (mooreDet n (A + coordinateProjector n k) - mooreDet n A) := by
  unfold mooreDet
  rw [skewComplexify_add, skewComplexify_real_smul, skewComplexify_coordinateProjector,
    pfaffian_add_paired]
  rw [skewComplexify_add, skewComplexify_coordinateProjector]
  simp

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Elliptic
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positivity of the Moore linearization through the faithful representation. -/

namespace OAI.LinearAlgebra.Moore

open Matrix
open scoped MatrixOrder ComplexOrder

theorem complex_trace_mul_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

/-- An actual quaternionic inverse remains positive definite in the faithful
complex representation. -/
theorem complexify_inverse_posDef (n : ℕ)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hAC : A * C = 1) :
    (complexify C).PosDef := by
  have h : complexify A * complexify C = 1 := by
    rw [← complexify_mul, hAC, complexify_one]
  rw [← Matrix.inv_eq_right_inv h]
  exact hA.inv

/-- Ellipticity of the inverse-trace linearization at matrices with positive
Moore determinant. Positive semidefinite directions have nonnegative derivative. -/
theorem mooreDifferential_nonneg (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef)
    (hAC : A * C = 1) (hCA : C * A = 1) (hdet : 0 ≤ mooreDet n A) :
    0 ≤ mooreDifferential n A D := by
  rw [mooreDifferential_inverse n A D C (isHermitian_of_complexify hA.isHermitian)
    (isHermitian_of_complexify hD.isHermitian) hAC hCA]
  apply mul_nonneg hdet
  have hC := (complexify_inverse_posDef n A C hA hAC).posSemidef
  have h := complex_trace_mul_nonneg hC hD
  rw [← complexify_mul, complexify_trace_real] at h
  linarith

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Algebra
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Algebraic quaternionic Hessian and current identities from
`sections/calculus.tex` and `sections/current.tex`.

`hessianMap` acts on an ordinary real Hessian, exactly as in equation
(quaternionic-hessian), and permits either three or four real slots.
-/

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix

noncomputable section

private theorem re_sum {ι : Type*} (t : Finset ι) (f : ι → Q) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

theorem gradientMap_fourSlots {m : Type*} (ξ : m × Fin 4 → ℝ) (a : m) :
    gradientMap fourSlots ξ a = ⟨ξ (a, 0), ξ (a, 1), ξ (a, 2), ξ (a, 3)⟩ := by
  ext <;> simp [gradientMap, fourSlots, Fin.sum_univ_four]

theorem gradientMap_fourSlots_injective {m : Type*} :
    Function.Injective (gradientMap (m := m) fourSlots) := by
  intro ξ η h
  funext ⟨a, α⟩
  have ha := congrFun h a
  rw [gradientMap_fourSlots, gradientMap_fourSlots] at ha
  fin_cases α
  · exact congrArg (fun q : Q => q.re) ha
  · exact congrArg (fun q : Q => q.imI) ha
  · exact congrArg (fun q : Q => q.imJ) ha
  · exact congrArg (fun q : Q => q.imK) ha

theorem outer_isHermitian {m : Type*} (g : m → Q) :
    (outer g).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp [Matrix.conjTranspose_apply, outer]

/-- Quaternionic conservation implies conservation of every real coefficient column.
The derivative array `dA` can be the derivatives of any matrix field at a point. -/
theorem realCoefficients_divergence_zero {m s : Type*} [Fintype m] [Fintype s]
    (e : s → Q) (dA : m × s → Matrix m m Q)
    (h : ∀ b, strongDivergence e dA b = 0) (b : m × s) :
    ∑ a : m × s, realCoefficients e (dA a) a b = 0 := by
  simp only [realCoefficients, Fintype.sum_prod_type]
  simp only [← re_sum, ← Finset.sum_mul]
  change (strongDivergence e dA b.1 * e b.2).re = 0
  rw [h, zero_mul]
  rfl

end
end OAI.Analysis.Calculus.Quaternion
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Hessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Moore_Boundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Nonnegativity at singular positive semidefinite matrices, obtained by
positive regularization and continuity of the actual determinant polynomial. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology

theorem continuous_skewComplexify_entry {n : ℕ} (i j : Fin n × Fin 2) :
    Continuous (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).continuous.comp
    ((continuous_apply j.1).comp (continuous_apply i.1))

/-- Continuity of the cofactor differential is proved from its finite polynomial
formula, including at singular matrices. -/
theorem continuous_mooreDifferential (n : ℕ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) (Quaternion ℝ) ×
      Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ mooreDifferential n p.1 p.2) := by
  unfold mooreDifferential pfaffianDifferential
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · apply continuous_finsetProd
    intro j _
    exact (continuous_skewComplexify_entry (σ (j, 0)) (σ (j, 1))).comp continuous_fst
  · exact (continuous_skewComplexify_entry (σ (i, 0)) (σ (i, 1))).comp continuous_snd

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Continuity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem continuous_realHessian {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (realHessian f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  unfold realHessian
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (h2.continuous.clm_apply continuous_const).clm_apply continuous_const

theorem continuous_quaternionHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (quaternionHessian e f) := by
  have hH := continuous_realHessian hf
  unfold quaternionHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro β _
  exact (((continuous_apply (b, β)).comp ((continuous_apply (a, α)).comp hH))).smul continuous_const

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Linearized
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Maximum principles for the actual linearized quaternionic Monge–Ampère operator. -/

open Filter Set
open scoped Topology Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem mooreLinearization_add_smul {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : CoordinateSpace n 4) :
    mooreLinearization A (fun y ↦ f y + c • g y) x =
      mooreLinearization A f x + c * mooreLinearization A g x := by
  simp only [mooreLinearization, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hf hg,
    OAI.LinearAlgebra.Moore.mooreDifferential_add, OAI.LinearAlgebra.Moore.mooreDifferential_smul]

theorem mooreLinearization_nonpos_of_localMax {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef) (hAC : A x * C = 1) (hCA : C * A x = 1)
    (hdet : 0 ≤ OAI.LinearAlgebra.Moore.mooreDet n (A x)) (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    mooreLinearization A f x ≤ 0 := by
  have hH := OAI.LinearAlgebra.Moore.complexify_hessianMap_posSemidef OAI.Analysis.Calculus.Quaternion.fourSlots
    (realHessian_neg_posSemidef_of_localMax hf hmax)
  have h := OAI.LinearAlgebra.Moore.mooreDifferential_nonneg n (A x) _ C hA hH hAC hCA hdet
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (-realHessian f x) =
      (-1 : ℝ) • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x := by
    rw [← neg_one_smul ℝ (realHessian f x), OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
    rfl
  rw [hn, OAI.LinearAlgebra.Moore.mooreDifferential_smul] at h
  unfold mooreLinearization
  linarith

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Estimates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem quaternionHessian_const {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (c : ℝ) (x : CoordinateSpace n s) : quaternionHessian e (fun _ ↦ c) x = 0 := by
  unfold quaternionHessian realHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  funext a b
  simp

theorem quaternionHessian_smul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : CoordinateSpace n s) :
    quaternionHessian e (fun y ↦ c • f y) x = c • quaternionHessian e f x := by
  simpa only [zero_add, quaternionHessian_const] using
    quaternionHessian_add_smul e (show ContDiff ℝ 2 (fun _ : CoordinateSpace n s ↦ (0 : ℝ)) from contDiff_const) hf c x

theorem mooreLinearization_smul {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : CoordinateSpace n 4) :
    mooreLinearization A (fun y ↦ c • f y) x = c * mooreLinearization A f x := by
  simp only [mooreLinearization, quaternionHessian_smul OAI.Analysis.Calculus.Quaternion.fourSlots hf, OAI.LinearAlgebra.Moore.mooreDifferential_smul]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Symbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Strict positivity of the real rank-one symbol of the quaternionic linearization. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

theorem quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem quaternion_re_mul_comm (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

theorem quaternionRealTrace_outer {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ) :
    (∑ i, ((C * OAI.Analysis.Calculus.Quaternion.outer g) i i).re) = (quaternionForm C g).re := by
  simp only [Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.outer, quaternionForm, quaternion_re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using quaternion_re_mul_comm (C i j * g j) (star (g i))

theorem mooreDifferential_outer_pos {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.LinearAlgebra.Moore.mooreDet n A) (hg : g ≠ 0) :
    0 < OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer g) := by
  have hC := OAI.LinearAlgebra.Moore.complexify_inverse_posDef n A C hA hAC
  have hq := (OAI.LinearAlgebra.Moore.complexify_posDef_iff (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hC.isHermitian)).mp hC g hg
  rw [OAI.LinearAlgebra.Moore.mooreDifferential_inverse n A (OAI.Analysis.Calculus.Quaternion.outer g) C (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
    (OAI.Analysis.Calculus.Quaternion.outer_isHermitian g) hAC hCA, quaternionRealTrace_outer]
  exact mul_pos hdet hq

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_HolderCompactness
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- Quantitative Hölder control gives equicontinuity with one modulus for the
whole family, as needed by the compactness step of the continuity method. -/
theorem equicontinuous_of_uniform_holder
    {E Y ι : Type*} [PseudoMetricSpace E] [NormedAddCommGroup Y]
    {u : ι → E → Y} {α C : ℝ} (hα : 0 < α)
    (hu : ∀ i x y, ‖u i x - u i y‖ ≤ C * (dist x y) ^ α) : Equicontinuous u := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have ht : Tendsto (fun d : ℝ ↦ C * d ^ α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (show Continuous (fun d : ℝ ↦ C * d ^ α) from
        continuous_const.mul (Real.continuous_rpow_const hα.le)).tendsto 0
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (ht (Iio_mem_nhds hε))
  refine ⟨δ, hδ, ?_⟩
  intro x hx i
  have hd : dist x₀ x ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      dist_comm x₀ x] using hx
  have hb : dist (u i x₀) (u i x) ≤ C * (dist x₀ x) ^ α := by
    simpa only [dist_eq_norm] using hu i x₀ x
  exact hb.trans_lt (hsmall hd)

/-- A bounded equicontinuous family on a compact metric space has an actual
uniformly convergent subsequence. -/
theorem exists_uniform_limit_of_equicontinuous
    {E Y : Type*} [MetricSpace E] [CompactSpace E]
    [NormedAddCommGroup Y] [ProperSpace Y]
    (u : ℕ → E → Y) (hu : ∀ k, Continuous (u k))
    {M : ℝ}
    (hbound : ∀ k x, ‖u k x‖ ≤ M)
    (heq : Equicontinuous u) :
    ∃ v : E → Y, Continuous v ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k ↦ u (φ k)) v atTop := by
  classical
  let f : ℕ → BoundedContinuousFunction E Y :=
    fun k ↦ BoundedContinuousFunction.mkOfCompact ⟨u k, hu k⟩
  have hrange : ∀ g : Set.range f, ∃ k, g.val = f k := fun g ↦
    let ⟨k, hk⟩ := g.property
    ⟨k, hk.symm⟩
  choose j hj using hrange
  have heq' : Equicontinuous ((↑) : Set.range f → E → Y) := by
    convert heq.comp j using 1
    all_goals try with_reducible_and_instances rfl
    funext g x
    change g.val x = u (j g) x
    rw [hj g]
    rfl
  have hc : IsCompact (closure (range f)) := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : Y) M) (isCompact_closedBall _ _) (range f)
    (by
      intro g x hg
      obtain ⟨k, rfl⟩ := hg
      rw [mem_closedBall, dist_zero_right]
      exact hbound k x) heq'
  obtain ⟨v, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  refine ⟨v, v.continuous, φ, hφ, ?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_JetCompactness
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

theorem equicontinuous_pair {E Y Z ι : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {f : ι → E → Y} {g : ι → E → Z}
    (hf : Equicontinuous f) (hg : Equicontinuous g) :
    Equicontinuous (fun i x ↦ (f i x, g i x)) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.equicontinuousAt_iff.mp (hf x₀) ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.equicontinuousAt_iff.mp (hg x₀) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro x hx i
  exact max_lt (h₁ x (hx.trans_le (min_le_left _ _)) i)
    (h₂ x (hx.trans_le (min_le_right _ _)) i)

theorem exists_three_uniform_limits
    {E Y Z W : Type*} [MetricSpace E] [CompactSpace E]
    [NormedAddCommGroup Y] [ProperSpace Y] [NormedAddCommGroup Z] [ProperSpace Z]
    [NormedAddCommGroup W] [ProperSpace W]
    (f : ℕ → E → Y) (g : ℕ → E → Z) (h : ℕ → E → W)
    (hf : ∀ k, Continuous (f k)) (hg : ∀ k, Continuous (g k)) (hh : ∀ k, Continuous (h k))
    {A B C : ℝ} (hfB : ∀ k x, ‖f k x‖ ≤ A) (hgB : ∀ k x, ‖g k x‖ ≤ B)
    (hhB : ∀ k x, ‖h k x‖ ≤ C)
    (hfe : Equicontinuous f) (hge : Equicontinuous g) (hhe : Equicontinuous h) :
    ∃ (v : E → Y) (G : E → Z) (H : E → W),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k ↦ f (φ k)) v atTop ∧
      TendstoUniformly (fun k ↦ g (φ k)) G atTop ∧
      TendstoUniformly (fun k ↦ h (φ k)) H atTop := by
  let jet : ℕ → E → Y × Z × W := fun k x ↦ (f k x, g k x, h k x)
  have hc (k) : Continuous (jet k) := (hf k).prodMk ((hg k).prodMk (hh k))
  have hb (k x) : ‖jet k x‖ ≤ max A (max B C) :=
    max_le_max (hfB k x) (max_le_max (hgB k x) (hhB k x))
  have he : Equicontinuous jet := equicontinuous_pair hfe (equicontinuous_pair hge hhe)
  obtain ⟨w, hw, φ, hφ, hlim⟩ := exists_uniform_limit_of_equicontinuous jet hc hb he
  refine ⟨fun x ↦ (w x).1, fun x ↦ (w x).2.1, fun x ↦ (w x).2.2,
    hw.fst, hw.snd.fst, hw.snd.snd, φ, hφ, ?_, ?_, ?_⟩
  · exact uniformContinuous_fst.comp_tendstoUniformly hlim
  · exact (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoUniformly hlim
  · exact (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoUniformly hlim

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderBanach
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedSpace
theorem norm_firstDerivative_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.firstDerivative f‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)

theorem secondDerivative_holder (f : C2Holder (F := F) hΩK α) (x y : K) :
    ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f.val.2.2 x y
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _))

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderNorm
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

namespace C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.normFirstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.normFirstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.normSecondDerivativeNormedGroup
local instance normSecondDerivativeNormedSpace_rc099d9_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
/-- Uniform bounds on the actual jet and the Hessian's Hölder differences
control the Banach norm, in particular for differences of approximating solutions. -/
theorem norm_le_of_bounds (hα : 0 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (f : C2Holder (F := F) hΩK α)
    (h₀ : ∀ x, ‖C2Holder.value f x‖ ≤ C)
    (h₁ : ∀ x, ‖C2Holder.firstDerivative f x‖ ≤ C)
    (h₂ : ∀ x, ‖C2Holder.secondDerivative f x‖ ≤ C)
    (hh : ∀ x y, ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ C * (dist x y) ^ α) :
    ‖f‖ ≤ C := by
  have hb₀ : ‖f.val.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₀
  have hb₁ : ‖f.val.2.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₁
  have hb₂ : ‖f.val.2.2‖ ≤ C := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα hC _ h₂ hh
  exact max_le hb₀ (max_le hb₁ hb₂)

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderDirichlet
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.dirichletFirstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.dirichletFirstDerivativeNormedSpace
local instance dirichletSecondDerivativeNormedGroup_rc099d9_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.dirichletSecondDerivativeNormedSpace
theorem isClosed_zeroTrace :
    IsClosed (C2Holder.zeroTrace (F := F) (hΩK := hΩK) (α := α) : Set (C2Holder (F := F) hΩK α)) := by
  change IsClosed {f : C2Holder (F := F) hΩK α | ∀ x : K, x.val ∉ Ω → C2Holder.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro hx
  exact isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α)).continuous) continuous_const

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderLattice
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

omit [NormedSpace ℝ E] in
theorem continuous_zeroExtension_evaluation (x : E) :
    Continuous (fun f : K →ᵇ ℝ ↦ boundedZeroExtension f x) := by
  by_cases hx : x ∈ K
  · simp only [boundedZeroExtension_apply _ hx]
    exact (BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : K)).continuous
  · have heq : (fun f : K →ᵇ ℝ ↦ boundedZeroExtension f x) = fun _ ↦ 0 := by
      funext f
      simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]
    rw [heq]
    exact continuous_const

omit [Fintype ι] in
theorem isClosed_latticeBCF (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (latticeBCF (K := K) e b : Set (K →ᵇ ℝ)) := by
  change IsClosed {f : K →ᵇ ℝ | ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    boundedZeroExtension f (e.symm ((e x).1 + (l : P), (e x).2)) = boundedZeroExtension f x}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro l
  exact isClosed_eq (continuous_zeroExtension_evaluation _) (continuous_zeroExtension_evaluation x)

namespace C2Holder

omit [Fintype ι] in
theorem isClosed_latticeDirichlet (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b : Set (C2Holder (F := ℝ) hΩK α)) :=
  C2Holder.isClosed_zeroTrace.inter ((isClosed_latticeBCF e b).preimage C2Holder.valueCLM.continuous)

instance instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen [Fact (IsOpen Ω)] (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :=
  (C2Holder.isClosed_latticeDirichlet (hΩK := hΩK) (α := α) e b).isComplete.completeSpace_coe

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_ScalarExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {X : Type*} [MetricSpace X] {K : Set X}

theorem holderInfExtension_bddBelow (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (x : X) :
    BddBelow (range fun y : K ↦ f y + H * dist x y ^ α) := by
  refine ⟨-B, ?_⟩
  rintro z ⟨y, rfl⟩
  exact (abs_le.mp (hf y)).1.trans (le_add_of_nonneg_right (by positivity))

theorem dist_rpow_triangle {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y z : X) :
    dist x z ^ α ≤ dist x y ^ α + dist y z ^ α := by
  exact (Real.rpow_le_rpow dist_nonneg (dist_triangle x y z) hα).trans
    (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hα hα1)

theorem holderInfExtension_eq [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ y z : K, |f y - f z| ≤ H * dist (y : X) z ^ α) (y : K) :
    holderInfExtension f H α y = f y := by
  apply le_antisymm
  · have h := ciInf_le (holderInfExtension_bddBelow f (α := α) hf hH y) y
    simpa [holderInfExtension, Real.zero_rpow hα.ne'] using h
  · apply le_ciInf
    intro z
    have h := (le_abs_self (f y - f z)).trans (hh y z)
    linarith

theorem holderInfExtension_lower [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (x : X) :
    -B ≤ holderInfExtension f H α x := by
  apply le_ciInf
  intro y
  exact (abs_le.mp (hf y)).1.trans (le_add_of_nonneg_right (by positivity))

theorem holderInfExtension_one_sided [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (x y : X) : holderInfExtension f H α x ≤ holderInfExtension f H α y + H * dist x y ^ α := by
  have hb : holderInfExtension f H α x - H * dist x y ^ α ≤ holderInfExtension f H α y := by
    apply le_ciInf
    intro z
    have hbase := ciInf_le (holderInfExtension_bddBelow f (α := α) hf hH x) z
    have htri := mul_le_mul_of_nonneg_left (dist_rpow_triangle hα hα1 x y z) hH
    change holderInfExtension f H α x ≤ f z + H * dist x z ^ α at hbase
    nlinarith
  linarith

theorem holderInfExtension_holder [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : X) :
    |holderInfExtension f H α x - holderInfExtension f H α y| ≤ H * dist x y ^ α := by
  have hxy := holderInfExtension_one_sided f hf hH hα hα1 x y
  have hyx := holderInfExtension_one_sided f hf hH hα hα1 y x
  rw [dist_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_min_const_sub_le (B a b : ℝ) : |min B a - min B b| ≤ |a - b| := by
  rcases le_total a B with ha | ha <;> rcases le_total b B with hb | hb
  · simp only [min_eq_right ha, min_eq_right hb, le_refl]
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.mpr ha),
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
    linarith
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb),
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
    linarith
  · simp only [min_eq_left ha, min_eq_left hb, sub_self, abs_zero, abs_nonneg]

theorem boundedHolderExtension_bound [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hB : 0 ≤ B) (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (x : X) :
    |boundedHolderExtension f B H α x| ≤ B := by
  apply abs_le.mpr
  exact ⟨le_min (by linarith) (holderInfExtension_lower f hf hH x), min_le_left _ _⟩

theorem boundedHolderExtension_eq [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ y z : K, |f y - f z| ≤ H * dist (y : X) z ^ α) (y : K) :
    boundedHolderExtension f B H α y = f y := by
  rw [boundedHolderExtension, holderInfExtension_eq f hf hH hα hh]
  exact min_eq_right (abs_le.mp (hf y)).2

theorem boundedHolderExtension_holder [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : X) :
    |boundedHolderExtension f B H α x - boundedHolderExtension f B H α y| ≤ H * dist x y ^ α :=
  (abs_min_const_sub_le B _ _).trans (holderInfExtension_holder f hf hH hα hα1 x y)

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_ScalarExtensionMap
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {X : Type*} [MetricSpace X] {K : Set X} [Nonempty K]

theorem continuous_boundedHolderExtension (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α ≤ 1) :
    Continuous (boundedHolderExtension f B H α) := by
  have he := OAI.Analysis.PDE.Dirichlet.equicontinuous_of_uniform_holder
    (u := fun _ : Unit ↦ boundedHolderExtension f B H α) (C := H) hα (fun _ x y ↦ ?_)
  · exact he.continuous ()
  · simpa only [Real.norm_eq_abs] using boundedHolderExtension_holder f hf hH hα.le hα1 x y

/-- Bounded scalar Hölder data on any nonempty subset extend without
increasing the graph norm. The formula is retained for symmetry arguments. -/
theorem exists_scalar_holder_extension {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (f : HolderMap K ℝ α) :
    ∃ g : HolderMap X ℝ α, ‖g‖ ≤ ‖f‖ ∧
      (∀ x : X, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x =
        boundedHolderExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) ‖f‖ ‖f‖ α x) ∧
      (∀ y : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g y = OAI.Analysis.Normed.Function.Holder.HolderMap.value f y) := by
  have hf (y : K) : |OAI.Analysis.Normed.Function.Holder.HolderMap.value f y| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f y
  let u : X → ℝ := boundedHolderExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) ‖f‖ ‖f‖ α
  have hu : Continuous u := continuous_boundedHolderExtension _ hf (norm_nonneg f) hα hα1
  have hb (x : X) : ‖u x‖ ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using
      boundedHolderExtension_bound _ (norm_nonneg f) hf (norm_nonneg f) x
  let v : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup u hu ‖f‖ hb
  have hh (x y : X) : ‖v x - v y‖ ≤ ‖f‖ * dist x y ^ α := by
    simpa only [v, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs] using
      boundedHolderExtension_holder (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) hf (norm_nonneg f) hα.le hα1 x y
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le v hh, ?_, fun _ ↦ rfl, ?_⟩
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα.le v (norm_nonneg f) hh).trans
    apply max_le _ le_rfl
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hu (norm_nonneg f) hb
  · intro y
    apply boundedHolderExtension_eq (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) hf (norm_nonneg f) hα
    intro a b
    simpa only [Real.norm_eq_abs, Subtype.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f a b

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_ScalarExtensionSymmetry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {X : Type*} [MetricSpace X] {K : Set X}

/-- The infimum extension respects every isometric symmetry of the input
set and data. This is used to preserve lattice periodicity before smoothing. -/
theorem holderInfExtension_isometry (f : K → ℝ) (H α : ℝ)
    (e : X ≃ᵢ X) (σ : K ≃ K) (hσ : ∀ y : K, (σ y : X) = e y)
    (hf : ∀ y : K, f (σ y) = f y) (x : X) :
    holderInfExtension f H α (e x) = holderInfExtension f H α x := by
  have ht (y : K) : f (σ y) + H * dist (e x) (σ y) ^ α = f y + H * dist x y ^ α := by
    rw [hf y, hσ y, e.dist_eq]
  change sInf (range (fun y : K ↦ f y + H * dist (e x) y ^ α)) =
    sInf (range (fun y : K ↦ f y + H * dist x y ^ α))
  congr 1
  ext z
  constructor
  · rintro ⟨y, hy⟩
    have ht' := ht (σ.symm y)
    rw [σ.apply_symm_apply] at ht'
    exact ⟨σ.symm y, ht'.symm.trans hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨σ y, (ht y).trans hy⟩

theorem boundedHolderExtension_isometry (f : K → ℝ) (B H α : ℝ)
    (e : X ≃ᵢ X) (σ : K ≃ K) (hσ : ∀ y : K, (σ y : X) = e y)
    (hf : ∀ y : K, f (σ y) = f y) (x : X) :
    boundedHolderExtension f B H α (e x) = boundedHolderExtension f B H α x := by
  unfold boundedHolderExtension
  rw [holderInfExtension_isometry f H α e σ hσ hf x]

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_ScalarExtensionPeriodic
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
/-- Hölder data on a periodic domain admit a bounded global extension with
the same Hölder norm and the same physical lattice periodicity. -/
theorem exists_periodic_scalar_holder_extension
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set E} [Nonempty K]
    (hK : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : HolderMap K ℝ α)
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f))) :
    ∃ g : HolderMap E ℝ α, ‖g‖ ≤ ‖f‖ ∧
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) ∧
      (∀ y : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g y = OAI.Analysis.Normed.Function.Holder.HolderMap.value f y) := by
  obtain ⟨g, hgn, hg, hgf⟩ := exists_scalar_holder_extension hα hα1 f
  refine ⟨g, hgn, ?_, hgf⟩
  intro x l
  rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq, hg, hg]
  let t : E := e.symm ((l : P), 0)
  have hmem (y : E) : t + y ∈ K ↔ y ∈ K := by
    apply Iff.of_eq
    simpa only [t, OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] using hK y l
  let σ : K ≃ K :=
    { toFun := fun y ↦ ⟨t + y, (hmem y).mpr y.property⟩
      invFun := fun y ↦ ⟨-t + y, (hmem (-t + y)).mp (by simp)⟩
      left_inv := fun y ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }
  have hσ (y : K) : (σ y : E) = (IsometryEquiv.addLeft t) y := rfl
  have hfv (y : K) : OAI.Analysis.Normed.Function.Holder.HolderMap.value f (σ y) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f y := by
    have hy := hf y l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at hy
    change boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) (t + y) =
      boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) y at hy
    rw [boundedZeroExtension_apply _ ((hmem y).mpr y.property),
      boundedZeroExtension_apply _ y.property] at hy
    exact hy
  exact boundedHolderExtension_isometry (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) ‖f‖ ‖f‖ α
    (IsometryEquiv.addLeft t) σ hσ hfv x

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PotentialDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiation of the Newtonian convolution on the compact smooth data. -/

noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

theorem fderiv_apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → E →L[ℝ] F) (x v w : E) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => g y v) x w = fderiv ℝ g x w v := by
  rw [fderiv_clm_apply hg (differentiableAt_const v)]
  simp

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Mollification
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positive mollification preserves the Hölder constant, with a quantitative approximation error. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

theorem contDiff_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothData φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    φ.contDiff_normed hf.locallyIntegrable

theorem smoothData_holder {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) (x z : EuclideanSpace ℝ (Fin m)) :
    |smoothData φ f x - smoothData φ f z| ≤ H * ‖x - z‖ ^ α := by
  have hi (a : EuclideanSpace ℝ (Fin m)) : Integrable (fun y => φ.normed volume y * f (a - y)) :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      φ.continuous_normed hf.locallyIntegrable a
  change |(∫ y, φ.normed volume y * f (x - y)) - (∫ y, φ.normed volume y * f (z - y))| ≤ _
  rw [← integral_sub (hi x) (hi z), ← Real.norm_eq_abs]
  have hbound : ∀ᵐ y, ‖φ.normed volume y * f (x - y) - φ.normed volume y * f (z - y)‖ ≤
      φ.normed volume y * (H * ‖x - z‖ ^ α) := by
    filter_upwards with y
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y), Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed y)
    have he : x - y - (z - y) = x - z := by abel
    simpa only [he] using hh (x - y) (z - y)
  have hb := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const (H * ‖x - z‖ ^ α)) hbound
  simpa only [integral_mul_const, φ.integral_normed, one_mul] using hb

theorem smoothData_error {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : EuclideanSpace ℝ (Fin m)) :
    |smoothData φ f x - f x| ≤ H * φ.rOut ^ α := by
  have h := φ.dist_normed_convolution_le (μ := volume) hf.aestronglyMeasurable
    (x₀ := x) (ε := H * φ.rOut ^ α) (fun y hy => ?_)
  · simpa only [smoothData, scalarConvolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, dist_eq_norm, Real.norm_eq_abs] using h
  · rw [dist_eq_norm, Real.norm_eq_abs]
    exact (hh y x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [mem_ball, dist_eq_norm] using hy.le) hα) hH)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_MollificationDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual derivative commutation and convergence for the positive mollifiers. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology Convolution
namespace OAI.Analysis.PDE.Schauder

theorem standardMollifier_radius_tendsto (m : ℕ) :
    Tendsto (fun k => (standardMollifier m k).rOut) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_HolderApprox
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

theorem smoothData_uniform_bound {m : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B)
    (x : EuclideanSpace ℝ (Fin m)) : |OAI.Analysis.PDE.Schauder.smoothData φ f x| ≤ B := by
  rw [← Real.norm_eq_abs]
  change ‖∫ y, φ.normed volume y * f (x - y)‖ ≤ B
  have h := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const B)
    (Eventually.of_forall fun y ↦ show ‖φ.normed volume y * f (x - y)‖ ≤ φ.normed volume y * B from by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf _) (φ.nonneg_normed y))
  simpa only [integral_mul_const, φ.integral_normed, one_mul] using h

theorem smoothData_tendstoUniformly {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    TendstoUniformly (fun j ↦ OAI.Analysis.PDE.Schauder.smoothData (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) f atTop := by
  have ht : Tendsto (fun j ↦ H * (OAI.Analysis.PDE.Schauder.standardMollifier m j).rOut ^ α) atTop (𝓝 0) := by
    simpa using ((OAI.Analysis.PDE.Schauder.standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul H
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ht (Iio_mem_nhds hε)] with j hj
  intro x
  have hlt := (OAI.Analysis.PDE.Schauder.smoothData_error (OAI.Analysis.PDE.Schauder.standardMollifier m j) f hf hH hα.le hh x).trans_lt hj
  simpa only [Real.dist_eq, abs_sub_comm] using hlt

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
theorem smoothData_latticePeriodic
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : LatticePeriodic e b f) :
    LatticePeriodic e b (OAI.Analysis.PDE.Schauder.smoothData φ f) := by
  intro x l
  rw [lattice_translate_eq]
  change (∫ y, φ.normed volume y * f (e.symm ((l : P), 0) + x - y)) =
    ∫ y, φ.normed volume y * f (x - y)
  apply integral_congr_ae
  filter_upwards with y
  have h := hf (x - y) l
  rw [lattice_translate_eq] at h
  rw [add_sub_assoc, h]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Basic
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff Convolution
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem smoothField_eq_integral (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (x : EuclideanSpace ℝ (Fin m)) :
    smoothField φ f x = ∫ y, φ.normed volume y • f (x-y) := rfl

omit [CompleteSpace F] in
theorem integrable_smoothField (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ φ.normed volume y • f (x-y)) :=
  φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.continuous_normed hf.locallyIntegrable x

omit [CompleteSpace F] in
theorem contDiff_smoothField (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) :
    ContDiff ℝ ∞ (smoothField φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.contDiff_normed hf.locallyIntegrable

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Global
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem smoothField_periodic
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (v : EuclideanSpace ℝ (Fin m))
    (hf : ∀ x, f (x+v)=f x) : ∀ x, smoothField φ f (x+v)=smoothField φ f x := by
  intro x
  simp only [smoothField_eq_integral]
  apply integral_congr_ae
  filter_upwards with y
  rw [show x+v-y=(x-y)+v by abel,hf]

omit [CompleteSpace F] in
theorem smoothField_latticePeriodic
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (smoothField φ f) := by
  intro x l
  rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq]
  rw [add_comm]
  apply smoothField_periodic φ f
  intro y
  have h := hf y l
  rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at h
  simpa only [add_comm] using h

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Derivative
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Derivatives commute with positive mollification without any support or
global boundedness assumption on the input. Compactness is used only on the
local translated support of the mollifier. -/
theorem hasFDerivAt_smoothField
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (smoothField φ f) (smoothField φ (fderiv ℝ f) x₀) x₀ := by
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := (isCompact_closedBall x₀ (φ.rOut+1)).exists_bound_of_continuousOn hDf.continuousOn
  change HasFDerivAt (fun x ↦ ∫ y, φ.normed volume y • f (x-y))
    (∫ y, φ.normed volume y • fderiv ℝ f (x₀-y)) x₀
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one)
  · exact Eventually.of_forall fun x ↦
      (φ.continuous_normed.smul (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact integrable_smoothField φ f hf.continuous x₀
  · exact (φ.continuous_normed.smul (hDf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y x hx
    change ‖φ.normed volume y • fderiv ℝ f (x-y)‖ ≤ φ.normed volume y*C
    by_cases hy : φ.normed volume y = 0
    · simp [hy]
    · have hyball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) φ.rOut := by
        rw [←φ.support_normed_eq (μ := volume)]
        exact hy
      have hyNorm : ‖y‖ < φ.rOut := by simpa only [Metric.mem_ball,dist_zero_right] using hyball
      have hxDist : dist x x₀ < 1 := hx
      have hxy : x-y ∈ Metric.closedBall x₀ (φ.rOut+1) := by
        rw [Metric.mem_closedBall,dist_eq_norm]
        calc
          ‖x-y-x₀‖ = ‖(x-x₀)-y‖ := by congr 1; abel
          _ ≤ ‖x-x₀‖+‖y‖ := norm_sub_le _ _
          _ ≤ φ.rOut+1 := by rw [←dist_eq_norm]; linarith
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hC (x-y) hxy) (φ.nonneg_normed y)
  · exact φ.integrable_normed.mul_const C
  · apply Eventually.of_forall
    intro y x _
    have hd : HasFDerivAt (fun x ↦ f (x-y)) (fderiv ℝ f (x-y)) x := by
      simpa using! (hf.differentiable one_ne_zero (x-y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)
    exact hd.const_smul (φ.normed volume y)

omit [CompleteSpace F] in
theorem fderiv_smoothField
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f) :
    fderiv ℝ (smoothField φ f) = smoothField φ (fderiv ℝ f) := by
  funext x
  exact (hasFDerivAt_smoothField φ f hf x).fderiv

omit [CompleteSpace F] in
theorem second_fderiv_smoothField
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 2 f) :
    fderiv ℝ (fderiv ℝ (smoothField φ f)) = smoothField φ (fderiv ℝ (fderiv ℝ f)) := by
  rw [fderiv_smoothField φ f (hf.of_le (by norm_num))]
  exact fderiv_smoothField φ _ (hf.fderiv_right (by norm_num))

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Compact
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Schauder

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smoothField_tendstoLocallyUniformly
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f) :
    TendstoLocallyUniformly (fun j ↦ smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) f atTop := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε x
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/4) (by positivity)
  refine ⟨ball x (δ/2),ball_mem_nhds x (half_pos hδ),?_⟩
  filter_upwards [(OAI.Analysis.PDE.Schauder.standardMollifier_radius_tendsto m) (Iio_mem_nhds (half_pos hδ))] with j hj
  change (OAI.Analysis.PDE.Schauder.standardMollifier m j).rOut < δ/2 at hj
  intro z hz
  have hz' : dist z x < δ/2 := hz
  have hzx : dist z x < δ := lt_trans hz' (half_lt_self hδ)
  have hc := (OAI.Analysis.PDE.Schauder.standardMollifier m j).dist_normed_convolution_le (μ := volume)
    hf.aestronglyMeasurable (x₀ := z) (ε := ε/2) (fun y hy ↦ ?_)
  · change dist (f z) (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f z) < ε
    have hc' : dist (f z) (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f z) ≤ ε/2 := by
      simpa only [smoothField,dist_comm] using hc
    exact hc'.trans_lt (half_lt_self hε)
  · have hy' : dist y z < (OAI.Analysis.PDE.Schauder.standardMollifier m j).rOut := hy
    have hyx : dist y x < δ := by
      calc
        dist y x ≤ dist y z+dist z x := dist_triangle _ _ _
        _ < δ := by linarith
    calc
      dist (f y) (f z) ≤ dist (f y) (f x)+dist (f x) (f z) := dist_triangle _ _ _
      _ ≤ ε/2 := by
        have h1 := hclose hyx
        have h2 := hclose hzx
        rw [dist_comm (f x) (f z)]
        linarith

theorem smoothField_tendstoUniformlyOn_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j ↦ smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) f atTop K :=
  (tendstoLocallyUniformly_iff_forall_isCompact.mp (smoothField_tendstoLocallyUniformly f hf)) K hK

theorem smoothField_two_jet_tendstoUniformlyOn_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 2 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j ↦ smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) f atTop K ∧
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f))
      (fderiv ℝ f) atTop K ∧
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f)))
      (fderiv ℝ (fderiv ℝ f)) atTop K := by
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] F) := inferInstance
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] F) := inferInstance
  refine ⟨smoothField_tendstoUniformlyOn_compact f hf.continuous hK,?_,?_⟩
  · simp_rw [fderiv_smoothField _ f (hf.of_le (by norm_num))]
    exact smoothField_tendstoUniformlyOn_compact _ (hf.continuous_fderiv (by norm_num)) hK
  · simp_rw [second_fderiv_smoothField _ f hf]
    exact smoothField_tendstoUniformlyOn_compact _
      ((hf.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).continuous_fderiv one_ne_zero) hK

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Bounds
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Schauder

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem standardMollifier_radius_le_one (j : ℕ) :
    (OAI.Analysis.PDE.Schauder.standardMollifier m j).rOut ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

omit [CompleteSpace F] in
theorem smoothField_bound_on_ball
    (f : EuclideanSpace ℝ (Fin m) → F) {R B : ℝ}
    (hf : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) (R+1), ‖f x‖ ≤ B)
    (j : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ closedBall 0 R) :
    ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x‖ ≤ B := by
  let φ := OAI.Analysis.PDE.Schauder.standardMollifier m j
  rw [smoothField_eq_integral]
  have h := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const B)
    (Eventually.of_forall fun y ↦ show ‖φ.normed volume y • f (x-y)‖ ≤ φ.normed volume y*B from by
      by_cases hy : φ.normed volume y=0
      · simp [hy]
      · have hys : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) φ.rOut := by
          rw [←φ.support_normed_eq (μ := volume)]; exact hy
        have hyN : ‖y‖ ≤ 1 := by
          have hy' : ‖y‖ < φ.rOut := by simpa only [mem_ball,dist_zero_right] using hys
          exact hy'.le.trans (standardMollifier_radius_le_one j)
        have hxN : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hx
        have hxy : x-y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) (R+1) := by
          simpa only [mem_closedBall,dist_zero_right] using
            (norm_sub_le x y).trans (add_le_add hxN hyN)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hf (x-y) hxy) (φ.nonneg_normed y))
  simpa only [integral_mul_const,φ.integral_normed,one_mul] using h

omit [CompleteSpace F] in
theorem smoothField_uniform_bound_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : Continuous f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x‖ ≤ B := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (R+1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro j x hx
  apply (smoothField_bound_on_ball f hB j ?_).trans (le_max_left _ _)
  simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx

omit [CompleteSpace F] in
theorem smoothField_uniform_derivative_bound_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ‖fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) x‖ ≤ B := by
  simp_rw [fderiv_smoothField _ f hf]
  exact smoothField_uniform_bound_on_compact _ (hf.continuous_fderiv one_ne_zero) hK

omit [CompleteSpace F] in
theorem smoothField_uniform_lipschitz_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x-smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f y‖ ≤ B*‖x-y‖ := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨B,hB,hDf⟩ := smoothField_uniform_derivative_bound_on_compact f hf
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
  refine ⟨B,hB,?_⟩
  intro j x hx y hy
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (contDiff_smoothField _ f hf.continuous).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) z)
    (fun z hz ↦ hDf j z hz) (hsub hy) (hsub hx)

omit [CompleteSpace F] in
theorem smoothField_uniform_holder_on_compact
    (f : EuclideanSpace ℝ (Fin m) → F) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x-smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f y‖ ≤ B*‖x-y‖^α := by
  obtain ⟨U,hU,hu⟩ := smoothField_uniform_bound_on_compact f hf.continuous hK
  obtain ⟨L,hL,hl⟩ := smoothField_uniform_lipschitz_on_compact f hf hK
  refine ⟨L+2*U,by positivity,?_⟩
  intro j x hx y hy
  by_cases hd : ‖x-y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x-y)) hd hα1
    exact (hl j x hx y hy).trans ((mul_le_mul_of_nonneg_left hp hL).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)))
  · have hp : 1 ≤ ‖x-y‖^α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x-smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f y‖ ≤ 2*U :=
      (norm_sub_le _ _).trans (by linarith [hu j x hx,hu j y hy])
    calc
      _ ≤ 2*U := hb
      _ ≤ 2*U*‖x-y‖^α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Potential
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}

theorem smoothField_uniform_two_jet_bounds
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 3 f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧
      (∀ j x, x ∈ K → ‖smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f x‖ ≤ B) ∧
      (∀ j x, x ∈ K → ‖fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) x‖ ≤ B) ∧
      (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f)) x‖ ≤ B) ∧
      (∀ j x, x ∈ K → ∀ y, y ∈ K →
        ‖fderiv ℝ (fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f)) x-
          fderiv ℝ (fderiv ℝ (smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f)) y‖ ≤ B*dist x y^α) := by
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
  let : CompleteSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hd1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := hd1.fderiv_right (by norm_num)
  obtain ⟨B₀,hB₀,h₀⟩ := smoothField_uniform_bound_on_compact f hf.continuous hK
  obtain ⟨B₁,hB₁,h₁⟩ := smoothField_uniform_derivative_bound_on_compact f hf1 hK
  obtain ⟨B₂,hB₂,h₂⟩ := smoothField_uniform_bound_on_compact _ hd2.continuous hK
  obtain ⟨H,hH,hholder⟩ := smoothField_uniform_holder_on_compact _ hd2 hK hα hα1
  let B := B₀+B₁+B₂+H+1
  have h₀B : B₀ ≤ B := by dsimp [B] <;> linarith
  have h₁B : B₁ ≤ B := by dsimp [B] <;> linarith
  have h₂B : B₂ ≤ B := by dsimp [B] <;> linarith
  have hHB : H ≤ B := by dsimp [B] <;> linarith
  refine ⟨B,by dsimp [B] <;> positivity,
    fun j x hx ↦ (h₀ j x hx).trans h₀B,fun j x hx ↦ (h₁ j x hx).trans h₁B,?_,?_⟩
  · intro j x hx
    rw [second_fderiv_smoothField _ f hf2]
    exact (h₂ j x hx).trans h₂B
  · intro j x hx y hy
    rw [second_fderiv_smoothField _ f hf2]
    simpa only [dist_eq_norm] using (hholder j x hx y hy).trans
      (mul_le_mul_of_nonneg_right hHB (Real.rpow_nonneg (norm_nonneg _) _))

/-- Smooth the potential, not its cofactor. This supplies periodic smooth
potentials with compact-uniform C² convergence and common C²,α bounds, so
cofactors formed afterwards retain their exact divergence identities. -/
theorem exists_periodic_smooth_potential_approximation
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 3 f)
    (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin m) → ℝ,
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K →
        TendstoUniformlyOn u f atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (u j)) (fderiv ℝ f) atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j))) (fderiv ℝ (fderiv ℝ f)) atTop K ∧
        ∃ B : ℝ, 0 < B ∧
          (∀ j x, x ∈ K → ‖u j x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (u j) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖fderiv ℝ (fderiv ℝ (u j)) x-fderiv ℝ (fderiv ℝ (u j)) y‖ ≤ B*dist x y^α) := by
  refine ⟨fun j ↦ smoothField (OAI.Analysis.PDE.Schauder.standardMollifier m j) f,
    fun j ↦ contDiff_smoothField _ f hf.continuous,
    fun j ↦ smoothField_latticePeriodic e b _ f hfp,?_⟩
  intro K hK
  obtain ⟨h₀,h₁,h₂⟩ := smoothField_two_jet_tendstoUniformlyOn_compact f (hf.of_le (by norm_num)) hK
  exact ⟨h₀,h₁,h₂,smoothField_uniform_two_jet_bounds f hf hK hα hα1⟩

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Composition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

variable {X F G : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth coefficient maps preserve uniform convergence and uniform Hölder
bounds on a bounded family of jets. -/
theorem smooth_composition_uniform_holder
    (Φ : F → G) (hΦ : ContDiff ℝ 1 Φ)
    (u : ℕ → X → F) (f : X → F) {K : Set X}
    (hc : TendstoUniformlyOn u f atTop K)
    {R H α : ℝ} (_ : 0 ≤ R) (hH : 0 ≤ H)
    (hu : ∀ j x, x ∈ K → ‖u j x‖ ≤ R)
    (hf : ∀ x, x ∈ K → ‖f x‖ ≤ R)
    (hh : ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖u j x-u j y‖ ≤ H*dist x y^α) :
    TendstoUniformlyOn (fun j x ↦ Φ (u j x)) (fun x ↦ Φ (f x)) atTop K ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ K → ‖Φ (u j x)‖ ≤ C) ∧
      (∀ j x, x ∈ K → ∀ y, y ∈ K →
        ‖Φ (u j x)-Φ (u j y)‖ ≤ C*dist x y^α) := by
  obtain ⟨L,hL⟩ := hΦ.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : F) R) (isCompact_closedBall (0 : F) R)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn
    hΦ.continuous.continuousOn
  have hu' j x (hx : x ∈ K) : u j x ∈ closedBall (0 : F) R := by
    simpa only [mem_closedBall,dist_zero_right] using hu j x hx
  have hf' x (hx : x ∈ K) : f x ∈ closedBall (0 : F) R := by
    simpa only [mem_closedBall,dist_zero_right] using hf x hx
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hLp : 0 < (L : ℝ)+1 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc
      (ε/((L : ℝ)+1)) (div_pos hε hLp)] with j hj
    intro x hx
    have h := hL.dist_le_mul _ (hf' x hx) _ (hu' j x hx)
    have hbound : (L : ℝ)*dist (f x) (u j x) < ε := by
      calc
        (L : ℝ)*dist (f x) (u j x) ≤ ((L : ℝ)+1)*dist (f x) (u j x) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < ((L : ℝ)+1)*(ε/((L : ℝ)+1)) :=
          mul_lt_mul_of_pos_left (hj x hx) hLp
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hLp)
    exact h.trans_lt hbound
  · refine ⟨max M 0+(L : ℝ)*H+1,by positivity,?_,?_⟩
    · intro j x hx
      exact (hM _ (hu' j x hx)).trans (by nlinarith [le_max_left M 0,L.coe_nonneg])
    · intro j x hx y hy
      have h := hL.dist_le_mul _ (hu' j x hx) _ (hu' j y hy)
      rw [dist_eq_norm,dist_eq_norm] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (hh j x hx y hy) L.coe_nonneg).trans ?_)
      have hLH : (L : ℝ)*H ≤ max M 0+(L : ℝ)*H+1 := by nlinarith [le_max_right M 0]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hLH (Real.rpow_nonneg dist_nonneg α)

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CoordinateTransport
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

theorem second_fderiv_comp_between {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] F) (x v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) x v w =
      fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) :=
    (hu.comp L.contDiff).fderiv_right (by norm_num)
  have he : (fun y ↦ fderiv ℝ (u ∘ L) y w) = fun y ↦ fderiv ℝ u (L y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
    rfl
  rw [← OAI.Analysis.PDE.Schauder.fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y ↦ fderiv ℝ u (L y) (L w)) = (fun y ↦ fderiv ℝ u y (L w)) ∘ L := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply,
    OAI.Analysis.PDE.Schauder.fderiv_apply_const _ (L x) (L w) (L v) (hD.differentiable one_ne_zero _)]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderIsometry
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.isometryFirstENormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.isometryFirstENormedSpace
local instance isometrySecondENormedGroup_rc099d9_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isometrySecondENormedSpace_rc099d9_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.Normed.Function.Holder.isometryFirstFNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.isometryFirstFNormedSpace
local instance isometrySecondFNormedGroup_rc099d9_1 : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance isometrySecondFNormedSpace_rc099d9_1 : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
theorem bilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [h]
  calc
    _ ≤ ‖B (e v)‖ * ‖e w‖ := (B (e v)).le_opNorm _
    _ ≤ (‖B‖ * ‖e v‖) * ‖e w‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [e.norm_map, e.norm_map]

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Isometry
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem first_fderiv_isometric_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f : F → ℝ) (hf : Differentiable ℝ f) (x : E) :
    ‖fderiv ℝ (f ∘ L) x‖ ≤ ‖fderiv ℝ f (L x)‖ := by
  have he : fderiv ℝ (f ∘ L) x = (fderiv ℝ f (L x)).comp L.toContinuousLinearEquiv.toContinuousLinearMap :=
    ((hf (L x)).hasFDerivAt.comp x L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [he]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,L.norm_map] using (fderiv ℝ f (L x)).le_opNorm (L v)

theorem first_fderiv_isometric_sub_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f g : F → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x y : E) :
    ‖fderiv ℝ (f ∘ L) x-fderiv ℝ (g ∘ L) y‖ ≤
      ‖fderiv ℝ f (L x)-fderiv ℝ g (L y)‖ := by
  have hf' := ((hf (L x)).hasFDerivAt.comp x L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  have hg' := ((hg (L y)).hasFDerivAt.comp y L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ L) x = _ at hf'
  change fderiv ℝ (g ∘ L) y = _ at hg'
  rw [hf',hg']
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖fderiv ℝ f (L x) (L v)-fderiv ℝ g (L y) (L v)‖ ≤ _
  simpa only [sub_apply,L.norm_map] using
    (fderiv ℝ f (L x)-fderiv ℝ g (L y)).le_opNorm (L v)

attribute [local instance] OAI.Analysis.Calculus.Coefficients.firstENormedGroup
attribute [local instance] OAI.Analysis.Calculus.Coefficients.firstENormedSpace
local instance secondENormedGroup_rc099d9_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.Calculus.Coefficients.firstFNormedGroup
attribute [local instance] OAI.Analysis.Calculus.Coefficients.firstFNormedSpace
local instance secondFNormedGroup_rc099d9_1 : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
theorem second_fderiv_isometric_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f : F → ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ L)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) (L x)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback L
  intro v w
  exact OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between f hf L.toContinuousLinearEquiv.toContinuousLinearMap x v w

theorem second_fderiv_isometric_sub_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f g : F → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ L)) x-fderiv ℝ (fderiv ℝ (g ∘ L)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) (L x)-fderiv ℝ (fderiv ℝ g) (L y)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback L
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between f hf L.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between g hg L.toContinuousLinearEquiv.toContinuousLinearMap y v w)

theorem first_jet_uniform_isometric_pullback
    (L : E ≃ₗᵢ[ℝ] F) (u : ℕ → F → ℝ) (f : F → ℝ)
    (hu : ∀ j, Differentiable ℝ (u j)) (hf : Differentiable ℝ f) {K : Set E}
    (h : TendstoUniformlyOn (fun j ↦ fderiv ℝ (u j)) (fderiv ℝ f) atTop (L '' K)) :
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (u j ∘ L)) (fderiv ℝ (f ∘ L)) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff (α := F →L[ℝ] ℝ)).mp h ε hε] with j hj
  intro x hx
  have hn := first_fderiv_isometric_sub_norm_le L f (u j) hf (hu j) x x
  simpa only [dist_eq_norm] using
    hn.trans_lt (by simpa only [dist_eq_norm] using hj (L x) ⟨x,hx,rfl⟩)

theorem second_jet_uniform_isometric_pullback
    (L : E ≃ₗᵢ[ℝ] F) (u : ℕ → F → ℝ) (f : F → ℝ)
    (hu : ∀ j, ContDiff ℝ 2 (u j)) (hf : ContDiff ℝ 2 f) {K : Set E}
    (h : TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j)))
      (fderiv ℝ (fderiv ℝ f)) atTop (L '' K)) :
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j ∘ L)))
      (fderiv ℝ (fderiv ℝ (f ∘ L))) atTop K := by
  refine (Metric.tendstoUniformlyOn_iff (α := E →L[ℝ] E →L[ℝ] ℝ)).mpr ?_
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff (α := F →L[ℝ] F →L[ℝ] ℝ)).mp h ε hε] with j hj
  intro x hx
  have hn := second_fderiv_isometric_sub_norm_le L f (u j) hf (hu j) x x
  have hjx := hj (L x) ⟨x,hx,rfl⟩
  rw [dist_eq_norm] at hjx ⊢
  exact hn.trans_lt hjx

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_FourSlots
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem exists_isometric_periodic_smooth_potential_approximation {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : E → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (v j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (v j)) ∧
      ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn v f atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (v j)) (fderiv ℝ f) atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (v j))) (fderiv ℝ (fderiv ℝ f)) atTop K ∧
        ∃ B : ℝ, 0 < B ∧
          (∀ j x, x ∈ K → ‖v j x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (v j) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (v j)) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖fderiv ℝ (fderiv ℝ (v j)) x-fderiv ℝ (fderiv ℝ (v j)) y‖ ≤ B*dist x y^α) := by
  let f' := f ∘ L.symm
  let e' := L.symm.toContinuousLinearEquiv.trans e
  have hf' : ContDiff ℝ 3 f' := hf.comp L.symm.contDiff
  have hp' : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e' b f' := by
    intro x l
    simpa [e',f'] using hfp (L.symm x) l
  have heq : f' ∘ L = f := by funext x; simp [f']
  obtain ⟨u,hu,hup,hudata⟩ := exists_periodic_smooth_potential_approximation e' b f' hf' hp' hα hα1
  refine ⟨fun j ↦ u j ∘ L,fun j ↦ (hu j).comp L.contDiff,?_,?_⟩
  · intro j x l
    have h := hup j (L x) l
    simpa [e'] using h
  · intro K hK
    obtain ⟨h₀,h₁,h₂,B,hB,hB₀,hB₁,hB₂,hBH⟩ := hudata (L '' K) (hK.image L.continuous)
    refine ⟨?_,?_,?_,B,hB,?_,?_,?_,?_⟩
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₀ ε hε] with j hj
      intro x hx
      simpa [f'] using hj (L x) ⟨x,hx,rfl⟩
    · have h := first_jet_uniform_isometric_pullback L u f'
        (fun j ↦ (hu j).differentiable (by simp)) (hf'.differentiable (by norm_num)) h₁
      rwa [heq] at h
    · have h := second_jet_uniform_isometric_pullback L u f'
        (fun j ↦ (hu j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hf'.of_le (by norm_num)) h₂
      rwa [heq] at h
    · intro j x hx
      exact hB₀ j (L x) ⟨x,hx,rfl⟩
    · intro j x hx
      exact (first_fderiv_isometric_norm_le L (u j) ((hu j).differentiable (by simp)) x).trans
        (hB₁ j (L x) ⟨x,hx,rfl⟩)
    · intro j x hx
      exact (second_fderiv_isometric_norm_le L (u j) ((hu j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) x).trans
        (hB₂ j (L x) ⟨x,hx,rfl⟩)
    · intro j x hx y hy
      apply (second_fderiv_isometric_sub_norm_le L (u j) (u j)
        ((hu j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) ((hu j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) x y).trans
      simpa only [L.isometry.dist_eq] using hBH j (L x) ⟨x,hx,rfl⟩ (L y) ⟨y,hy,rfl⟩

theorem exists_fourSlot_periodic_smooth_potential_approximation {n : ℕ}
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (v j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (v j)) ∧
      ∀ K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), IsCompact K →
        TendstoUniformlyOn v f atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (v j)) (fderiv ℝ f) atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (v j))) (fderiv ℝ (fderiv ℝ f)) atTop K ∧
        ∃ B : ℝ, 0 < B ∧
          (∀ j x, x ∈ K → ‖v j x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (v j) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (v j)) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖fderiv ℝ (fderiv ℝ (v j)) x-fderiv ℝ (fderiv ℝ (v j)) y‖ ≤ B*dist x y^α) :=
  exists_isometric_periodic_smooth_potential_approximation (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n) e b f hf hfp hα hα1

end OAI.Analysis.Calculus.Coefficients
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

theorem mooreCofactor_isHermitian (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : (mooreCofactor n A).IsHermitian := by
  rw [Matrix.IsHermitian, mooreCofactor, quaternionMatrix_conjTranspose_real_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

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
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderOperator
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorFirstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorFirstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.coefficientNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.coefficientNormedSpace
theorem norm_hessianCLM_apply_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.hessianCLM f‖ ≤ ‖f‖ := (le_max_right _ _).trans (le_max_right _ _)

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_RankOneFrame
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, rankOne ℝ (A (b j)) (b j) := by
  ext x
  simp only [sum_apply, rankOne_apply]
  calc
    A x = A (∑ j, inner ℝ (b j) x • b j) := by rw [b.sum_repr']
    _ = ∑ j, inner ℝ (b j) x • A (b j) := by simp only [map_sum, map_smul]

omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_double_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • rankOne ℝ (b i) (b j) := by
  ext x
  simp only [sum_apply, smul_apply, rankOne_apply]
  calc
    A x = ∑ j, inner ℝ (b j) x • A (b j) := by
      have h := congrArg (fun T : E →L[ℝ] E ↦ T x) (operator_rankOne_basis b A)
      simpa only [sum_apply, rankOne_apply] using h
    _ = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • (inner ℝ (b j) x • b i) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← b.sum_repr' (A (b j))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, smul_smul, mul_comm]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Coercivity
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- A compact family of strictly positive continuous quadratic symbols has a
uniform positive ellipticity constant. -/
theorem uniform_positive_quadratic_lower
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsphere : (sphere (0 : E) 1).Nonempty) (q : X → E → ℝ)
    (hq : ContinuousOn (fun p : X × E ↦ q p.1 p.2) (K ×ˢ sphere 0 1))
    (hpos : ∀ x ∈ K, ∀ v ≠ 0, 0 < q x v)
    (hscale : ∀ x ∈ K, ∀ (r : ℝ) v, q x (r • v) = r ^ 2 * q x v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ q x v := by
  obtain ⟨p, hp, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
    (hKne.prod hsphere) hq
  have hpnorm : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
  have hpne : p.2 ≠ 0 := by intro h; simp [h] at hpnorm
  refine ⟨q p.1 p.2, hpos p.1 hp.1 p.2 hpne, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hz := hscale x hx 0 (0 : E)
    simpa using hz.ge
  · let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
    have hvu : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv]
    have hqu : q p.1 p.2 ≤ q x u :=
      hmin (show (x, u) ∈ K ×ˢ sphere 0 1 from
        ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hu⟩)
    calc
      q p.1 p.2 * ‖v‖ ^ 2 ≤ q x u * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hqu (sq_nonneg _)
      _ = q x (‖v‖ • u) := (mul_comm _ _).trans (hscale x hx ‖v‖ u).symm
      _ = q x v := by rw [hvu]

theorem quaternionForm_smul_vector {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r : ℝ) (g : Fin n → Quaternion ℝ) :
    quaternionForm C (r • g) = r ^ 2 • quaternionForm C g := by
  simp [quaternionForm, Pi.smul_apply, smul_smul, Finset.smul_sum, pow_two]

theorem fourSlot_unitSphere_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (sphere (0 : CoordinateSpace n 4) 1).Nonempty := by
  let i : Fin n × Fin 4 := (⟨0, by omega⟩, 0)
  refine ⟨coordinateVector i, ?_⟩
  simp [coordinateVector]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Moore_Adjugate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The cofactor adjugate identity, including singular quaternionic matrices. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix

theorem realTrace_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A - B) = realTrace A - realTrace B := by simp [realTrace]

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Outer
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Rank-one affine dependence in arbitrary quaternionic directions. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion

theorem exists_right_inverse_of_mulVec_injective {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hi : Function.Injective A.mulVec) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 := by
  have hs : Function.Surjective (quaternionMulVecLinear A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  refine ⟨C, ?_⟩
  apply Matrix.ext
  intro i j
  have h := congrFun (hv (Pi.single j 1)) i
  change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
  change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
  simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h

theorem columnExtension_mulVec {n : ℕ} (v x : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ x = fun i ↦ x i +
      (v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) * x k := by
  funext i
  rw [columnExtension, Matrix.add_mulVec, Matrix.one_mulVec]
  change x i + (∑ j, ((v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) *
    (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) j) * x j) = _
  simp [Pi.single_apply, mul_ite, ite_mul]

theorem columnExtension_mulVec_injective {n : ℕ} (v : Fin n → Quaternion ℝ)
    (k : Fin n) (hk : v k ≠ 0) : Function.Injective (columnExtension v k).mulVec := by
  change Function.Injective (quaternionMulVecLinear (columnExtension v k))
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have he : columnExtension v k *ᵥ x = 0 := hx
  have hh := congrFun he k
  rw [columnExtension_mulVec] at hh
  simp only [Pi.single_eq_same, Pi.zero_apply] at hh
  have hvx : v k * x k = 0 := by
    calc
      v k * x k = x k + (v k - 1) * x k := by noncomm_ring
      _ = 0 := hh
  have hxk : x k = 0 := (mul_eq_zero.mp hvx).resolve_left hk
  funext i
  have hi := congrFun he i
  rw [columnExtension_mulVec] at hi
  simpa only [hxk, mul_zero, add_zero] using hi

theorem columnExtension_column {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ Pi.single k 1 = v := by
  rw [columnExtension_mulVec]
  funext i
  simp

theorem outer_congruence {n : ℕ} (B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (v : Fin n → Quaternion ℝ) : B * OAI.Analysis.Calculus.Quaternion.outer v * Bᴴ = OAI.Analysis.Calculus.Quaternion.outer (B *ᵥ v) := by
  change B * vecMulVec v (star v) * Bᴴ = vecMulVec (B *ᵥ v) (star (B *ᵥ v))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem coordinateProjector_eq_outer {n : ℕ} (k : Fin n) :
    coordinateProjector n k = OAI.Analysis.Calculus.Quaternion.outer (Pi.single k (1 : Quaternion ℝ)) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [coordinateProjector, OAI.Analysis.Calculus.Quaternion.outer, hi, hj]

theorem columnExtension_projector {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k * coordinateProjector n k * (columnExtension v k)ᴴ = OAI.Analysis.Calculus.Quaternion.outer v := by
  rw [coordinateProjector_eq_outer, outer_congruence, columnExtension_column]

/-- Affineness in a completely arbitrary quaternionic rank-one direction. -/
theorem mooreDet_add_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n A +
      t * (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A) := by
  by_cases hv : v = 0
  · subst v
    have hz : OAI.Analysis.Calculus.Quaternion.outer (0 : Fin n → Quaternion ℝ) = 0 := by ext i j <;> simp [OAI.Analysis.Calculus.Quaternion.outer]
    simp only [hz, smul_zero, add_zero, sub_self, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    let B := columnExtension v k
    obtain ⟨C, hBC⟩ := exists_right_inverse_of_mulVec_injective B
      (columnExtension_mulVec_injective v k hk)
    let D := C * A * Cᴴ
    have hstar : Cᴴ * Bᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hBC, Matrix.conjTranspose_one]
    have hbase : B * D * Bᴴ = A := by
      calc
        B * D * Bᴴ = (B * C) * A * (Cᴴ * Bᴴ) := by simp only [D, Matrix.mul_assoc]
        _ = A := by rw [hBC, hstar, Matrix.one_mul, Matrix.mul_one]
    have hproj : B * coordinateProjector n k * Bᴴ = OAI.Analysis.Calculus.Quaternion.outer v := columnExtension_projector v k
    have hrep (s : ℝ) : B * (D + s • coordinateProjector n k) * Bᴴ = A + s • OAI.Analysis.Calculus.Quaternion.outer v := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hbase, hproj]
    have hf (s : ℝ) : mooreDet n (A + s • OAI.Analysis.Calculus.Quaternion.outer v) = (complexify B).det.re *
        (mooreDet n D + s * (mooreDet n (D + coordinateProjector n k) - mooreDet n D)) := by
      rw [← hrep s, mooreDet_congruence, mooreDet_add_coordinate]
    have h0 := hf 0
    have h1 := hf 1
    simp only [zero_smul, add_zero, zero_mul] at h0
    simp only [one_smul, one_mul] at h1
    linear_combination hf t - (1 - t) * h0 - t * h1

theorem mooreDifferential_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A := by
  have hc : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
      (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A) 0 := by
    simp_rw [mooreDet_add_outer]
    convert! ((hasDerivAt_id (0 : ℝ)).mul_const
      (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A)).const_add (mooreDet n A) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hd := hasDerivAt_mooreDet_affine A (OAI.Analysis.Calculus.Quaternion.outer v) 0
  simpa only [zero_smul, add_zero] using hd.unique hc

theorem mooreDet_add_outer_differential {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) := by
  rw [mooreDet_add_outer, mooreDifferential_outer]

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_NormalBounded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem continuous_quaternionForm_re {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} {z : X → Fin n → Q}
    (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ (quaternionForm (A x) (z x)).re) := by
  apply Quaternion.continuous_re.comp
  unfold quaternionForm
  fun_prop

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_EllipticData
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem logPrincipalSymbol_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (v : CoordinateSpace n 4) (hv : v ≠ 0) :
    0 < logPrincipalSymbol A v := by
  have hd := OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA
  obtain ⟨C, hAC, hCA⟩ := OAI.LinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef A hA
  apply div_pos _ hd
  apply mooreDifferential_outer_pos A C _ hA hAC hCA hd
  intro hz
  have hzero : OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (0 : Fin n × Fin 4 → ℝ) = 0 := by
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap]
  have heq := OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective (hz.trans hzero.symm)
  apply hv
  ext i
  exact congrFun heq i

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_TraceDual
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem traceRight_rankOne (H : E →L[ℝ] E) (u v : E) :
    traceRight H (rankOne ℝ u v) = inner ℝ v (H u) := by
  change LinearMap.trace ℝ E ((rankOne ℝ u v).toLinearMap * H.toLinearMap) = _
  rw [LinearMap.trace_mul_comm]
  have heq : H.comp (rankOne ℝ u v) = rankOne ℝ (H u) v := by
    ext x
    simp [rankOne_apply]
  change LinearMap.trace ℝ E (H.comp (rankOne ℝ u v)).toLinearMap = _
  rw [heq, trace_rankOne]

theorem symmetricTraceDual_represents {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    traceRight H (symmetricTraceDual b L) = L H := by
  conv_rhs => rw [operator_rankOne_double_basis b H]
  simp only [symmetricTraceDual, map_sum, map_smul, map_add,
    traceRight_rankOne, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hs : inner ℝ (b j) (H (b i)) = inner ℝ (b i) (H (b j)) := by
    exact (hH (b j) (b i)).symm.trans (real_inner_comm _ _)
  rw [hs]
  ring

/-- In particular the representative has exactly the given rank-one symbol. -/
theorem symmetricTraceDual_symbol {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) (v : E) :
    inner ℝ v (symmetricTraceDual b L v) = L (rankOne ℝ v v) := by
  have hr : (rankOne ℝ v v).toLinearMap.IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [real_inner_comm x v]
    ring
  have h := symmetricTraceDual_represents b L (rankOne ℝ v v) hr
  have hc : traceRight (rankOne ℝ v v) (symmetricTraceDual b L) =
      traceRight (symmetricTraceDual b L) (rankOne ℝ v v) := by
    change LinearMap.trace ℝ E
      ((symmetricTraceDual b L).toLinearMap * (rankOne ℝ v v).toLinearMap) =
      LinearMap.trace ℝ E
        ((rankOne ℝ v v).toLinearMap * (symmetricTraceDual b L).toLinearMap)
    rw [LinearMap.trace_mul_comm]
  rw [hc, traceRight_rankOne] at h
  exact h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RealOperator
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

theorem operatorCoordinateMatrix_rankOne {n s : ℕ} (v : CoordinateSpace n s) :
    operatorCoordinateMatrix (rankOne ℝ v v) = fun i j ↦ v i * v j := by
  ext i j
  change inner ℝ (rankOne ℝ v v (coordinateVector i)) (coordinateVector j) = v i * v j
  simp [rankOne_apply, coordinateVector,
    EuclideanSpace.inner_single_right]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_RealOperator
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

theorem contDiff_detRealOperator (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (detRealOperator (n := n)) := by
  unfold detRealOperator OAI.Analysis.PDE.Elliptic.symmetricTraceDual
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  change ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) Q ↦
    (OAI.LinearAlgebra.Moore.mooreDifferential n A
      (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix
        (rankOne ℝ ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) i)
          ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) j)))) / 2) • _)
  exact ((OAI.LinearAlgebra.Moore.contDiff_mooreDifferential_left n k _).div_const 2).smul contDiff_const

theorem detRealOperator_symbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) =
      OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)) := by
  rw [detRealOperator, OAI.Analysis.PDE.Elliptic.symmetricTraceDual_symbol]
  change OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots
    (operatorCoordinateMatrix (rankOne ℝ v v))) = _
  rw [operatorCoordinateMatrix_rankOne, OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne]

theorem detRealOperator_symbol_eq_log {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) = OAI.LinearAlgebra.Moore.mooreDet n A * logPrincipalSymbol A v := by
  rw [detRealOperator_symbol, logPrincipalSymbol]
  exact (mul_div_cancel₀ _ (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA).ne').symm

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Polarization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Quaternion

noncomputable section

section Trilinear
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Cubic polarization, without any symmetry assumption on the trilinear form. -/
theorem trilinear_six_term (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W)
    (hB : ∀ x, B x x x = 0) (x y z : V) :
    B x y z + B x z y + B y x z + B y z x + B z x y + B z y x = 0 := by
  have hpoly :
      B x y z + B x z y + B y x z + B y z x + B z x y + B z y x =
      B (x + y + z) (x + y + z) (x + y + z) - B (x + y) (x + y) (x + y) -
        B (x + z) (x + z) (x + z) - B (y + z) (y + z) (y + z) +
        B x x x + B y y y + B z z z := by
    simp only [map_add, LinearMap.add_apply]
    abel
  simpa only [hB, sub_zero, add_zero] using hpoly

end Trilinear

section Contraction
variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]

theorem cubicContraction_swap12 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T j i k) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C j i k) = cubicContraction T C := by
  unfold cubicContraction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT j i k]

theorem cubicContraction_swap23 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T i k j) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C i k j) = cubicContraction T C := by
  unfold cubicContraction
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT i k j]

/-- A cubic symbol vanishing on every diagonal annihilates every symmetric
third-order tensor. This is the algebraic passage from symbols to the
third derivatives in the cofactor-divergence identity. -/
theorem trilinear_symmetric_contraction_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W) (hB : ∀ x, B x x x = 0)
    (e : ι → V) (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k) (h23 : ∀ i j k, T i j k = T i k j) :
    cubicContraction T (fun i j k => B (e i) (e j) (e k)) = 0 := by
  let C := fun i j k => B (e i) (e j) (e k)
  have hz : cubicContraction T (fun i j k =>
      C i j k + C i k j + C j i k + C j k i + C k i j + C k j i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    dsimp only
    rw [show C i j k + C i k j + C j i k + C j k i + C k i j + C k j i = 0 from
      trilinear_six_term B hB (e i) (e j) (e k), smul_zero]
  have hcycle : cubicContraction T (fun i j k => C j k i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C i k j) := cubicContraction_swap12 T h12 _
      _ = _ := cubicContraction_swap23 T h23 C
  have hcycle' : cubicContraction T (fun i j k => C k i j) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j i k) := cubicContraction_swap23 T h23 _
      _ = _ := cubicContraction_swap12 T h12 C
  have hreverse : cubicContraction T (fun i j k => C k j i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j k i) := cubicContraction_swap23 T h23 _
      _ = _ := hcycle
  simp only [cubicContraction, smul_add, Finset.sum_add_distrib] at hz
  change cubicContraction T C + cubicContraction T (fun i j k => C i k j) +
    cubicContraction T (fun i j k => C j i k) + cubicContraction T (fun i j k => C j k i) +
    cubicContraction T (fun i j k => C k i j) + cubicContraction T (fun i j k => C k j i) = 0 at hz
  rw [cubicContraction_swap23 T h23 C, cubicContraction_swap12 T h12 C,
    hcycle, hcycle', hreverse] at hz
  have h6 : (6 : ℝ) • cubicContraction T C = 0 := by
    calc
      _ = cubicContraction T C + cubicContraction T C + cubicContraction T C +
          cubicContraction T C + cubicContraction T C + cubicContraction T C := by module
      _ = 0 := hz
  exact (smul_eq_zero_iff_right (by norm_num : (6 : ℝ) ≠ 0)).mp h6

end Contraction
end
end OAI.Analysis.Calculus.Quaternion
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_ThirdTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Cubic symbol cancellation implies cancellation against symmetric third tensors. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]

omit [DecidableEq ι] in
theorem coefficientTrilinear_apply (C : ι → ι → ι → W) (x y z : ι → ℝ) :
    coefficientTrilinear C x y z = ∑ i, ∑ j, ∑ k, (x i * y j * z k) • C i j k := by
  simp [coefficientTrilinear, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_smul, mul_assoc]

theorem coefficientTrilinear_single (C : ι → ι → ι → W) (i j k : ι) :
    coefficientTrilinear C (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = C i j k := by
  simp [coefficientTrilinear_apply, Pi.single_apply]

theorem linearMap_matrix_expansion (L : Matrix ι ι ℝ →ₗ[ℝ] W) (A : Matrix ι ι ℝ) :
    L A = ∑ i, ∑ j, A i j • L (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  congr 1
  ext i
  congr 1
  ext j
  rw [← map_smul]
  congr 1
  simp

theorem coefficientTrilinear_diagonal (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (x : ι → ℝ) :
    coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x =
      ∑ i, x i • L i (fun j k => x j * x k) := by
  rw [coefficientTrilinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [linearMap_matrix_expansion (L i) (fun j k => x j * x k)]
  simp only [Finset.smul_sum, smul_smul, mul_assoc]

/-- A cubic rank-one identity suffices for an arbitrary symmetric third tensor. -/
theorem symmetric_third_tensor_cancellation
    (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (hL : ∀ x : ι → ℝ, ∑ i, x i • L i (fun j k => x j * x k) = 0)
    (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k)
    (h23 : ∀ i j k, T i j k = T i k j) :
    ∑ i, L i (T i) = 0 := by
  have hB (x : ι → ℝ) :
      coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x = 0 := by
    rw [coefficientTrilinear_diagonal, hL]
  have h := trilinear_symmetric_contraction_zero
    (coefficientTrilinear (fun i j k => L i (Matrix.single j k 1))) hB
    (fun i => Pi.single i 1) T h12 h23
  simp only [coefficientTrilinear_single, cubicContraction] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  apply Finset.sum_congr rfl
  intro i _
  exact linearMap_matrix_expansion (L i) (T i)

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CofactorSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The algebraic principal symbol of divergence of a Hessian cofactor. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix

variable {m s : Type*} [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]

omit [DecidableEq m] [DecidableEq s] in
theorem hessianSymbol_rankOne (e : s → Q) (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (ξ : m × s → ℝ) (b : m) :
    (∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r)) =
      (star (gradientMap e ξ) ᵥ* D (outer (gradientMap e ξ))) b := by
  simp only [hessianSymbolComponent, LinearMap.coe_mk, AddHom.coe_mk,
    hessianMap_rankOne, Fintype.sum_prod_type, Matrix.vecMul, dotProduct,
    Pi.star_apply, gradientMap, star_sum, Quaternion.star_smul, Finset.sum_mul,
    smul_mul_assoc]

/-- The exact algebraic cancellation used for the divergence of a Hessian cofactor.
The hypothesis is only a property of its linearized matrix map; all differential
information is contained in the symmetric third tensor `T`. -/
theorem hessian_cofactor_symbol_zero (e : s → Q)
    (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (hD : ∀ g : m → Q, star g ᵥ* D (outer g) = 0)
    (T : (m × s) → (m × s) → (m × s) → ℝ)
    (h12 : ∀ p q r, T p q r = T q p r)
    (h23 : ∀ p q r, T p q r = T p r q) (b : m) :
    strongDivergence e (fun p => D (hessianMap e (T p))) b = 0 := by
  have hL (ξ : m × s → ℝ) :
      ∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r) = 0 := by
    rw [hessianSymbol_rankOne, hD]
    rfl
  have h := symmetric_third_tensor_cancellation
    (fun p => hessianSymbolComponent e D p b) hL T h12 h23
  simpa only [strongDivergence, Fintype.sum_prod_type, hessianSymbolComponent,
    LinearMap.coe_mk, AddHom.coe_mk] using h

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_ThirdDerivatives
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

theorem thirdDerivative_swap12 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w := by
  have h := ((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt
    (by norm_num)).eq u v
  exact congrArg (fun L => L w) h

theorem fderiv_second_apply (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp

theorem thirdDerivative_swap23 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v := by
  have heq : (fun y => fderiv ℝ (fderiv ℝ f) y v w) =ᶠ[nhds x]
      (fun y => fderiv ℝ (fderiv ℝ f) y w v) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact (hy.isSymmSndFDerivAt (by norm_num)).eq v w
  have h := congrArg (fun L : E →L[ℝ] F => L u) (heq.fderiv_eq (𝕜 := ℝ))
  simpa only [fderiv_second_apply hf] using h

end General

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_DirectionalHessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Hessian conservation along arbitrary fixed real directions. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix Matrix.Norms.Elementwise

variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]

omit [DecidableEq m] [DecidableEq s] in
theorem hasFDerivAt_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalRealHessian d f)
      (ContinuousLinearMap.pi fun q => ContinuousLinearMap.pi fun r =>
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x).flip (d q)).flip (d r)) x := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply hasFDerivAt_pi.mpr
  intro q
  apply hasFDerivAt_pi.mpr
  intro r
  simpa [directionalRealHessian] using!
    (hH.hasFDerivAt.clm_apply (hasFDerivAt_const (d q) x)).clm_apply
      (hasFDerivAt_const (d r) x)

omit [DecidableEq m] [DecidableEq s] in
theorem fderiv_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalRealHessian d f) x (d p) = directionalThirdTensor d f x p := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (q r : m × s) :=
    (hH.clm_apply (differentiableAt_const (d q))).clm_apply (differentiableAt_const (d r))
  change (fderiv ℝ (fun y q r => fderiv ℝ (fderiv ℝ f) y (d q) (d r)) x (d p) :
      (m × s) → (m × s) → ℝ) =
    fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (d p) (d q) (d r)
  rw [fderiv_pi (fun q => differentiableAt_pi.mpr (he q))]
  ext q r
  simp only [ContinuousLinearMap.pi_apply]
  rw [fderiv_pi (he q)]
  exact fderiv_second_apply hf _ _ _

omit [DecidableEq m] [DecidableEq s] in
theorem hasFDerivAt_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalHessian e d f)
      ((hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x)) x := by
  simpa only using! (hessianCLM e).hasFDerivAt.comp x
    (hasFDerivAt_directionalRealHessian d hf).differentiableAt.hasFDerivAt

omit [DecidableEq m] [DecidableEq s] in
theorem fderiv_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalHessian e d f) x (d p) =
      hessianMap e (directionalThirdTensor d f x p) := by
  have hF : fderiv ℝ (directionalHessian e d f) x =
      (hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x) := by
    simpa only using! (hasFDerivAt_directionalHessian e d hf).fderiv
  rw [hF]
  change hessianMap e (fderiv ℝ (directionalRealHessian d f) x (d p)) = _
  rw [fderiv_directionalRealHessian d hf]

/-- Conservation for a differentiable matrix function whose linearized cubic
symbol vanishes. This lemma is specialized to the actual Moore cofactor below. -/
theorem directionalHessian_conservation (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x)
    (C : Matrix m m Q → Matrix m m Q)
    (hC : DifferentiableAt ℝ C (directionalHessian e d f x))
    (hnull : ∀ g : m → Q,
      star g ᵥ* (fderiv ℝ C (directionalHessian e d f x) (outer g)) = 0) (b : m) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p)) b = 0 := by
  have hd (p : m × s) :
      fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p) =
        fderiv ℝ C (directionalHessian e d f x)
          (hessianMap e (directionalThirdTensor d f x p)) := by
    have hF : fderiv ℝ (fun y => C (directionalHessian e d f y)) x =
        (fderiv ℝ C (directionalHessian e d f x)).comp
          (fderiv ℝ (directionalHessian e d f) x) := by
      simpa only [Function.comp_def] using!
        fderiv_comp x hC (hasFDerivAt_directionalHessian e d hf).differentiableAt
    rw [hF]
    simp only [ContinuousLinearMap.comp_apply, fderiv_directionalHessian e d hf]
  simp only [hd]
  apply hessian_cofactor_symbol_zero e (fderiv ℝ C (directionalHessian e d f x)).toLinearMap
    hnull (directionalThirdTensor d f x)
  · intro p q r
    exact thirdDerivative_swap12 hf _ _ _
  · intro p q r
    exact thirdDerivative_swap23 hf _ _ _

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Moore_NullLagrangian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The rank-one differential identity of the Moore cofactor, the algebraic
null-Lagrangian input to cofactor divergence. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem outerVariation_isHermitian {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    (outerVariation v w).IsHermitian := by
  change (outerVariation v w)ᴴ = outerVariation v w
  simp only [outerVariation, Matrix.conjTranspose_add, Matrix.conjTranspose_vecMulVec,
    star_star, add_comm]

theorem hasDerivAt_outer {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    HasDerivAt (fun s : ℝ ↦ OAI.Analysis.Calculus.Quaternion.outer (v + s • w)) (outerVariation v w) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hi : HasDerivAt (fun s : ℝ ↦ v i + s • w i) (w i) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w i)).const_add (v i) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hj : HasDerivAt (fun s : ℝ ↦ v j + s • w j) (w j) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w j)).const_add (v j) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hstar := quaternionStarCLM.hasFDerivAt.comp_hasDerivAt 0 hj
  change HasDerivAt (fun s : ℝ ↦ star (v j + s • w j)) (star (w j)) 0 at hstar
  have hprod := hi.mul hstar
  change HasDerivAt (fun s : ℝ ↦ (v i + s • w i) * star (v j + s • w j))
    (w i * star (v j + 0 • w j) + (v i + 0 • w i) * star (w j)) 0 at hprod
  simpa only [OAI.Analysis.Calculus.Quaternion.outer, outerVariation, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
    zero_smul, add_zero, Pi.add_apply, Pi.smul_apply] using hprod

theorem mooreDifferential_outerVariation_update {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDifferential n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) (outerVariation v w) =
      mooreDifferential n A (outerVariation v w) := by
  by_cases ht : t = 0
  · simp [ht]
  have hL : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w)))
      (mooreDifferential n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) (t • outerVariation v w)) 0 := by
    let F : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s ↦ A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w)
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ F s i j) ((t • outerVariation v w) i j) 0 := by
      have ho := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_outer v w) i) j
      change HasDerivAt (fun s ↦ A i j + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w) i j)
        (t • outerVariation v w i j) 0
      exact (ho.const_smul t).const_add (A i j)
    simpa only [F, zero_smul, add_zero] using
      hasDerivAt_mooreDet_path n F (t • outerVariation v w) 0 hentry
  have hR := (((mooreDifferentialCLM n A).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_outer v w)).const_mul t).const_add (mooreDet n A)
  change HasDerivAt (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (v + s • w)))
    (t * mooreDifferential n A (outerVariation v w)) 0 at hR
  have heq : (fun s : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w))) =
      (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (v + s • w))) := by
    funext s
    exact mooreDet_add_outer_differential A (v + s • w) t
  rw [heq] at hL
  have he := hL.unique hR
  rw [mooreDifferential_smul] at he
  exact mul_left_cancel₀ ht he

theorem realTrace_mul_vecMulVec {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) :
    realTrace (C * vecMulVec v (star w)) = (star w ⬝ᵥ C *ᵥ v).re := by
  rw [Matrix.mul_vecMulVec]
  change (∑ i, (C *ᵥ v) i * star (w i)).re = (∑ i, star (w i) * (C *ᵥ v) i).re
  simp only [quaternion_re_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ quaternion_re_mul_comm _ _)

theorem hermitian_dotProduct_real_swap {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    (star v ⬝ᵥ C *ᵥ w).re = (star w ⬝ᵥ C *ᵥ v).re := by
  have hCe : Cᴴ = C := hC
  have hs : star (star w ⬝ᵥ C *ᵥ v) = star v ⬝ᵥ C *ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_dotProduct_star, Matrix.star_vecMul,
      star_star, hCe]
  rw [← hs]
  simp

theorem realTrace_mul_outerVariation {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    realTrace (C * outerVariation v w) = 2 * (star w ⬝ᵥ C *ᵥ v).re := by
  rw [outerVariation, Matrix.mul_add, realTrace_add, realTrace_mul_vecMulVec,
    realTrace_mul_vecMulVec, hermitian_dotProduct_real_swap C hC v w]
  ring

/-- A rank-one cofactor update annihilates the updating vector exactly, before
taking any derivative. This includes singular and indefinite backgrounds. -/
theorem mooreCofactor_outer_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) *ᵥ v = mooreCofactor n A *ᵥ v := by
  let C := mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) - mooreCofactor n A
  have hC : C.IsHermitian :=
    (mooreCofactor_isHermitian n _).sub (mooreCofactor_isHermitian n _)
  have hzero (w : Fin n → Quaternion ℝ) : 2 * (star w ⬝ᵥ C *ᵥ v).re = 0 := by
    rw [← realTrace_mul_outerVariation C hC v w]
    dsimp only [C]
    rw [Matrix.sub_mul, realTrace_sub,
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreDifferential_outerVariation_update, sub_self]
  have hz : C *ᵥ v = 0 := by
    by_contra hn
    have hI : (complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))).PosDef := by
      rw [complexify_one]
      exact Matrix.PosDef.one
    have hp := (complexify_posDef_iff isHermitian_one).mp hI (C *ᵥ v) hn
    rw [quaternionForm_eq_dotProduct, Matrix.one_mulVec] at hp
    linarith [hzero (C *ᵥ v)]
  exact sub_eq_zero.mp (by simpa only [C, Matrix.sub_mulVec] using hz)

theorem mooreCofactor_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    star v ᵥ* mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = star v ᵥ* mooreCofactor n A := by
  have h := congrArg star (mooreCofactor_outer_mulVec A v t)
  have hC₀ : (mooreCofactor n A)ᴴ = mooreCofactor n A := mooreCofactor_isHermitian n A
  have hC₁ : (mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v))ᴴ = mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) :=
    mooreCofactor_isHermitian n _
  simpa only [Matrix.star_mulVec, hC₀, hC₁] using h

/-- The cofactor's actual Fréchet differential satisfies the rank-one
annihilation identity in the left orientation of quaternionic divergence. -/
theorem mooreCofactor_fderiv_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    star v ᵥ* (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v)) = 0 := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ A + s • OAI.Analysis.Calculus.Quaternion.outer v) (OAI.Analysis.Calculus.Quaternion.outer v) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (OAI.Analysis.Calculus.Quaternion.outer v)).const_add A using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hC := ((contDiff_mooreCofactor n 1).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) A
  have hC' : HasFDerivAt (mooreCofactor n) (fderiv ℝ (mooreCofactor n) A)
      (A + (0 : ℝ) • OAI.Analysis.Calculus.Quaternion.outer v) := by
    simpa only [zero_smul, add_zero] using! hC.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
      (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v)) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def] using!
      hC'.comp_hasDerivAt 0 hcurve
  have hl := (fixedVecMulCLM (star v)).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
    (star v ᵥ* (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v))) 0 at hl
  have hc : HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v)) 0 0 := by
    simpa only [mooreCofactor_outer_vecMul] using
      hasDerivAt_const (0 : ℝ) (star v ᵥ* mooreCofactor n A)
  exact hl.unique hc

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CofactorDivergence
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The unconditional divergence identity for the actual Moore cofactor of a
quaternionic Hessian. No definiteness or nonsingularity hypothesis is used. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise

theorem mooreCofactor_directionalHessian_divergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    (e : s → Q) (d : Fin n × s → E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => OAI.LinearAlgebra.Moore.mooreCofactor n (directionalHessian e d f y)) x (d p))
      b = 0 := by
  apply directionalHessian_conservation e d hf (OAI.LinearAlgebra.Moore.mooreCofactor n)
  · exact (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).differentiable (by norm_num) _
  · intro g
    exact OAI.LinearAlgebra.Moore.mooreCofactor_fderiv_outer_vecMul _ g

/-- Proposition (cofactor-divergence): the Moore cofactor of a `C³` real
function's quaternionic Hessian has zero strong quaternionic divergence.
The slots may be either the manuscript's three-slot or four-slot system. -/
theorem mooreCofactor_quaternionHessian_divergence
    {n s : ℕ} (e : Fin s → Q) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f y)) x
        (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 :=
  mooreCofactor_directionalHessian_divergence e OAI.Analysis.PDE.Dirichlet.coordinateVector hf b

end OAI.Analysis.Calculus.Quaternion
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
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

theorem fderiv_realCoefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s)
    {A : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x v =
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (fderiv ℝ A x v) p q := by
  have h := ((realCoefficientCLM e p q).hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  exact congrArg (fun L => L v) h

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
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

/-- The symmetric real coefficients have zero column divergence for every
C³ potential. This is the conservation law needed to identify the weak
variational equation with the nondivergence-form linearization. -/
theorem mooreRealMatrix_divergence {n : ℕ} {ψ : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (x : CoordinateSpace n 4) (q : Fin n × Fin 4) :
    (∑ p, fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) p q)
      x (coordinateVector p)) = 0 := by
  have hA : ContDiff ℝ 1 (fun y ↦ OAI.LinearAlgebra.Moore.mooreCofactor n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  change (∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots
    (OAI.LinearAlgebra.Moore.mooreCofactor n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) p q) x (coordinateVector p)) = 0
  simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient OAI.Analysis.Calculus.Quaternion.fourSlots _ _ (hA.differentiable one_ne_zero x)]
  exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero OAI.Analysis.Calculus.Quaternion.fourSlots _
    (fun b ↦ OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt b) q

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_Matrix
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Cofactor
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

attribute [local instance] OAI.Analysis.Calculus.Coefficients.coefficientFirstNormedGroup
attribute [local instance] OAI.Analysis.Calculus.Coefficients.coefficientFirstNormedSpace
attribute [local instance] OAI.Analysis.Calculus.Coefficients.coefficientSecondNormedGroup
attribute [local instance] OAI.Analysis.Calculus.Coefficients.coefficientSecondNormedSpace
/-- Apply a smooth finite-dimensional function to the genuine quaternionic
Hessians of a uniformly bounded family of second jets. -/
theorem quaternionHessian_composition_approximation
    (Φ : Matrix (Fin n) (Fin n) (Quaternion ℝ) → G) (hΦ : ContDiff ℝ 1 Φ)
    (u : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hf : ContDiff ℝ 2 f) {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hK : IsCompact K)
    (hc : TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j)))
      (fderiv ℝ (fderiv ℝ f)) atTop K)
    {B α : ℝ} (hB : 0 ≤ B)
    (hu : ∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ B)
    (hh : ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖fderiv ℝ (fderiv ℝ (u j)) x-fderiv ℝ (fderiv ℝ (u j)) y‖ ≤ B*dist x y^α) :
    TendstoUniformlyOn (fun j x ↦ Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ K → ‖Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, x ∈ K → ∀ y, y ∈ K →
        ‖Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖
          ≤ C*dist x y^α) := by
  let J := OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM (m := n) OAI.Analysis.Calculus.Quaternion.fourSlots
  have hfD : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).continuous_fderiv one_ne_zero
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hfD.continuousOn
  have huR j x (hx : x ∈ K) : ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ max B M :=
    (hu j x hx).trans (le_max_left _ _)
  have hfR x (hx : x ∈ K) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ max B M :=
    (hM x hx).trans (le_max_right _ _)
  exact smooth_composition_uniform_holder (Φ ∘ J) (hΦ.comp J.contDiff)
    (fun j ↦ fderiv ℝ (fderiv ℝ (u j))) (fderiv ℝ (fderiv ℝ f)) hc
    (hB.trans (le_max_left _ _)) hB huR hfR hh

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LatticeHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- Shift both points by the same lattice element before using a local
Hölder estimate. Independently reducing the two points to a cell would
not preserve their distance and would be insufficient at cell faces. -/
theorem lattice_holder_of_thickened_cell {E P V F J ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : J → E → F) (hg : ∀ p, LatticePeriodic e b (g p))
    {α C M : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hnorm : ∀ p x, r x ≤ 0 → ‖g p x‖ ≤ M)
    (hholder : ∀ p x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
      ∀ y, y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
        ‖g p x - g p y‖ ≤ C * (dist x y) ^ α) :
    ∀ p x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖g p x - g p y‖ ≤ (C + 2 * M) * (dist x y) ^ α := by
  intro p x hx y hy
  by_cases hxy : dist x y ≤ 1
  · let l : Submodule.span ℤ (Set.range b) := -ZSpan.floor b (e x).1
    let t : E := e.symm ((l : P), 0)
    have hrep : t + x = latticeRepresentative e b x := by
      change e.symm ((l : P), 0) + x = _
      rw [← lattice_translate_eq]
      simp only [l, latticeRepresentative, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    have hcell : t + x ∈ latticeSublevelCell e b K r := by
      rw [hrep]
      exact latticeRepresentative_mem_sublevelCell e b hr hbounded hx
    have hshift (z : E) : g p (t + z) = g p z := by
      simpa only [lattice_translate_eq, t] using hg p z l
    have hrshift (z : E) : r (t + z) = r z := by
      simpa only [lattice_translate_eq, t] using hr z l
    have hball : closedBall (t + x) 1 ⊆ cthickening 1 (latticeSublevelCell e b K r) :=
      (closedBall_subset_cthickening_singleton _ _).trans
        (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hcell))
    have hx' : t + x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} :=
      ⟨hball (by simp), by change r (t + x) ≤ 0; rwa [hrshift]⟩
    have hy' : t + y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} := by
      refine ⟨hball ?_, by change r (t + y) ≤ 0; rwa [hrshift]⟩
      simpa only [mem_closedBall, dist_add_left, dist_comm y x] using hxy
    have hh := hholder p (t + x) hx' (t + y) hy'
    rw [hshift, hshift, dist_add_left] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · have hdist : 1 ≤ (dist x y) ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hα
    calc
      ‖g p x - g p y‖ ≤ ‖g p x‖ + ‖g p y‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hnorm p x hx, hnorm p y hy]
      _ ≤ C + 2 * M := by linarith
      _ ≤ (C + 2 * M) * (dist x y) ^ α := le_mul_of_one_le_right (by positivity) hdist

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Elliptic
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric Module InnerProductSpace
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem elliptic_lower_bound_of_norm_sub_le
    (A B : H →L[ℝ] H) {lam ε : ℝ}
    (hA : ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A v)) (hAB : ‖A-B‖ ≤ ε) (v : H) :
    (lam-ε)*‖v‖^2 ≤ inner ℝ v (B v) := by
  have hi : inner ℝ v (A v)-inner ℝ v (B v) ≤ ε*‖v‖^2 := by
    calc
      inner ℝ v (A v)-inner ℝ v (B v) = inner ℝ v ((A-B) v) := by
        simp only [sub_apply,inner_sub_right]
      _ ≤ |inner ℝ v ((A-B) v)| := le_abs_self _
      _ ≤ ‖v‖*‖(A-B) v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖*(‖A-B‖*‖v‖) := mul_le_mul_of_nonneg_left ((A-B).le_opNorm v) (norm_nonneg _)
      _ ≤ ‖v‖*(ε*‖v‖) := by gcongr
      _ = ε*‖v‖^2 := by ring
  nlinarith [hA v]

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- Uniform convergence on compact sets retains coercivity on one fixed
open neighborhood of a compact set, for a common tail of the sequence. -/
theorem compact_elliptic_neighborhood
    (A : E → H →L[ℝ] H) (hA : Continuous A)
    (a : ℕ → E → H →L[ℝ] H) {K : Set E} (_ : IsCompact K)
    (hc : TendstoUniformlyOn a A atTop (cthickening 1 K))
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ K, ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A x v)) :
    ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ⊆ cthickening 1 K ∧
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ x ∈ O, ∀ v,
        (lam/2)*‖v‖^2 ≤ inner ℝ v (a j x v) := by
  let O : Set E := ⋃ x : K, ball (x : E) 1 ∩ A ⁻¹' ball (A x) (lam/4)
  have ho : IsOpen O := isOpen_iUnion (fun x ↦ isOpen_ball.inter (hA.isOpen_preimage _ isOpen_ball))
  have hKO : K ⊆ O := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,⟨by simp,by simpa using (by linarith : (0 : ℝ) < lam/4)⟩⟩
  have hOT : O ⊆ cthickening 1 K := by
    intro x hx
    obtain ⟨y,hy,_⟩ := mem_iUnion.mp hx
    exact ((closedBall_subset_cthickening_singleton _ _).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr y.property))) (ball_subset_closedBall hy)
  have hc' := Metric.tendstoUniformlyOn_iff.mp hc (lam/4) (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc'
  refine ⟨O,ho,hKO,hOT,N,?_⟩
  intro j hj x hx v
  obtain ⟨y,hy,hyA⟩ := mem_iUnion.mp hx
  have hxy : ‖A y-a j x‖ ≤ lam/2 := by
    have h₁ : ‖A y-A x‖ < lam/4 := by
      simpa only [mem_preimage,mem_ball,dist_eq_norm,norm_sub_rev] using hyA
    have h₂ : ‖A x-a j x‖ < lam/4 := by
      simpa only [dist_eq_norm] using hN j hj x (hOT hx)
    exact (norm_sub_le_norm_sub_add_norm_sub (A y) (A x) (a j x)).trans (by linarith)
  have h := elliptic_lower_bound_of_norm_sub_le (A y) (a j x) (hell y y.property) hxy v
  convert h using 1 <;> first | rfl | ring

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
open OAI.Analysis.PDE.Dirichlet

omit [ProperSpace E] in
/-- Saturation of the same coercive neighborhood by the given lattice.
No compactness of the full periodic domain is asserted. -/
theorem periodic_elliptic_neighborhood
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (A : E → H →L[ℝ] H) (hA : Continuous A)
    (a : ℕ → E → H →L[ℝ] H) (hap : ∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (a j))
    {K D : Set E} (hK : IsCompact K)
    (hrep : ∀ x ∈ D, OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x ∈ K)
    (hc : TendstoUniformlyOn a A atTop (cthickening 1 K))
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ K, ∀ v, lam*‖v‖^2 ≤ inner ℝ v (A x v)) :
    ∃ O : Set E, IsOpen O ∧ D ⊆ O ∧
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ x ∈ O, ∀ v,
        (lam/2)*‖v‖^2 ≤ inner ℝ v (a j x v) := by
  obtain ⟨W,hW,hKW,_,N,hN⟩ := compact_elliptic_neighborhood A hA a hK hc hlam hell
  let O : Set E := ⋃ l : Submodule.span ℤ (range b), (fun x ↦ e.symm ((l : P),0)+x) ⁻¹' W
  have ho : IsOpen O := isOpen_iUnion (fun l ↦ hW.preimage (continuous_const.add continuous_id))
  refine ⟨O,ho,?_,N,?_⟩
  · intro x hx
    let l : Submodule.span ℤ (range b) := -ZSpan.floor b (e x).1
    apply mem_iUnion.mpr
    refine ⟨l,?_⟩
    change e.symm ((l : P),0)+x ∈ W
    have heq : e.symm ((l : P),0)+x = OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x := by
      rw [← OAI.Analysis.PDE.Dirichlet.lattice_translate_eq]
      simp only [l,OAI.Analysis.PDE.Dirichlet.latticeRepresentative,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
    rw [heq]
    exact hKW (hrep x hx)
  · intro j hj x hx v
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    have h := hN j hj (e.symm ((l : P),0)+x) hl v
    have hp := hap j x l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at hp
    rwa [hp] at h

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Lattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet

variable {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]

theorem tendstoUniformlyOn_nat_add {X Y : Type*} [PseudoMetricSpace Y]
    {u : ℕ → X → Y} {f : X → Y} {S : Set X}
    (h : TendstoUniformlyOn u f atTop S) (N : ℕ) :
    TendstoUniformlyOn (fun j ↦ u (N+j)) f atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  exact eventually_atTop.2 ⟨M,fun j hj ↦ hM (N+j) (by omega)⟩

omit [ProperSpace E] in
theorem periodic_tendstoUniformlyOn_sublevel
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → E → F) (f : E → F)
    (hu : ∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hc : TendstoUniformlyOn u f atTop (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r)) :
    TendstoUniformlyOn u f atTop {x | r x ≤ 0} := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc ε hε] with j hj
  intro x hx
  have h := hj (OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x)
    (OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hr hbounded hx)
  rwa [hf.representative,(hu j).representative] at h

theorem periodic_global_bound_holder_of_compact_bounds
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → E → F) (hu : ∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j))
    {α : ℝ} (hα : 0 ≤ α)
    (hb : ∀ S : Set E, IsCompact S → ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ S → ‖u j x‖ ≤ C) ∧
      (∀ j x, x ∈ S → ∀ y, y ∈ S → ‖u j x-u j y‖ ≤ C*dist x y^α)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, r x ≤ 0 → ‖u j x‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖u j x-u j y‖ ≤ C*dist x y^α) := by
  let S := OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r
  have hS : IsCompact S := OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨C,hC,hCB,hCH⟩ := hb (cthickening 1 S) hS.cthickening
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  have hB j x (hx : r x ≤ 0) : ‖u j x‖ ≤ C := by
    rw [← (hu j).representative x]
    exact hCB j _ (hsub (OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx))
  have hH := OAI.Analysis.PDE.Dirichlet.lattice_holder_of_thickened_cell e b hrp hbounded u hu hα hC.le hC.le hB
    (fun j x hx y hy ↦ hCH j x hx.1 y hy.1)
  refine ⟨C+2*C,by positivity,?_,hH⟩
  intro j x hx
  exact (hB j x hx).trans (by linarith)

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_PositiveOpen
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

theorem isOpen_positive_compact_family {Z P : Type*} [TopologicalSpace Z]
    [TopologicalSpace P] [CompactSpace P] (q : Z → P → ℝ)
    (hq : Continuous (fun p : Z × P ↦ q p.1 p.2)) :
    IsOpen {z | ∀ p, 0 < q z p} := by
  classical
  have hc : IsClosed (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le hq continuous_const)
  have he : {z | ∀ p, 0 < q z p} =
      (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0})ᶜ := by
    ext z
    change (∀ p, 0 < q z p) ↔ ¬ z ∈ Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}
    constructor
    · intro hz ⟨⟨z', p⟩, hp, heq⟩
      change z' = z at heq
      subst z'
      exact (not_le_of_gt (hz p)) hp
    · intro hz p
      apply lt_of_not_ge
      intro hp
      exact hz ⟨(z, p), hp, rfl⟩
  rw [he]
  exact hc.isOpen_compl

theorem complexify_posDef_iff_unit_sphere {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : A.IsHermitian) :
    (OAI.LinearAlgebra.Moore.complexify A).PosDef ↔
      ∀ z ∈ sphere (0 : Fin n → Q) 1, 0 < (quaternionForm A z).re := by
  rw [OAI.LinearAlgebra.Moore.complexify_posDef_iff hA]
  constructor
  · intro h z hz
    apply h z
    intro hzero
    simp [hzero] at hz
  · intro h z hz
    let u : Fin n → Q := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hz]
    have hzu : ‖z‖ • u = z := by simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
    have hpos : 0 < (quaternionForm A u).re := h u (by simpa [mem_sphere, dist_zero_right] using hu)
    have hs := congrArg (fun q : Q ↦ q.re) (quaternionForm_smul_vector A ‖z‖ u)
    rw [hzu] at hs
    change (quaternionForm A z).re = ‖z‖ ^ 2 * (quaternionForm A u).re at hs
    rw [hs]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hz) 2) hpos

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_PeriodicMooreBarrierPositive
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- Uniform convergence of Hermitian matrix fields on a compact set
preserves strict positivity after finitely many terms. -/
theorem eventually_positive_of_compact_uniform_limit
    {X : Type*} [TopologicalSpace X] {n : ℕ} {K : Set X} (hK : IsCompact K)
    (A : ℕ → X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (B : X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : ∀ j, ContinuousOn (A j) K) (hB : ContinuousOn B K)
    (hHerm : ∀ j x, x ∈ K → (A j x).IsHermitian)
    (hpos : ∀ x, x ∈ K → (OAI.LinearAlgebra.Moore.complexify (B x)).PosDef)
    (hc : TendstoUniformlyOn A B atTop K) :
    ∀ᶠ j in atTop, ∀ x, x ∈ K → (OAI.LinearAlgebra.Moore.complexify (A j x)).PosDef := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace (sphere (0 : Fin n → Quaternion ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let a : ℕ → K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    fun j ↦ BoundedContinuousFunction.mkOfCompact ⟨_, (hA j).domRestrict⟩
  let b : K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    BoundedContinuousFunction.mkOfCompact ⟨_, hB.domRestrict⟩
  have hab : Tendsto a atTop (𝓝 b) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc ε hε] with j hj
    intro x
    exact hj x x.property
  let q : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) →
      (K × sphere (0 : Fin n → Quaternion ℝ) 1) → ℝ :=
    fun f p ↦ (OAI.Analysis.PDE.Dirichlet.quaternionForm (f p.1) p.2).re
  have hq : Continuous (fun p : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) ×
      (K × sphere (0 : Fin n → Quaternion ℝ) 1) ↦ q p.1 p.2) := by
    have heval : Continuous (fun p : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) ×
        (K × sphere (0 : Fin n → Quaternion ℝ) 1) ↦ p.1 p.2.1) :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact OAI.Analysis.PDE.Dirichlet.continuous_quaternionForm_re heval (by fun_prop)
  have hopen := OAI.Analysis.PDE.Dirichlet.isOpen_positive_compact_family q hq
  have hb : b ∈ {z | ∀ p, 0 < q z p} := by
    intro p
    exact (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _
      (OAI.LinearAlgebra.Moore.isHermitian_of_complexify (hpos p.1 p.1.property).isHermitian)).mp
        (hpos p.1 p.1.property) p.2 p.2.property
  filter_upwards [hab (hopen.mem_nhds hb)] with j hj
  intro x hx
  apply (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _ (hHerm j x hx)).mpr
  intro z hz
  exact hj (⟨x, hx⟩, ⟨z, hz⟩)

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Positive
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

theorem compact_positive_cofactor_lower {n : ℕ} (hn : 1 ≤ n)
    {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hK : IsCompact K)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f)
    (hpos : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ K, ∀ v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4,
      lam*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v) := by
  by_cases hne : K.Nonempty
  · have hA : Continuous (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) :=
      (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).continuous.comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hf).continuous
    apply OAI.Analysis.PDE.Dirichlet.uniform_positive_quadratic_lower hK hne (OAI.Analysis.PDE.Dirichlet.fourSlot_unitSphere_nonempty hn)
      (fun x v ↦ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v))
    · exact (continuous_snd.inner ((hA.comp continuous_fst).clm_apply continuous_snd)).continuousOn
    · intro x hx v hv
      rw [OAI.Analysis.PDE.Dirichlet.detRealOperator_symbol_eq_log _ (hpos x hx)]
      exact mul_pos (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef _ (hpos x hx))
        (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol_pos _ (hpos x hx) v hv)
    · intro x hx t v
      simp only [map_smul,inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial]
      ring
  · exact ⟨1,zero_lt_one,fun x hx ↦ (hne ⟨x,hx⟩).elim⟩

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_PeriodicMooreBarrierApproximation
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Retain convergence of the actual quaternionic Hessian, together with
the cofactor estimates obtained from the same smoothed potential. -/
theorem exists_periodic_smooth_hessian_cofactor_approximation
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) ∧
      ∀ K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), IsCompact K →
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
          (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) atTop K ∧
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
          (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
          (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
        ∃ C : ℝ, 0 < C ∧
          (∀ j x, x ∈ K → ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
              OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
              OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) := by
  obtain ⟨u,hu,hup,hdata⟩ := exists_fourSlot_periodic_smooth_potential_approximation
    e b f hf hfp hα hα1
  refine ⟨u,hu,hup,?_⟩
  intro K hK
  obtain ⟨_,_,hc,B,hB,_,_,hBD,hBH⟩ := hdata K hK
  have hH := (quaternionHessian_composition_approximation
    (fun H : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ H) contDiff_id u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH).1
  obtain ⟨hcM,M,hM,hMB,hMH⟩ := quaternionHessian_composition_approximation
    OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.contDiff_mooreRealMatrix n 1) u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
  obtain ⟨hcA,A,hA,hAB,hAH⟩ := quaternionHessian_composition_approximation
    OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1) u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
  refine ⟨hH,hcM,hcA,M+A,by positivity,?_,?_,?_,?_⟩
  · exact fun j x hx ↦ (hMB j x hx).trans (by linarith)
  · exact fun j x hx ↦ (hAB j x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hMH j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · intro j x hx y hy
    exact (hAH j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_PeriodicMooreBarrierAdmissible
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- The smoothed potentials are themselves admissible, and retain one
ellipticity neighborhood, uniform Hölder coefficient bounds, and convergence
of the Hessians and of both forms of the actual Moore coefficients. -/
theorem exists_periodic_admissible_cofactor_approximation
    (hn : 1 ≤ n) (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ, ∃ O : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ∃ lam C : ℝ,
      IsOpen O ∧ {x | r x ≤ 0} ⊆ O ∧ 0 < lam ∧ 0 < C ∧
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) ∧
      (∀ j x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef) ∧
      (∀ j x q, (∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0) ∧
      (∀ j x, x ∈ O → ∀ v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4,
        lam*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) v)) ∧
      (∀ j x, r x ≤ 0 → ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
          OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
      (∀ j x, r x ≤ 0 → ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
          OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
      TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
        (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
        (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop {x | r x ≤ 0} := by
  obtain ⟨u,hu,hup,hdata⟩ := exists_periodic_smooth_hessian_cofactor_approximation
    e b f hf hfp hα hα1
  let a := fun j x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
  let A := fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)
  have hap j : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (a j) := ((hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.detRealOperator
  have hAp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b A := (hfp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.detRealOperator
  have hAc : Continuous A :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).continuous.comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hf).continuous
  let S := OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r
  have hS : IsCompact S := OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨Npos,hNpos⟩ := eventually_atTop.1
    (eventually_positive_of_compact_uniform_limit hS
      (fun j ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f)
      (fun j ↦ (OAI.Analysis.PDE.Dirichlet.continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((hu j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).continuousOn)
      (OAI.Analysis.PDE.Dirichlet.continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (hf.of_le (by norm_num))).continuousOn
      (fun j x _ ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots ((hu j).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffAt)
      (fun x hx ↦ hpos x hx.2) (hdata S hS).1)
  have hpositive j (hj : Npos ≤ j) x (hx : r x ≤ 0) :
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef := by
    have h := hNpos j hj (OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x)
      (OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)
    rwa [((hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative] at h
  obtain ⟨lam,hlam,hell⟩ := compact_positive_cofactor_lower hn hS f hf
    (fun x hx ↦ hpos x hx.2)
  obtain ⟨O,hO,hDO,Nell,hNell⟩ := periodic_elliptic_neighborhood e b A hAc a hap hS
    (fun x hx ↦ OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)
    (hdata (cthickening 1 S) hS.cthickening).2.2.1 hlam hell
  obtain ⟨C,hC,hCB,hCH⟩ := periodic_global_bound_holder_of_compact_bounds e b hK hr hrp hbounded a hap hα (by
    intro T hT
    obtain ⟨_,_,_,B,hB,_,hB₀,_,hBH⟩ := hdata T hT
    exact ⟨B,hB,hB₀,hBH⟩)
  have hmp j : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)) :=
    ((hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.mooreRealMatrix
  obtain ⟨M,hM,hMB,hMH⟩ := periodic_global_bound_holder_of_compact_bounds e b hK hr hrp hbounded
    (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)) hmp hα (by
      intro T hT
      obtain ⟨_,_,_,B,hB,hB₀,_,hBH,_⟩ := hdata T hT
      exact ⟨B,hB,hB₀,hBH⟩)
  have hcH := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded
    (fun j ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f)
    (fun j ↦ (hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) (hfp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) (hdata S hS).1
  have hcA := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded a A hap hAp (hdata S hS).2.2.1
  have hcM := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded
    (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
    (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) hmp
    ((hfp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.mooreRealMatrix) (hdata S hS).2.1
  let N := max Npos Nell
  refine ⟨fun j ↦ u (N+j),O,lam/2,C+M,hO,hDO,by positivity,by positivity,
    fun j ↦ hu (N+j),fun j ↦ hup (N+j),?_,?_,?_,?_,?_,?_,?_,
    tendstoUniformlyOn_nat_add hcH N,tendstoUniformlyOn_nat_add hcA N,
    tendstoUniformlyOn_nat_add hcM N⟩
  · intro j x hx
    exact hpositive (N+j) (by dsimp [N]; omega) x hx
  · intro j x q
    exact OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_divergence ((hu (N+j)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) x q
  · intro j x hx v
    exact hNell (N+j) (by dsimp [N]; omega) x hx v
  · intro j x hx
    exact (hCB (N+j) x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hCH (N+j) x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · intro j x hx
    exact (hMB (N+j) x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hMH (N+j) x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Cauchy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}

/-- Uniformly bounded Hölder functions which are Cauchy in the supremum
norm are Cauchy in the lower Hölder norm. -/
theorem cauchySeq_lowerHalf (hα : 0 ≤ α) (f : ℕ → HolderMap X F α)
    {M : ℝ} (_ : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M)
    (hv : CauchySeq (fun n ↦ HolderMap.value (f n))) :
    CauchySeq (fun n ↦ HolderMap.lowerHalf hα (f n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hc : Continuous (fun t : ℝ ↦ max t (Real.sqrt (2 * t * (2 * M)))) := by fun_prop
  have ht : Tendsto (fun t : ℝ ↦ max t (Real.sqrt (2 * t * (2 * M)))) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  have hs : ∀ᶠ t : ℝ in 𝓝 0, max t (Real.sqrt (2 * t * (2 * M))) < ε := by
    exact ht.eventually (Iio_mem_nhds hε)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv δ hδ
  refine ⟨N, ?_⟩
  intro m hm n hn
  let g := f m - f n
  have hg : ‖g‖ ≤ 2 * M := (_root_.norm_sub_le _ _).trans (by linarith [hf m, hf n])
  have hvg : ‖HolderMap.value g‖ < δ := by
    change ‖HolderMap.value (f m) - HolderMap.value (f n)‖ < δ
    simpa only [dist_eq_norm] using hN m hm n hn
  have hnear : ‖HolderMap.value g‖ ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_norm] using hvg
  have hbound : ‖HolderMap.lowerHalf hα g‖ ≤ max ‖HolderMap.value g‖ (Real.sqrt (2 * ‖HolderMap.value g‖ * (2 * M))) := by
    apply (HolderMap.norm_lowerHalf_le hα g).trans
    apply max_le_max le_rfl
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg (by positivity))
  have heq : HolderMap.lowerHalf hα g = HolderMap.lowerHalf hα (f m) - HolderMap.lowerHalf hα (f n) :=
    (HolderMap.lowerHalfCLM hα).map_sub (f m) (f n)
  rw [dist_eq_norm, ← heq]
  exact hbound.trans_lt (hsmall hnear)

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderCompactLimit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

/-- A uniformly bounded C²,α sequence whose three jets are uniformly
Cauchy converges in C²,α/2. Closedness of the derivative graph ensures
that the limiting fields really are derivatives of the limiting value. -/
theorem exists_lowerHalf_limit [CompleteSpace F]
    (hΩ : IsOpen Ω) (hα : 0 ≤ α) (f : ℕ → C2Holder (F := F) hΩK α)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M)
    (hv : CauchySeq (fun n ↦ C2Holder.value (f n)))
    (hG : CauchySeq (fun n ↦ C2Holder.firstDerivative (f n)))
    (hH : CauchySeq (fun n ↦ C2Holder.secondDerivative (f n))) :
    ∃ g : C2Holder (F := F) hΩK (α / 2),
      Tendsto (fun n ↦ C2Holder.lowerHalf hα (f n)) atTop (𝓝 g) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hv
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hG
  have hH' : CauchySeq (fun n ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα (f n).val.2.2) :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.cauchySeq_lowerHalf hα (fun n ↦ (f n).val.2.2) hM
      (fun n ↦ (C2Holder.norm_hessianCLM_apply_le (f n)).trans (hf n)) hH
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hH'
  have ht : Tendsto (fun n ↦ (C2Holder.lowerHalf hα (f n)).val) atTop
      (𝓝 (v, G, H)) := hv.prodMk_nhds (hG.prodMk_nhds hH)
  have hg : (v, G, H) ∈ secondJetGraph (F := F) hΩK (α / 2) :=
    (isClosed_secondJetGraph hΩ hΩK (α / 2)).mem_of_tendsto ht
      (Eventually.of_forall (fun n ↦ (C2Holder.lowerHalf hα (f n)).property))
  refine ⟨⟨(v, G, H), hg⟩, ?_⟩
  exact tendsto_subtype_rng.mpr ht

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderEquationLimit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

theorem quaternionHessianField_tendsto {n s : ℕ} {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q)
    {f : ℕ → C2Holder (F := ℝ) hΩK α} {g : C2Holder (F := ℝ) hΩK α}
    (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots (f k)) x)
      atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots g) x)) := by
  have hc : Continuous (fun u : C2Holder (F := ℝ) hΩK α ↦
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots u) x) :=
    (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      (OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous.comp (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots).continuous)
  exact (hc.tendsto g).comp h

theorem quaternionHessianField_eq_of_secondDerivative_eq {n s : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q)
    (g : C2Holder (F := ℝ) hΩK α) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : K)
    (h : OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x = fderiv ℝ (fderiv ℝ f) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots g) x = OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x := by
  change OAI.Analysis.Calculus.Quaternion.hessianMap slots (fun i j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x
    (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
  rw [h]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderStrongLimit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α β M : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.strongFirstNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.strongFirstNormedSpace
local instance strongSecondNormedGroup_rc099d9_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.strongSecondNormedSpace
/-- Pointwise convergence of all three jets retains the original Hölder
exponent and bound. Convergence in that stronger norm is not asserted. -/
theorem exists_original_exponent_of_jet_limit (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : ℕ → C2Holder (F := F) hΩK α) (g : C2Holder (F := F) hΩK β)
    (hf : ∀ k, ‖f k‖ ≤ M)
    (hv : ∀ x : K, Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)))
    (hG : ∀ x : K, Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop
      (𝓝 (C2Holder.firstDerivative g x)))
    (hH : ∀ x : K, Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop
      (𝓝 (C2Holder.secondDerivative g x))) :
    ∃ u : C2Holder (F := F) hΩK α, ‖u‖ ≤ M ∧
      C2Holder.value u = C2Holder.value g ∧ C2Holder.firstDerivative u = C2Holder.firstDerivative g ∧
      C2Holder.secondDerivative u = C2Holder.secondDerivative g := by
  have hb₀ (x : K) : ‖C2Holder.value g x‖ ≤ M := by
    apply le_of_tendsto (hv x).norm
    exact Eventually.of_forall fun k ↦ ((C2Holder.value (f k)).norm_coe_le_norm x).trans
      ((C2Holder.norm_value_le (f k)).trans (hf k))
  have hb₁ (x : K) : ‖C2Holder.firstDerivative g x‖ ≤ M := by
    apply le_of_tendsto (hG x).norm
    exact Eventually.of_forall fun k ↦ ((C2Holder.firstDerivative (f k)).norm_coe_le_norm x).trans
      ((C2Holder.norm_firstDerivative_le (f k)).trans (hf k))
  have hb₂ (x : K) : ‖C2Holder.secondDerivative g x‖ ≤ M := by
    apply le_of_tendsto (hH x).norm
    exact Eventually.of_forall fun k ↦ (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (C2Holder.hessianCLM (f k)) x).trans
      ((C2Holder.norm_hessianCLM_apply_le (f k)).trans (hf k))
  have hh (x y : K) : ‖C2Holder.secondDerivative g x - C2Holder.secondDerivative g y‖ ≤
      M * dist x y ^ α := by
    apply le_of_tendsto ((hH x).sub (hH y)).norm
    exact Eventually.of_forall fun k ↦ (C2Holder.secondDerivative_holder (f k) x y).trans
      (mul_le_mul_of_nonneg_right (hf k) (Real.rpow_nonneg dist_nonneg _))
  let u : C2Holder (F := F) hΩK α :=
    ⟨(C2Holder.value g, C2Holder.firstDerivative g, OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα (C2Holder.secondDerivative g) hh), g.property⟩
  refine ⟨u, ?_, rfl, rfl, rfl⟩
  exact C2Holder.norm_le_of_bounds hα hM u hb₀ hb₁ hb₂ hh

theorem jet_value_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)) := by
  have ht := ((C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x : (K →ᵇ F) →L[ℝ] F).continuous.tendsto
    (C2Holder.value g)).comp ht

theorem jet_first_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop (𝓝 (C2Holder.firstDerivative g x)) := by
  have ht := ((C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x :
    (K →ᵇ (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] F)).continuous.tendsto
    (C2Holder.firstDerivative g)).comp ht

theorem jet_second_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop (𝓝 (C2Holder.secondDerivative g x)) := by
  have ht := ((C2Holder.secondDerivativeCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x :
    (K →ᵇ (E →L[ℝ] E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] E →L[ℝ] F)).continuous.tendsto
    (C2Holder.secondDerivative g)).comp ht

/-- A lower-Hölder compactness limit retains the uniform original Schauder
bound. This is the strong-space membership needed for approximating data. -/
theorem exists_original_exponent_of_lowerHalf_limit (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : ℕ → C2Holder (F := F) hΩK α) (g : C2Holder (F := F) hΩK (α / 2))
    (hf : ∀ k, ‖f k‖ ≤ M)
    (hlim : Tendsto (fun k ↦ C2Holder.lowerHalf hα (f k)) atTop (𝓝 g)) :
    ∃ u : C2Holder (F := F) hΩK α, ‖u‖ ≤ M ∧ C2Holder.lowerHalf hα u = g := by
  have hv (x : K) : Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)) := by
    simpa only [C2Holder.value_lowerHalf] using C2Holder.jet_value_tendsto hlim x
  have hG (x : K) : Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop
      (𝓝 (C2Holder.firstDerivative g x)) := by
    simpa only [C2Holder.firstDerivative_lowerHalf] using C2Holder.jet_first_tendsto hlim x
  have hH (x : K) : Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop
      (𝓝 (C2Holder.secondDerivative g x)) := by
    simpa only [C2Holder.secondDerivative_lowerHalf] using C2Holder.jet_second_tendsto hlim x
  obtain ⟨u, hu, huv, huG, huH⟩ :=
    C2Holder.exists_original_exponent_of_jet_limit hα hM f g hf hv hG hH
  refine ⟨u, hu, ?_⟩
  apply Subtype.ext
  exact Prod.ext huv (Prod.ext huG (OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective huH))

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderUniformConstruct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

theorem latticePeriodic_of_value_eq {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (hK : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    (u : C2Holder (F := F) hΩK α) (f : E → F)
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (hu : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value u x = f x) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u)) := by
  intro x l
  let y := e.symm ((e x).1 + (l : P), (e x).2)
  have hy : y ∈ K ↔ x ∈ K := Iff.of_eq (hK x l)
  by_cases hx : x ∈ K
  · change boundedZeroExtension _ y = boundedZeroExtension _ x
    rw [boundedZeroExtension_apply _ (hy.mpr hx), boundedZeroExtension_apply _ hx, hu, hu]
    exact hf x l
  · have hy' : y ∉ K := fun h ↦ hx (hy.mp h)
    change boundedZeroExtension _ y = boundedZeroExtension _ x
    simp only [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, dite_eq_right hx, dite_eq_right hy']

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LevelSet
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

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Flattening
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine boundary-flattening chart obtained from the inverse function
theorem.  Its differential at the base point is the identity. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flatteningMap_base (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    flatteningMap r x g w x = 0 := by simp [flatteningMap]

theorem flatteningMap_level (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E)
    (hw : g w = 1) (y : E) : g (flatteningMap r x g w y) = r y - r x := by
  simp only [flatteningMap, map_add, map_smul, hw, smul_eq_mul, mul_one]
  ring

theorem contDiff_flatteningMap {r : E → ℝ} {n : WithTop ℕ∞}
    (hr : ContDiff ℝ n r) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    ContDiff ℝ n (flatteningMap r x g w) := by
  exact (contDiff_id.sub contDiff_const).add
    (((hr.sub contDiff_const).sub (g.contDiff.comp (contDiff_id.sub contDiff_const))).smul contDiff_const)

theorem hasFDerivAt_flatteningMap {r : E → ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r g x) (w : E) :
    HasFDerivAt (flatteningMap r x g w) (ContinuousLinearMap.id ℝ E) x := by
  have hid : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x
  have hg : HasFDerivAt (fun y : E => g (y - x)) g x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using g.hasFDerivAt.comp x hid
  have hz : HasFDerivAt (fun y => r y - r x - g (y - x)) (0 : E →L[ℝ] ℝ) x := by
    simpa using! (hr.sub_const (r x)).sub hg
  have h := hid.add (hz.smul_const w)
  change HasFDerivAt (flatteningMap r x g w)
    (ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] ℝ).smulRight w) x at h
  simpa using h

/-- Near every regular level point there is a C³ inverse chart taking the
linear half-space exactly to the original sublevel domain. -/
theorem exists_boundary_flattening [CompleteSpace E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E) (hg : fderiv ℝ r x ≠ 0) :
    ∃ (w : E) (F : E → E) (R : ℝ), 0 < R ∧ fderiv ℝ r x w = 1 ∧ F 0 = x ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ y ∈ Metric.closedBall 0 R, ContDiffAt ℝ 3 F y) ∧
      (∀ y ∈ Metric.closedBall 0 R, flatteningMap r x (fderiv ℝ r x) w (F y) = y) ∧
      (∀ y ∈ Metric.closedBall 0 R, r (F y) - r x = fderiv ℝ r x y) := by
  have hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top (fderiv ℝ r x) hg
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hsurj 1
  let P := flatteningMap r x (fderiv ℝ r x) w
  have hP : ContDiffAt ℝ 3 P x := (contDiff_flatteningMap hr x _ w).contDiffAt
  have hd : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x :=
    hasFDerivAt_flatteningMap (hr.differentiable (by norm_num) x).hasFDerivAt w
  let F := hP.localInverse hd (by norm_num)
  have hPx : P x = 0 := flatteningMap_base r x _ w
  have hF0 : F 0 = x := by rw [← hPx]; exact hP.localInverse_apply_image hd (by norm_num)
  have hF : ContDiffAt ℝ 3 F 0 := by
    rw [← hPx]; exact hP.to_localInverse hd (by norm_num)
  have hstrict := hP.hasStrictFDerivAt' hd (by norm_num)
  have hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.to_localInverse.hasFDerivAt
  have hinv : ∀ᶠ y in 𝓝 (0 : E), P (F y) = y := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.eventually_right_inverse
  have hgood : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 3 F y ∧ P (F y) = y :=
    (hF.eventually (by norm_num)).and hinv
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hsmall : Metric.closedBall (0 : E) (ε / 2) ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨w, F, ε / 2, by positivity, hw, hF0, hDF,
    (fun y hy => (heps (hsmall hy)).1), (fun y hy => (heps (hsmall hy)).2), ?_⟩
  intro y hy
  have he := congrArg (fderiv ℝ r x) (heps (hsmall hy)).2
  rwa [flatteningMap_level r x _ w hw] at he

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Bounds
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eventually_C3_derivative_bounds {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 3 f y ∧ ‖fderiv ℝ f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f y‖ ≤ C := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContinuousAt (iteratedFDeriv ℝ 2 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  have h3 : ContinuousAt (iteratedFDeriv ℝ 3 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  let C := ‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖ + ‖iteratedFDeriv ℝ 3 f x‖ + 1
  have hC : 0 < C := by dsimp [C] <;> positivity
  have h1C : ‖fderiv ℝ f x‖ < C := by
    dsimp [C] <;> linarith [norm_nonneg (iteratedFDeriv ℝ 2 f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h2C : ‖iteratedFDeriv ℝ 2 f x‖ < C := by
    dsimp [C] <;> linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h3C : ‖iteratedFDeriv ℝ 3 f x‖ < C := by
    dsimp [C] <;> linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 2 f x)]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf.eventually (by norm_num),
    h1.continuousAt.norm.tendsto.eventually (eventually_lt_nhds h1C),
    h2.norm.tendsto.eventually (eventually_lt_nhds h2C),
    h3.norm.tendsto.eventually (eventually_lt_nhds h3C)] with y hy h1y h2y h3y
  exact ⟨hy, h1y.le, h2y.le, h3y.le⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InversePullback
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem clm_left_inverse_comm (D J : E →L[ℝ] E)
    (hJD : J.comp D = ContinuousLinearMap.id ℝ E) : D.comp J = ContinuousLinearMap.id ℝ E := by
  have hleft : Function.LeftInverse J D := fun v => congrArg (fun T : E →L[ℝ] E => T v) hJD
  have hsurj : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hleft.injective
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  change D (J (D w)) = D w
  rw [hleft w]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Normal
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_inward_unit_normal (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (v : E) (c : ℝ), ‖v‖ = 1 ∧ 0 < c ∧ ∀ y, g y = -c * inner ℝ v y := by
  let ξ := (toDual ℝ E).symm g
  have hξ : ξ ≠ 0 := by
    intro hz
    have h := congrArg (toDual ℝ E) hz
    apply hg
    simpa [ξ] using h
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let v := -(‖ξ‖⁻¹ : ℝ) • ξ
  refine ⟨v, ‖ξ‖, ?_, hp, ?_⟩
  · simp [v, norm_smul, hp.ne']
  · intro y
    have he : inner ℝ ξ y = g y := by
      change ((toDual ℝ E) ((toDual ℝ E).symm g)) y = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [v, real_inner_smul_left, he]
    field_simp

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_NormalizedChart
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normalized globally smooth charts agreeing with the actual local IFT
chart near the closed unit ball, with image in any prescribed neighborhood. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_doubled_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z := by
  obtain ⟨v, c0, hv, hc0, hnormal⟩ := exists_inward_unit_normal (fderiv ℝ r x) hg
  obtain ⟨w, F, R, hR, hw, hF0, hDF, hF, hright, hlevel⟩ := exists_boundary_flattening hr x hg
  have hFU : ∀ᶠ y in 𝓝 (0 : E), F y ∈ U := by
    have hh := hDF.continuousAt.tendsto.eventually (hU.mem_nhds (show F 0 ∈ U by simpa [hF0]))
    exact hh
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ Metric.ball 0 R ∧ F y ∈ U :=
    Filter.Eventually.and (Metric.ball_mem_nhds (0 : E) hR) hFU
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε / 8
  have hρ : 0 < ρ := by dsimp [ρ] <;> positivity
  let S : E → E := fun z => F (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w y
  have hscaled (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.ball (0 : E) ε := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    dsimp [ρ]
    nlinarith
  have hinR (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.closedBall (0 : E) R :=
    Metric.ball_subset_closedBall (heps (hscaled z hz)).1
  have hS (z : E) (hz : z ∈ Metric.closedBall (0 : E) 2) : ContDiffAt ℝ 3 S z := by
    have hz' : ‖z‖ ≤ 4 := by have := Metric.mem_closedBall.mp hz; simp only [dist_zero_right] at this <;> linarith
    exact (hF _ (hinR z hz')).comp z (contDiffAt_const.smul contDiffAt_id)
  obtain ⟨G, hG, hGS⟩ := exists_contDiff_extension_near_compact (k := 3) (isCompact_closedBall (0 : E) 2)
    (fun z hz => by simpa using hS z hz)
  have hG0 : G 0 = x := by
    rw [(hGS 0 (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).eq_of_nhds]
    simpa [S] using hF0
  have hP : ContDiff ℝ 3 P := contDiff_const.smul (contDiff_flatteningMap hr x _ w)
  refine ⟨v, ρ * c0, G, P, hv, mul_pos hρ hc0, by simpa using hG, hP, hG0, ?_⟩
  intro z hz
  have hz1 : ‖z‖ ≤ 2 := by simpa using hz
  have hGSz := (hGS z hz).eq_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [hGSz]
    exact (heps (hscaled z (by linarith))).2
  · have hznear : z ∈ Metric.ball (0 : E) 4 := by simpa using (show ‖z‖ < 4 by linarith)
    filter_upwards [hGS z hz, Metric.isOpen_ball.mem_nhds hznear] with y hy hyball
    rw [hy]
    have hnorm : ‖y‖ ≤ 4 := by have := Metric.mem_ball.mp hyball; simp only [dist_zero_right] at this; exact this.le
    change ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w (F (ρ • y)) = y
    rw [hright _ (hinR y hnorm), smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  · rw [hGSz]
    change r (F (ρ • z)) - r x = _
    rw [hlevel _ (hinR z (by linarith)), hnormal]
    simp only [real_inner_smul_right]
    ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Constants
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_C3_derivative_bounds {f : E → F} (hf : ContDiff ℝ 3 f)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 3 f x‖ ≤ C := by
  have hc (j : ℕ) (hj : j ≤ 3) : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf.contDiffAt.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hc 1 (by norm_num)).continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hc 2 (by norm_num)).continuousOn
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (hc 3 (by norm_num)).continuousOn
  let C := max 1 (max C1 (max C2 C3))
  have h1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : C3 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ f x‖ ≤ C1).trans h1
  · exact (by simpa using hC2 x hx : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2).trans h2
  · exact (by simpa using hC3 x hx : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3).trans h3

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_jacobians_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : DifferentiableAt ℝ G z)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ G z).comp (fderiv ℝ P (G z)) = ContinuousLinearMap.id ℝ E := by
  have hd := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ G) z = fderiv ℝ id z at hd
  rw [(hP.hasFDerivAt.comp z hG.hasFDerivAt).fderiv] at hd
  have hleft : (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E := by
    simpa using hd
  exact ⟨hleft, clm_left_inverse_comm (fderiv ℝ G z) (fderiv ℝ P (G z)) hleft⟩

theorem exists_bounded_normalized_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c C : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧ 1 ≤ C ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C := by
  obtain ⟨v, c, G, P, hv, hc, hG, hP, hG0, hchart⟩ := exists_doubled_boundary_chart hr x hg hU hxU
  obtain ⟨C1, hC1, hB1⟩ := compact_C3_derivative_bounds hG (isCompact_closedBall (0 : E) 2)
  obtain ⟨C2, hC2, hB2⟩ := compact_C3_derivative_bounds hP
    ((isCompact_closedBall (0 : E) 2).image hG.continuous)
  refine ⟨v, c, max C1 C2, G, P, hv, hc, hC1.trans (le_max_left _ _), hG, hP, hG0, ?_⟩
  intro z hz
  have h1 := hB1 z hz
  have h2 := hB2 (G z) ⟨z, hz, rfl⟩
  exact ⟨(hchart z hz).1, (hchart z hz).2.1, (hchart z hz).2.2,
    h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.1.trans (le_max_right _ _)⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Coverage
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normalized IFT charts cover genuine physical neighborhoods, and
their inverse coordinates are Lipschitz there. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_local_left_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : ContDiff ℝ 3 G)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fun y => G (P y)) =ᶠ[𝓝 (G z)] id := by
  have hJ := chart_jacobians_inverse hP (hG.differentiable (by norm_num) z) hinv
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G z) (fderiv ℝ P (G z))
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.1)
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.2)
  have ha : HasStrictFDerivAt G (A : E →L[ℝ] E) z :=
    hG.hasStrictFDerivAt (by norm_num)
  have heq := ha.localInverse_unique hinv
  filter_upwards [heq, ha.eventually_right_inverse] with y hy hy'
  rw [hy]
  exact hy'

theorem exists_chart_coverage {P G : E → E} {x : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = x)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 (0 : E)] id) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      (∀ y ∈ Metric.closedBall x ρ, G (P y) = y ∧ ‖P y‖ ≤ 1 / 8) ∧
      (∀ y ∈ Metric.closedBall x ρ, ∀ y' ∈ Metric.closedBall x ρ,
        ‖P y - P y'‖ ≤ C * ‖y - y'‖) := by
  have hPx : P x = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun y => G (P y)) =ᶠ[𝓝 x] id := by
    simpa only [hG0] using chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ y in 𝓝 x, ‖P y‖ < 1 / 8 := by
    have hc : ContinuousAt (fun y => ‖P y‖) x := (hP.contDiffAt (x := x)).continuousAt.norm
    exact hc.tendsto.eventually (eventually_lt_nhds (by rw [hPx, norm_zero]; norm_num))
  obtain ⟨C, hC, hbound⟩ := eventually_C3_derivative_bounds (hP.contDiffAt (x := x))
  have hgood : ∀ᶠ y in 𝓝 x, G (P y) = y ∧ ‖P y‖ < 1 / 8 ∧ ‖fderiv ℝ P y‖ ≤ C := by
    filter_upwards [hleft, hsmall, hbound] with y hy hs hb
    exact ⟨hy, hs, hb.2.1⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨ε / 2, C, by positivity, hC, ?_, ?_⟩
  · intro y hy
    have hh := heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hy)
    exact ⟨hh.1, hh.2.1.le⟩
  · intro y hy y' hy'
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ Metric.closedBall x (ε / 2)) => hP.differentiable (by norm_num) z)
      _ (convex_closedBall _ _) hy' hy
    intro z hz
    exact (heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hz)).2.2

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_SlopeFromGradient
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem convex_closedHalfBall (v : E) : Convex ℝ (closedHalfBall v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hx' : x ∈ Metric.closedBall (0 : E) 1 := by simpa using hx.1
    have hy' : y ∈ Metric.closedBall (0 : E) 1 := by simpa using hy.1
    simpa using (convex_closedBall (0 : E) 1) hx' hy' ha hb hab
  · simpa [inner_add_right, real_inner_smul_right] using
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Lipschitz
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

/-- A uniform derivative bound on a regular closed sublevel gives a local
Lipschitz bound there. This uses the convex flattened half-ball and never
assumes that the physical sublevel is convex. -/
theorem lipschitz_near_regular_sublevel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E)
    (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ f : E → F, ContDiff ℝ 1 f →
      (∀ z, r z ≤ 0 → ‖fderiv ℝ f z‖ ≤ M) →
      ∀ y ∈ closedBall x ρ, r y ≤ 0 → ∀ z ∈ closedBall x ρ, r z ≤ 0 →
        ‖f y - f z‖ ≤ L * ‖y - z‖ := by
  obtain ⟨v, c, C, G, P, hv, hc, hC, hG, hP, hG0, hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_bounded_normalized_chart hr x hreg isOpen_univ (mem_univ x)
  obtain ⟨ρ, Cp, hρ, hCp, hcover, hLip⟩ := OAI.Analysis.PDE.Elliptic.exists_chart_coverage hP hG hG0
    (hchart 0 (by simp)).2.1
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hlarge (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : q ∈ closedBall (0 : E) 2 := by
    simp only [mem_closedBall, dist_zero_right]
    linarith [hq.1]
  have hlevel (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : r (G q) ≤ 0 := by
    have hh := (hchart q (hlarge q hq)).2.2.1
    rw [hrx, sub_zero] at hh
    rw [hh]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hq.2
  have hcoord (y : E) (hy : y ∈ closedBall x ρ) (hry : r y ≤ 0) : P y ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v := by
    have hpy := (hcover y hy).2
    have hpy2 : P y ∈ closedBall (0 : E) 2 := by
      simp only [mem_closedBall, dist_zero_right]
      linarith
    have hh := (hchart (P y) hpy2).2.2.1
    rw [(hcover y hy).1, hrx, sub_zero] at hh
    exact ⟨by linarith, by nlinarith⟩
  refine ⟨ρ, (M + 1) * C * Cp, hρ, by positivity, ?_⟩
  intro f hf hDf y hy hry z hz hrz
  have hdiff (q : E) (_ : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : DifferentiableAt ℝ (f ∘ G) q :=
    (hf.differentiable (by norm_num) (G q)).comp q (hG.differentiable (by norm_num) q)
  have hbound (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : ‖fderiv ℝ (f ∘ G) q‖ ≤ M * C := by
    rw [fderiv_comp q (hf.differentiable (by norm_num) (G q)) (hG.differentiable (by norm_num) q)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDf (G q) (hlevel q hq)) (hchart q (hlarge q hq)).2.2.2.1
        (norm_nonneg _) hM)
  have hraw := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (OAI.Analysis.PDE.Elliptic.convex_closedHalfBall v)
    (hcoord z hz hrz) (hcoord y hy hry)
  change ‖f (G (P y)) - f (G (P z))‖ ≤ M * C * ‖P y - P z‖ at hraw
  rw [(hcover y hy).1, (hcover z hz).1] at hraw
  calc
    ‖f y - f z‖ ≤ M * C * ‖P y - P z‖ := hraw
    _ ≤ M * C * (Cp * ‖y - z‖) := mul_le_mul_of_nonneg_left (hLip y hy z hz) (mul_nonneg hM hC0)
    _ ≤ (M + 1) * C * Cp * ‖y - z‖ := by nlinarith [mul_nonneg (mul_nonneg hC0 hCp.le) (norm_nonneg (y - z))]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_Equicontinuity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

theorem lipschitz_near_closed_sublevel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (x : E) (hx : r x ≤ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ f : E → F, ContDiff ℝ 1 f →
      (∀ z, r z ≤ 0 → ‖fderiv ℝ f z‖ ≤ M) →
      ∀ y ∈ closedBall x ρ, r y ≤ 0 → ∀ z ∈ closedBall x ρ, r z ≤ 0 →
        ‖f y - f z‖ ≤ L * ‖y - z‖ := by
  by_cases hzero : r x = 0
  · exact lipschitz_near_regular_sublevel hr x hzero (hreg x hzero) hM
  have hneg : r x < 0 := lt_of_le_of_ne hx hzero
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hr.continuous continuous_const).mem_nhds hneg)
  have hclosed : ∀ y ∈ closedBall x (ε / 2), r y ≤ 0 := by
    intro y hy
    exact (hball (closedBall_subset_ball (by linarith : ε / 2 < ε) hy)).le
  refine ⟨ε / 2, M + 1, by positivity, by positivity, ?_⟩
  intro f hf hDf y hy _ z hz _
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun q (_ : q ∈ closedBall x (ε / 2)) ↦ hf.differentiable (by norm_num) q)
    (fun q hq ↦ hDf q (hclosed q hq)) (convex_closedBall x (ε / 2)) hz hy
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Actual first derivative bounds give equicontinuity right up to a
regular physical boundary, without a global convexity assumption. -/
theorem equicontinuous_regular_sublevel {E F J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : J → E → F) (hf : ∀ j, ContDiff ℝ 1 (f j)) {M : ℝ} (hM : 0 ≤ M)
    (hDf : ∀ j z, r z ≤ 0 → ‖fderiv ℝ (f j) z‖ ≤ M) :
    Equicontinuous (fun j (x : {x | r x ≤ 0}) ↦ f j x) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨ρ, L, hρ, hL, hb⟩ := lipschitz_near_closed_sublevel (F := F) hr hreg x x.property hM
  refine ⟨min ρ (ε / L), lt_min hρ (div_pos hε hL), ?_⟩
  intro y hy j
  have hyρ : y.val ∈ closedBall x.val ρ := by
    have hh := hy.trans_le (min_le_left ρ (ε / L))
    simpa only [mem_closedBall, Subtype.dist_eq, dist_comm] using hh.le
  have hh := hb (f j) (hf j) (hDf j) x (by simpa using hρ.le) x.property y hyρ y.property
  have hnear : dist x.val y.val < ε / L := by
    simpa only [Subtype.dist_eq, dist_comm] using hy.trans_le (min_le_right ρ (ε / L))
  have hsmall : L * dist x.val y.val < ε := by
    have h := (lt_div_iff₀ hL).mp hnear
    simpa only [mul_comm] using h
  exact (show dist (f j x) (f j y) ≤ L * dist x.val y.val by
    simpa only [dist_eq_norm] using hh).trans_lt hsmall

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_JetCompactness
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

theorem equicontinuous_restrict_subset {E F J : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {S K : Set E} (hKS : K ⊆ S) (f : J → E → F)
    (hf : Equicontinuous (fun j (x : S) ↦ f j x)) :
    Equicontinuous (fun j (x : K) ↦ f j x) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.equicontinuousAt_iff.mp (hf ⟨x, hKS x.property⟩) ε hε
  exact ⟨δ, hδ, fun y hy j ↦ hd ⟨y, hKS y.property⟩ hy j⟩

/-- Simultaneous value, gradient and Hessian compactness on a compact
portion of the closed physical domain. In contrast to interior-ball
compactness this includes the boundary and needs no convexity of K. -/
theorem exists_jet_uniform_limit_on_regular_closed_domain {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {K : Set E} (hK : IsCompact K) (hKr : K ⊆ {x | r x ≤ 0})
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {α C M₀ M₁ M₂ : ℝ} (hα : 0 < α) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * (dist x y) ^ α) :
    ∃ (v : K → ℝ) (G : K → E →L[ℝ] ℝ) (H : K → E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k (x : K) ↦ u (φ k) x) v atTop ∧
      TendstoUniformly (fun k (x : K) ↦ fderiv ℝ (u (φ k)) x) G atTop ∧
      TendstoUniformly (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hD (k) : ContDiff ℝ 1 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hDD (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (u k))) := (hD k).fderiv_right (by norm_num)
  have he₀ := equicontinuous_regular_sublevel hr hreg u
    (fun k ↦ (hu k).of_le (by norm_num)) hM₁ h₁
  have he₁ := equicontinuous_regular_sublevel hr hreg (fun k ↦ fderiv ℝ (u k)) hD hM₂ h₂
  have he₂ : Equicontinuous (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x) :=
    equicontinuous_of_uniform_holder
      (u := fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x) hα
      (fun k (x : K) (y : K) ↦ hholder k x (hKr x.property) y (hKr y.property))
  exact exists_three_uniform_limits
    (fun k (x : K) ↦ u k x) (fun k (x : K) ↦ fderiv ℝ (u k) x)
    (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x)
    (fun k ↦ (hu k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hD k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hDD k).continuous.comp continuous_subtype_val)
    (fun k x ↦ h₀ k x (hKr x.property)) (fun k x ↦ h₁ k x (hKr x.property))
    (fun k x ↦ h₂ k x (hKr x.property))
    (equicontinuous_restrict_subset hKr u he₀)
    (equicontinuous_restrict_subset hKr (fun k ↦ fderiv ℝ (u k)) he₁) he₂

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LatticeCauchy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

/-- Uniform Cauchy convergence on a fundamental cell controls the supremum
norm on the whole closed periodic domain. Cell faces need not be removed. -/
theorem cauchySeq_bcf_of_lattice_cell {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → ({x | r x ≤ 0} →ᵇ F))
    (huper : ∀ n, LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n)))
    (hu : UniformCauchySeqOn (fun n ↦ OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n)) atTop
      (latticeSublevelCell e lat K r)) : CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro m hm n hn
  apply lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  let y := latticeRepresentative e lat x
  have hy : y ∈ latticeSublevelCell e lat K r :=
    latticeRepresentative_mem_sublevelCell e lat hr hbounded x.property
  have hmrep := (huper m).representative x
  have hnrep := (huper n).representative x
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] at hmrep hnrep
  have hsmall := hN m hm n hn y hy
  change dist (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u m) (latticeRepresentative e lat x))
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n) (latticeRepresentative e lat x)) < ε / 2 at hsmall
  rw [hmrep, hnrep, dist_eq_norm] at hsmall
  exact hsmall.le

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LatticeUniformLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

theorem latticePeriodic_bcf_of_eq {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {S : Set E}
    (hS : LatticePeriodic e lat (fun x ↦ x ∈ S)) (u : S →ᵇ F) (f : E → F)
    (hf : LatticePeriodic e lat f) (hu : ∀ x : S, u x = f x) :
    LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u) := by
  intro x l
  let y := e.symm ((e x).1 + (l : P), (e x).2)
  have hy : y ∈ S ↔ x ∈ S := Iff.of_eq (hS x l)
  by_cases hx : x ∈ S
  · change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u x
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hy.mpr hx), OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ hx, hu, hu]
    exact hf x l
  · have hy' : y ∉ S := fun h ↦ hx (hy.mp h)
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u x
    simp only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension, zeroExtend, dite_eq_right hx, dite_eq_right hy']

/-- A uniform limit of the original periodic fields on one closed cell
makes their full-domain bounded-continuous representatives Cauchy. -/
theorem cauchySeq_bcf_of_lattice_uniform_limit {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → ({x | r x ≤ 0} →ᵇ F)) (f : ℕ → E → F)
    (hf : ∀ n, LatticePeriodic e lat (f n))
    (hu : ∀ n (x : {x | r x ≤ 0}), u n x = f n x)
    (v : latticeSublevelCell e lat K r → F)
    (hlim : TendstoUniformly (fun n (x : latticeSublevelCell e lat K r) ↦ f n x) v atTop) :
    CauchySeq u := by
  apply cauchySeq_bcf_of_lattice_cell e lat hr hbounded u
    (fun n ↦ latticePeriodic_bcf_of_eq (hr.comp (fun t ↦ t ≤ 0)) (u n) (f n) (hf n) (hu n))
  have hl : TendstoUniformly
      (fun n (x : latticeSublevelCell e lat K r) ↦ OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n) x) v atTop := by
    convert hlim using 1
    all_goals try with_reducible_and_instances rfl
    funext n x
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property.2, hu]
  exact (uniform_limit_zeroExtend hl).uniformCauchySeqOn

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_BanachCompactness
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

/-- Compactness in the genuine lower-Hölder Banach norm, on the entire
closed periodic domain. Only the original smooth functions are assumed;
their limit is constructed using the closed derivative graph. -/
theorem exists_closed_banach_subsequence {E P V ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    (huper : ∀ k, LatticePeriodic e lat (u k))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΦ : ∀ k, ‖Φ k‖ ≤ M)
    (hv : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ k) x = u k x)
    (hG : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ k) x = fderiv ℝ (u k) x)
    (hH : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ k) x =
      fderiv ℝ (fderiv ℝ (u k)) x) :
    ∃ (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (α / 2)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα.le (Φ (φ k))) atTop (𝓝 g) := by
  have hb₀ (k x) (hx : r x ≤ 0) : ‖u k x‖ ≤ M := by
    rw [← hv k ⟨x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ k)).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le (Φ k)).trans (hΦ k))
  have hb₁ (k x) (hx : r x ≤ 0) : ‖fderiv ℝ (u k) x‖ ≤ M := by
    rw [← hG k ⟨x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ k)).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le (Φ k)).trans (hΦ k))
  have hb₂ (k x) (hx : r x ≤ 0) : ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M := by
    rw [← hH k ⟨x, hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (Φ k)) ⟨x, hx⟩).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le (Φ k)).trans (hΦ k))
  have hholder (k x) (hx : r x ≤ 0) (y) (hy : r y ≤ 0) :
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤
        M * (dist x y) ^ α := by
    rw [← hH k ⟨x, hx⟩, ← hH k ⟨y, hy⟩]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder (Φ k) ⟨x, hx⟩ ⟨y, hy⟩).trans
      (mul_le_mul_of_nonneg_right (hΦ k) (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨v, G, H, _, _, _, φ, hφ, hlv, hlG, hlH⟩ :=
    exists_jet_uniform_limit_on_regular_closed_domain hr hreg
      (isCompact_latticeSublevelCell e lat hK hr.continuous) inter_subset_right
      u hu hα hM hM hb₀ hb₁ hb₂ hholder
  have cv : CauchySeq (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ u (φ k)) (fun k ↦ huper (φ k)) (fun k ↦ hv (φ k)) v hlv
  have cG : CauchySeq (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ fderiv ℝ (u (φ k))) (fun k ↦ (huper (φ k)).fderiv)
      (fun k ↦ hG (φ k)) G hlG
  have cH : CauchySeq (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) (fun k ↦ (huper (φ k)).fderiv.fderiv)
      (fun k ↦ hH (φ k)) H hlH
  obtain ⟨g, hg⟩ := OAI.Analysis.Normed.Function.Holder.C2Holder.exists_lowerHalf_limit
    (isOpen_lt hr.continuous continuous_const) hα.le (fun k ↦ Φ (φ k)) hM
    (fun k ↦ hΦ (φ k)) cv cG cH
  exact ⟨g, φ, hφ, hg⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_IndexedHolderApprox
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
/-- Smooth approximation commutes with an isometric change of coordinates.
In particular the estimate is in the physical norm, with no dimension factor. -/
theorem exists_isometric_periodic_smooth_holder_approximation {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set E} [Nonempty K] (hK : LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f))) :
    ∃ F : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, LatticePeriodic e b (F j)) ∧
      (∀ j x, |F j x| ≤ ‖f‖) ∧
      (∀ j x y, |F j x - F j y| ≤ ‖f‖ * dist x y ^ α) ∧
      TendstoUniformly (fun j (y : K) ↦ F j y) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) atTop := by
  obtain ⟨g, hgn, hgp, hgf⟩ := OAI.Analysis.Normed.Function.Holder.exists_periodic_scalar_holder_extension e b hK hα hα1 f hf
  let g' : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value g (L.symm y)
  let e' : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V :=
    L.symm.toContinuousLinearEquiv.trans e
  have hgc : Continuous g' := (OAI.Analysis.Normed.Function.Holder.HolderMap.value g).continuous.comp L.symm.continuous
  have hgB (x) : |g' x| ≤ ‖f‖ := by
    have h : |g' x| ≤ ‖g‖ := by
      simpa only [g', Real.norm_eq_abs] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le g (L.symm x)
    exact h.trans hgn
  have hgH (x y) : |g' x - g' y| ≤ ‖f‖ * ‖x - y‖ ^ α := by
    have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le g (L.symm x) (L.symm y)
    rw [Real.norm_eq_abs, L.symm.isometry.dist_eq, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hgn (Real.rpow_nonneg (norm_nonneg _) _))
  have hgp' : LatticePeriodic e' b g' := by
    intro x l
    simpa [e', g'] using hgp (L.symm x) l
  let G : ℕ → EuclideanSpace ℝ (Fin m) → ℝ := fun j ↦ OAI.Analysis.PDE.Schauder.smoothData (OAI.Analysis.PDE.Schauder.standardMollifier m j) g'
  let F : ℕ → E → ℝ := fun j x ↦ G j (L x)
  have hFp (j) : LatticePeriodic e b (F j) := by
    intro x l
    have h := smoothData_latticePeriodic e' b (OAI.Analysis.PDE.Schauder.standardMollifier m j) g' hgp' (L x) l
    simpa [e', F, G] using h
  refine ⟨F, fun j ↦ (OAI.Analysis.PDE.Schauder.contDiff_smoothData _ _ hgc).comp L.contDiff, hFp,
    fun j x ↦ smoothData_uniform_bound _ _ hgB (L x), ?_, ?_⟩
  · intro j x y
    have h := OAI.Analysis.PDE.Schauder.smoothData_holder (OAI.Analysis.PDE.Schauder.standardMollifier m j) g' hgc hgH (L x) (L y)
    simpa only [F, G, ← dist_eq_norm, L.isometry.dist_eq] using h
  · have ht := smoothData_tendstoUniformly g' hgc (norm_nonneg f) hα hgH
    have hs := ht.comp (fun y : K ↦ L y)
    simpa only [F, G, g', Function.comp_def, L.symm_apply_apply, hgf] using hs

omit [Fintype ι] in
/-- The approximation theorem in the quaternionic coordinates of the
nonlinear Dirichlet problem. -/
theorem exists_fourSlot_periodic_smooth_holder_approximation {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set (CoordinateSpace n 4)} [Nonempty K]
    (hK : LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f))) :
    ∃ F : ℕ → CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, LatticePeriodic e b (F j)) ∧
      (∀ j x, |F j x| ≤ ‖f‖) ∧
      (∀ j x y, |F j x - F j y| ≤ ‖f‖ * dist x y ^ α) ∧
      TendstoUniformly (fun j (y : K) ↦ F j y) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) atTop :=
  exists_isometric_periodic_smooth_holder_approximation (flattenFourSlots n) e b hK hα hα1 f hf

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Data
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Continuous periodic data are uniformly bounded on a domain with compact
transverse closure. Continuity only on the closed physical domain suffices. -/
theorem exists_lattice_norm_bound {W : Type*} [SeminormedAddCommGroup W]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {f : E → W} (hf : ContinuousOn f {x | r x ≤ 0}) (hfper : LatticePeriodic e lat f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, r x ≤ 0 → ‖f x‖ ≤ M := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hf.mono hKD).norm
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  intro x hx
  have hrep : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hm : ‖f (latticeRepresentative e lat x)‖ ≤ M := hM (mem_image_of_mem _ hrep)
  rw [hfper.representative] at hm
  exact hm.trans (by linarith [le_max_left M 0])

theorem exists_lattice_positive_lower
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) (hne : {x | r x ≤ 0}.Nonempty)
    {f : E → ℝ} (hf : ContinuousOn f {x | r x ≤ 0}) (hfper : LatticePeriodic e lat f)
    (hpos : ∀ x, r x ≤ 0 → 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, r x ≤ 0 → m ≤ f x := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  have hrep (x) (hx : r x ≤ 0) : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hrep x hx⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne (hf.mono hKD)
  refine ⟨f y, hpos y (hKD hy), ?_⟩
  intro x hx
  have hm : f y ≤ f (latticeRepresentative e lat x) := hmin (hrep x hx)
  rwa [hfper.representative] at hm

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Linearized
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem moore_strict_maximum_principle_representatives {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0}) (hr : Continuous r)
    (hf : ContDiff ℝ 2 f) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 < mooreLinearization A f x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ hf.continuous.continuousOn
  by_cases hyz : r y = 0
  · rw [← hfp x hx]
    exact (hmax (hrep x hx)).trans (hbd y hyz)
  · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
    have hlocal := localMax_of_compact_representatives p hr hrep hfp hyneg hmax
    obtain ⟨C, hAC, hCA⟩ := OAI.LinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef (A y) (hA y hyneg)
    have hnonpos := mooreLinearization_nonpos_of_localMax C (hA y hyneg) hAC hCA
      (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef (A y) (hA y hyneg)).le hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyneg))

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem moore_maximum_principle_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {M : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ mooreLinearization A f x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x + ε * r x ≤ M := by
    apply moore_strict_maximum_principle_representatives (A := A)
      (latticeRepresentative e lat)
      (isCompact_latticeSublevelCell e lat hC hr.continuous) inter_subset_right hr.continuous
      (hf.add (hr.const_smul ε))
      (fun z hz ↦ latticeRepresentative_mem_sublevelCell e lat hrper hbounded hz)
      (fun z _ ↦ (hfper.add (hrper.smul ε)).representative z) hA _ _ x hx
    · intro z hz
      rw [mooreLinearization_add_smul A hf hr]
      exact add_pos_of_nonneg_of_pos (hL z hz) (mul_pos hε (hrL z hz))
    · intro z hz
      simpa only [hz, smul_zero, add_zero] using hbd z hz
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * r x) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))

theorem moore_linearized_upper_estimate_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {B c : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ mooreLinearization A f x + c * mooreLinearization A r x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ B) :
    ∀ x, r x ≤ 0 → f x ≤ B - c * r x := by
  have hbound := moore_maximum_principle_lattice e lat hC hr (hf.add (hr.const_smul c))
    hrper (hfper.add (hrper.smul c)) hbounded hA
    (fun x hx ↦ by rw [mooreLinearization_add_smul A hf hr]; exact hL x hx) hrL
    (fun x hx ↦ by simpa only [hx, smul_zero, add_zero] using hbd x hx)
  intro x hx
  have h := hbound x hx
  change f x + c * r x ≤ B at h
  linarith

theorem moore_linearized_barrier_estimate_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {B c : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → |mooreLinearization A f x| ≤ c * mooreLinearization A r x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → |f x| ≤ B) :
    ∀ x, r x ≤ 0 → |f x| ≤ B - c * r x := by
  have hp := moore_linearized_upper_estimate_lattice e lat hC hr hf hrper hfper hbounded hA
    (fun x hx ↦ by have := (abs_le.mp (hL x hx)).1; linarith) hrL
    (fun x hx ↦ (le_abs_self _).trans (hbd x hx))
  have hm := moore_linearized_upper_estimate_lattice e lat hC hr (hf.const_smul (-1 : ℝ))
    hrper (hfper.smul (-1)) hbounded hA
    (fun x hx ↦ by
      rw [mooreLinearization_smul A hf]
      have := (abs_le.mp (hL x hx)).2
      linarith) hrL
    (fun x hx ↦ by simpa using (neg_le_abs _).trans (hbd x hx))
  intro x hx
  have hp' := hp x hx
  have hm' := hm x hx
  change -1 * f x ≤ B - c * r x at hm'
  exact abs_le.mpr ⟨by linarith, hp'⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_MooreBarrier
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem abs_matrix_pairing_le {I : Type*} [Fintype I]
    (A R : Matrix I I ℝ) :
    |∑ i, ∑ j, A i j * R i j| ≤ (Fintype.card I : ℝ)^2 * ‖A‖ * ‖R‖ := by
  classical
  calc
    _ ≤ ∑ i, ∑ j, |A i j * R i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : I, ∑ _j : I, ‖A‖ * ‖R‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul
        ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
        ((norm_le_pi_norm (R i) j).trans (norm_le_pi_norm R i))
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp <;> ring

theorem abs_mooreLinearization_sub_le {n : ℕ}
    (A B : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r) (x : CoordinateSpace n 4) :
    |mooreLinearization A r x - mooreLinearization B r x| ≤
      (Fintype.card (Fin n × Fin 4) : ℝ)^2 *
        ‖mooreRealMatrix (A x) - mooreRealMatrix (B x)‖ * ‖realHessian r x‖ := by
  rw [← mooreRealMatrix_linearization_at A hr.contDiffAt,
    ← mooreRealMatrix_linearization_at B hr.contDiffAt]
  change |(∑ p, ∑ q, mooreRealMatrix (A x) p q * realHessian r x p q) -
    (∑ p, ∑ q, mooreRealMatrix (B x) p q * realHessian r x p q)| ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  exact abs_matrix_pairing_le _ _

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Positivity of both genuine quaternionic Hessians supplies a uniform
positive defining-function barrier on the full periodic closed domain. -/
theorem periodic_moore_defining_positive_lower
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, r x ≤ 0 →
      c ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x := by
  by_cases hne : ({x | r x ≤ 0} : Set (CoordinateSpace n 4)).Nonempty
  · have hp : Continuous (fun x : CoordinateSpace n 4 ↦
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)) :=
      (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ).prodMk
        (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr)
    have hc : Continuous (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r) :=
      (OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).comp
        (f := fun x : CoordinateSpace n 4 ↦
          (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)) hp
    apply exists_lattice_positive_lower e lat hK hr.continuous hrp hbounded hne hc.continuousOn
    · intro x l
      unfold mooreLinearization
      rw [(hψp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) x l, (hrp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) x l]
    · intro x hx
      apply OAI.LinearAlgebra.Moore.mooreDifferential_pos_of_posDef _ _ (hψpos x hx) (hrpos x hx).posSemidef
      intro hz
      let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hh := (hrpos x hx).det_pos
      simp only [hz, OAI.LinearAlgebra.Moore.complexify_zero, Matrix.det_zero, lt_self_iff_false] at hh
  · exact ⟨1, zero_lt_one, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

/-- Uniform convergence of the actual cofactor matrices preserves half the
strict defining-function barrier after removing finitely many terms. -/
theorem eventually_periodic_moore_defining_lower
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hc : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0}) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ j, N ≤ j → ∀ x, r x ≤ 0 →
      c ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) r x := by
  obtain ⟨c, hcpos, hcmin⟩ := periodic_moore_defining_positive_lower hn e lat hK
    hr hrp hbounded hψ hψp hrpos hψpos
  have hRp : LatticePeriodic e lat (realHessian r) := by
    intro x l
    unfold realHessian
    rw [hrp.fderiv.fderiv x l]
  obtain ⟨M, hM, hRM⟩ := exists_lattice_norm_bound e lat hK hr.continuous hrp hbounded
    (continuous_realHessian hr).continuousOn hRp
  let D : ℝ := (Fintype.card (Fin n × Fin 4) : ℝ)^2 * M + 1
  have hD : 0 < D := by dsimp [D] <;> positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp hc (c / (2 * D)) (by positivity))
  refine ⟨c/2, by positivity, N, ?_⟩
  intro j hj x hx
  have he : ‖mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
      mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ < c / (2 * D) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hN j hj x hx
  have hb := abs_mooreLinearization_sub_le (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j))
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) hr x
  have hbound : |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) r x -
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x| ≤ c/2 := by
    calc
      _ ≤ (Fintype.card (Fin n × Fin 4) : ℝ)^2 *
          ‖mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
            mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ * M :=
        hb.trans (mul_le_mul_of_nonneg_left (hRM x hx) (by positivity))
      _ ≤ D * ‖mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
            mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ := by
        dsimp [D]
        nlinarith [norm_nonneg (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
          mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))]
      _ ≤ D * (c / (2 * D)) := mul_le_mul_of_nonneg_left he.le hD.le
      _ = c/2 := by field_simp
  have hbase := hcmin x hx
  have habs := (abs_le.mp hbound).1
  linarith

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_MooreBarrierBound
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- A common positive defining-function barrier gives a common C⁰ inverse
bound, independent of the coefficient field and the particular solution. -/
theorem periodic_moore_C0_bound_of_barrier
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧
      ∀ A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ),
      (∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef) →
      (∀ x, r x < 0 → c ≤ mooreLinearization A r x) →
      ∀ G : ℝ, 0 ≤ G → ∀ f : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 f → LatticePeriodic e lat f →
      (∀ x, r x = 0 → f x = 0) →
      (∀ x, r x < 0 → |mooreLinearization A f x| ≤ G) →
      ∀ x, r x ≤ 0 → |f x| ≤ B * G := by
  obtain ⟨R, hR, hRb⟩ := exists_lattice_norm_bound e lat hK hr.continuous hrp hbounded
    hr.continuous.continuousOn hrp
  refine ⟨R/c, div_pos hR hc, ?_⟩
  intro A hA hAr G hG f hf hfp hf0 hLf x hx
  have hbound := moore_linearized_barrier_estimate_lattice e lat hK hr hf hrp hfp
    hbounded hA (B := 0) (c := G/c) (fun y hy ↦ ?_)
    (fun y hy ↦ hc.trans_le (hAr y hy)) (fun y hy ↦ by simp [hf0 y hy]) x hx
  · calc
      |f x| ≤ 0 - (G/c) * r x := hbound
      _ = (G/c) * (-r x) := by ring
      _ ≤ (G/c) * R := mul_le_mul_of_nonneg_left
        ((neg_le_abs (r x)).trans (hRb x hx)) (div_nonneg hG hc.le)
      _ = (R/c)*G := by ring
  · calc
      |mooreLinearization A f y| ≤ G := hLf y hy
      _ = (G/c)*c := (div_mul_cancel₀ G hc.ne').symm
      _ ≤ (G/c)*mooreLinearization A r y :=
        mul_le_mul_of_nonneg_left (hAr y hy) (div_nonneg hG hc.le)

/-- For any convergent family of the actual cofactor matrices, one tail
has a uniform C⁰ inverse bound. Positivity is required only for the family
members to which the maximum principle is applied. -/
theorem eventually_periodic_moore_C0_bound
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hc : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0}) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ j, N ≤ j →
      (∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef) →
      ∀ G : ℝ, 0 ≤ G → ∀ f : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 f → LatticePeriodic e lat f →
      (∀ x, r x = 0 → f x = 0) →
      (∀ x, r x < 0 → |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) f x| ≤ G) →
      ∀ x, r x ≤ 0 → |f x| ≤ B * G := by
  obtain ⟨c, hcc, N, hN⟩ := eventually_periodic_moore_defining_lower hn e lat hK hr hrp
    hbounded hψ hψp hrpos hψpos u hc
  obtain ⟨B, hB, hBd⟩ := periodic_moore_C0_bound_of_barrier e lat hK hr hrp hbounded hcc
  exact ⟨B, hB, N, fun j hj hpos ↦ hBd _ hpos (fun x hx ↦ hN j hj x hx.le)⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SmoothJetBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A C¹ map has a finite Hölder bound of every exponent at most one on
each compact set, without assuming the compact set is convex. -/
theorem smooth_jet_compact_holder_bound
    (f : E → F) (hf : ContDiff ℝ 1 f) {K : Set E} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : E) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let U := max M 0
  have hU : 0 ≤ U := le_max_right _ _
  have hU' x (hx : x ∈ K) : ‖f x‖ ≤ U := (hM x hx).trans (le_max_left _ _)
  refine ⟨(L : ℝ)+2*U+1,by positivity,?_,?_⟩
  · intro x hx
    exact (hU' x hx).trans (by nlinarith [L.coe_nonneg])
  · intro x hx y hy
    by_cases hd : dist x y ≤ 1
    · have hp := Real.self_le_rpow_of_le_one dist_nonneg hd hα1
      have hxy : ‖f x-f y‖ ≤ (L : ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hL.dist_le_mul x (hsub hx) y (hsub hy)
      exact hxy.trans ((mul_le_mul_of_nonneg_left hp L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hp : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hd) hα
      have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hU' x hx,hU' y hy])
      calc
        _ ≤ 2*U := hb
        _ ≤ 2*U*(dist x y)^α := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [L.coe_nonneg]) (Real.rpow_nonneg dist_nonneg α)

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem periodic_smooth_jet_holder_bound
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, r x ≤ 0 → ‖f x‖ ≤ C) ∧
      ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨C,hC,hCB,hCH⟩ := OAI.Analysis.Calculus.Coefficients.periodic_global_bound_holder_of_compact_bounds
    e b hK hr hrp hbounded (fun _ : ℕ ↦ f) (fun _ ↦ hfp) hα (by
      intro S hS
      obtain ⟨M,hM,hMB,hMH⟩ := smooth_jet_compact_holder_bound f hf hS hα hα1
      exact ⟨M,hM,fun _ ↦ hMB,fun _ ↦ hMH⟩)
  exact ⟨C,hC,hCB 0,hCH 0⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SmoothJet
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.jetFirstNormedGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.jetFirstNormedSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.jetSecondNormedGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.jetSecondNormedSpace
/-- A global periodic C³ function determines an actual closed-domain
C²,α Banach jet. All bounds are derived, not supplied as assumptions. -/
theorem exists_periodic_C2Holder_jet
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (hup : LatticePeriodic e b u)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
      LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hD₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hD.fderiv_right (by norm_num)
  obtain ⟨M₀,hM₀,hm₀⟩ := exists_lattice_norm_bound e b hK hr hrp hbounded hu.continuous.continuousOn hup
  obtain ⟨M₁,hM₁,hm₁⟩ := exists_lattice_norm_bound e b hK hr hrp hbounded hD.continuous.continuousOn hup.fderiv
  obtain ⟨M₂,hM₂,hm₂,hh⟩ := periodic_smooth_jet_holder_bound e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ u)) hD₂ hup.fderiv.fderiv hα hα1
  let v := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff (isOpen_lt hr continuous_const) hΩD hα u
    (hu.of_le (by norm_num)) hm₀ hm₁ hm₂ hh
  have hv (x : {x | r x ≤ 0}) : OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x := rfl
  refine ⟨v,M₀+M₁+M₂,by positivity,?_,hv,fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  · apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (by positivity)
    · intro x
      exact (hm₀ x x.property).trans (by linarith)
    · intro x
      exact (hm₁ x x.property).trans (by linarith)
    · intro x
      exact (hm₂ x x.property).trans (by linarith)
    · intro x y
      exact (hh x x.property y y.property).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · exact OAI.Analysis.Normed.Function.Holder.latticePeriodic_of_value_eq (hrp.comp (fun t ↦ t ≤ 0)) v u hup hv

/-- Zero values on the actual level-set boundary place this genuine jet
in the closed periodic Dirichlet subspace. -/
theorem exists_periodic_dirichlet_C2Holder_jet
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (hup : LatticePeriodic e b u)
    (hu0 : ∀ x, r x = 0 → u x = 0)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e b := by
  obtain ⟨v,C,hC,hv,hv₀,hv₁,hv₂,hvp⟩ := exists_periodic_C2Holder_jet e b hK hr hrp hbounded
    (hΩD := hΩD) u hu hup hα hα1
  refine ⟨v,C,hC,hv,hv₀,hv₁,hv₂,?_,hvp⟩
  intro x hx
  rw [hv₀]
  exact hu0 x (le_antisymm x.property (not_lt.mp hx))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SmoothJetEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

theorem continuous_equality_on_regular_closed_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r f g : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x, r x < 0 → f x = g x) :
    ∀ x, r x ≤ 0 → f x = g x := by
  have hcl := OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r hr hreg
  intro x hx
  have hxcl : x ∈ closure ({x | r x < 0} : Set E) := by
    rw [hcl]
    exact hx
  exact closure_minimal (s := {x | r x < 0})
    (t := {x | f x = g x}) heq (isClosed_eq hf hg) hxcl

/-- A genuine interior linearized Moore equation holds at the boundary
as well, by continuity of the actual Hessians. -/
theorem mooreLinearization_on_closed_sublevel {n : ℕ}
    {r ψ u F : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 2 u) (hF : Continuous F)
    (heq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = F x) :
    ∀ x, r x ≤ 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = F x := by
  have hp : Continuous (fun x : CoordinateSpace n 4 ↦
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) :=
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ).prodMk
      (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hu)
  have hc : Continuous (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u) :=
    (OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).comp
      (f := fun x : CoordinateSpace n 4 ↦
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) hp
  exact continuous_equality_on_regular_closed_sublevel hr hreg hc hF heq

/-- The closed equation for a smooth solution is the equation of its
genuine C²,α jet, not merely an identity for a chosen representative. -/
theorem mooreLinearization_C2Holder_on_closed_sublevel {n : ℕ}
    {r ψ u F : CoordinateSpace n 4 → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 2 u) (hF : Continuous F)
    (heq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = F x)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) :
    ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F x := by
  intro x
  rw [quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots v u x (hv x)]
  exact mooreLinearization_on_closed_sublevel hr hreg hψ hu hF heq x x.property

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SmoothMooreJet
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- An actual smooth periodic solution supplies a closed-domain Banach jet
with its exact derivatives and the actual closed-domain Moore equation. -/
theorem periodic_moore_C2Holder_jet_of_solution
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ u g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 3 u)
    (hup : LatticePeriodic e lat u) (hu0 : ∀ x, r x = 0 → u x = 0)
    (hg : Continuous g)
    (hueq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = g x)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧ ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
        (∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = g x) := by
  obtain ⟨v, C, hC, hvnorm, hv0, hv1, hv2, hv⟩ :=
    exists_periodic_dirichlet_C2Holder_jet e lat hK hr.continuous hrp hbounded
      (hΩD := hΩD) u hu hup hu0 hα hα1
  refine ⟨v, hv, C, hC, hvnorm, hv0, hv1, hv2, ?_⟩
  exact mooreLinearization_C2Holder_on_closed_sublevel hr hreg hψ
    (hu.of_le (by norm_num)) hg hueq v hv2

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SmoothMooreJetExistence
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]

omit [FiniteDimensional ℝ P] in
/-- Smooth positive periodic Moore coefficients admit an actual solution
in the closed periodic C²,α Dirichlet Banach space. Its value and two
derivatives are the genuine jets of a global C³ function, and the equation
holds on the whole closed domain. No solvability or Hölder bound is assumed. -/
theorem exists_smooth_moore_dirichlet_C2Holder_solution
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r ψ g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e lat ψ)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hg : ContDiff ℝ ∞ g) (hgp : LatticePeriodic e lat g)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u ∧ LatticePeriodic e lat u ∧
      (∀ x, r x = 0 → u x = 0) ∧
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧ ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
          (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
          (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
          (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x =
            fderiv ℝ (fderiv ℝ u) x) ∧
          (∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
            (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = g x) := by
  obtain ⟨u, hu, hup, hu0, hueq⟩ := exists_smooth_moore_dirichlet_solution
    hn e lat hK hr hrp hbounded hreg hψ hψp hpos hg hgp 3 (by norm_num)
  refine ⟨u, hu, hup, hu0, ?_⟩
  exact periodic_moore_C2Holder_jet_of_solution e lat hK (hr.of_le (by norm_num))
    hrp hbounded hreg (hψ.of_le (by norm_num)) hu hup hu0 hg.continuous hueq hα hα1

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_Limit
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance roughFirstGroup_rc099d9_1 : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughFirstSpace_rc099d9_1 : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSecondGroup_rc099d9_1 : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSecondSpace_rc099d9_1 : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
theorem quaternionHessianField_lowerHalf {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} (hα : 0 ≤ α)
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (x : D) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD (α / 2) OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u)) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots u) x := rfl

omit [Fintype ι] in
/-- Varying genuine Moore equations pass to a lower-exponent compact limit,
while the original Hölder exponent, norm and zero-periodic boundary conditions remain intact. -/
theorem exists_moore_dirichlet_solution_of_lowerHalf_limit
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : ℕ → D → Matrix (Fin n) (Fin n) Q)
    (A₀ : D → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → D → ℝ) (F₀ : D → ℝ)
    (hF : ∀ x, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, OAI.LinearAlgebra.Moore.mooreDifferential n (A j x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (Φ j)) x) = F j x)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD (α / 2))
    (hlim : Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j)) atTop (𝓝 g)) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖u‖ ≤ M ∧
      u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots u) x) = F₀ x) ∧
      OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u = g := by
  obtain ⟨u, hu, hug⟩ := OAI.Analysis.Normed.Function.Holder.C2Holder.exists_original_exponent_of_lowerHalf_limit hα hM Φ g hΦ hlim
  have hg : g ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.isClosed_latticeDirichlet e lat).mem_of_tendsto hlim
      (Eventually.of_forall (fun j ↦ hmem j))
  have humem : u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat := by
    rw [← hug] at hg
    exact hg
  refine ⟨u, hu, humem, ?_, hug⟩
  intro x
  have hH := quaternionHessianField_tendsto OAI.Analysis.Calculus.Quaternion.fourSlots hlim x
  have hprod := ((OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).tendsto
    (A₀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD (α / 2) OAI.Analysis.Calculus.Quaternion.fourSlots g) x)).comp
    ((hA x).prodMk_nhds hH)
  have heqg : OAI.LinearAlgebra.Moore.mooreDifferential n (A₀ x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD (α / 2) OAI.Analysis.Calculus.Quaternion.fourSlots g) x) = F₀ x := by
    apply tendsto_nhds_unique hprod
    simpa only [Function.comp_def, quaternionHessianField_lowerHalf, heq] using hF x
  simpa only [← hug, quaternionHessianField_lowerHalf] using heqg

omit [Fintype ι] in
theorem exists_moore_dirichlet_solution_of_subsequence
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : ℕ → D → Matrix (Fin n) (Fin n) Q)
    (A₀ : D → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → D → ℝ) (F₀ : D → ℝ)
    (hF : ∀ x, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, OAI.LinearAlgebra.Moore.mooreDifferential n (A j x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (Φ j)) x) = F j x)
    (hcompact : ∃ g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD (α / 2), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ (φ j))) atTop (𝓝 g)) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ M ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F₀ x := by
  obtain ⟨g, φ, hφ, hlim⟩ := hcompact
  obtain ⟨v, hvnorm, hvmem, hveq, _⟩ := exists_moore_dirichlet_solution_of_lowerHalf_limit
    e lat hα hM (fun j ↦ A (φ j)) A₀
    (fun x ↦ (hA x).comp hφ.tendsto_atTop)
    (fun j x ↦ F (φ j) x) F₀ (fun x ↦ (hF x).comp hφ.tendsto_atTop)
    (fun j ↦ Φ (φ j)) (fun j ↦ hΦ (φ j)) (fun j ↦ hmem (φ j))
    (fun j ↦ heq (φ j)) g hlim
  exact ⟨v, hvnorm, hvmem, hveq⟩

theorem exists_moore_dirichlet_solution_of_smooth_approximants [NeZero n]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M)
    (A : ℕ → {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (A₀ : {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → CoordinateSpace n 4 → ℝ) (F₀ : {x | r x ≤ 0} → ℝ)
    (hF : ∀ x : {x | r x ≤ 0}, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (u : ℕ → CoordinateSpace n 4 → ℝ) (hu : ∀ j, ContDiff ℝ 2 (u j))
    (hup : ∀ j, LatticePeriodic e lat (u j))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (hv : ∀ j (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ j) x = u j x)
    (hD : ∀ j (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ j) x = fderiv ℝ (u j) x)
    (hDD : ∀ j (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ j) x = fderiv ℝ (fderiv ℝ (u j)) x)
    (heq : ∀ j x, OAI.LinearAlgebra.Moore.mooreDifferential n (A j x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (Φ j)) x) = F j x) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ M ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F₀ x := by
  apply exists_moore_dirichlet_solution_of_subsequence e lat hα.le hM A A₀ hA
    (fun j x ↦ F j x) F₀ hF Φ hΦ hmem heq
  exact exists_closed_banach_subsequence e lat hK hr hrp hbounded hreg
    hα hM u hu hup Φ hΦ hv hD hDD

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_Schauder
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance roughSupFirstGroup_rc099d9_1 : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupFirstSpace_rc099d9_1 : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupSecondGroup_rc099d9_1 : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupSecondSpace_rc099d9_1 : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
omit [Fintype ι] in
/-- A common maximum-principle bound removes the C⁰ term for genuine
smooth representatives, exactly the solutions used before compactness. -/
theorem moore_schauder_bound_of_C0
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r : CoordinateSpace n 4 → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C B G : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hest : MooreDirichletSchauderSupEstimate e lat hΩD α (fun x ↦ A x) C)
    (hbound : ∀ u : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 u → LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 → |mooreLinearization A u x| ≤ G) →
      ∀ x, r x ≤ 0 → |u x| ≤ B * G)
    (F : CoordinateSpace n 4 → ℝ)
    (hF : ∀ x : {x | r x ≤ 0}, |F x| ≤ G)
    (hFH : ∀ x y : {x | r x ≤ 0}, |F x - F y| ≤ G * dist x y ^ α)
    (u : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 3 u)
    (hup : LatticePeriodic e lat u) (hu0 : ∀ x, r x = 0 → u x = 0)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hv : v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (hv0 : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x)
    (hv1 : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x)
    (hv2 : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x)
    (heq : ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F x) :
    ‖v‖ ≤ (C * (1 + B)) * G := by
  have hLu (x : CoordinateSpace n 4) (hx : r x < 0) :
      |mooreLinearization A u x| ≤ G := by
    have hx' := heq ⟨x, hx.le⟩
    rw [quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots v u ⟨x, hx.le⟩
      (hv2 ⟨x, hx.le⟩)] at hx'
    change |OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)| ≤ G
    rw [hx']
    exact hF ⟨x, hx.le⟩
  have hvB : ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value v‖ ≤ B * G :=
    (BoundedContinuousFunction.norm_le (mul_nonneg hB hG)).2 (fun x ↦ by
      simpa only [Real.norm_eq_abs, hv0] using
        hbound u (hu.of_le (by norm_num)) hup hu0 hLu x x.property)
  calc
    ‖v‖ ≤ C * (G + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value v‖) := hest G hG F hF hFH v hv u hu hup
      (fun x hx hx' ↦ hu0 x (le_antisymm hx (not_lt.mp hx'))) hv0 hv1 hv2 heq
    _ ≤ C * (G + B * G) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hvB) hC
    _ = (C * (1 + B)) * G := by ring

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] in
/-- Simultaneous approximation with the C⁰ maximum-principle term removed
only for the genuine smooth solutions, before taking the compact limit. -/
theorem exists_rough_moore_solution_of_schauder_and_C0
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C B : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ψ : ℕ → CoordinateSpace n 4 → ℝ)
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (hψp : ∀ j, LatticePeriodic e lat (ψ j))
    (hpos : ∀ j x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x)).PosDef)
    (A₀ : {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x : {x | r x ≤ 0}, Tendsto
      (fun j ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) atTop (𝓝 (A₀ x)))
    (hestimate : ∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) C)
    (hbound : ∀ j G, 0 ≤ G → ∀ u : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 u → LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 → |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j)) u x| ≤ G) →
      ∀ x, r x ≤ 0 → |u x| ≤ B * G)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ (C * (1 + B)) * ‖f‖ ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  let : NeZero n := ⟨by omega⟩
  have hD : LatticePeriodic e lat (fun x ↦ x ∈ ({x | r x ≤ 0} : Set (CoordinateSpace n 4))) :=
    hrp.comp (fun t ↦ t ≤ 0)
  obtain ⟨F, hFs, hFp, hFB, hFH, hFlim⟩ :=
    exists_fourSlot_periodic_smooth_holder_approximation e lat hD hα hα1 f.val f.property
  have hsol (j : ℕ) := exists_smooth_moore_dirichlet_C2Holder_solution hn e lat hK
    hr hrp hbounded hreg (hψ j) (hψp j) (hpos j) (hFs j) (hFp j) (hΩD := hΩD) hα.le hα1
  choose u hu hup hu0 v hv D hDp hvD hv0 hv1 hv2 heq using hsol
  have hvnorm (j : ℕ) : ‖v j‖ ≤ (C * (1 + B)) * ‖f‖ :=
    moore_schauder_bound_of_C0 e lat hC hB (norm_nonneg f) _ (hestimate j)
      (hbound j ‖f‖ (norm_nonneg f)) (F j) (fun x ↦ hFB j x) (fun x y ↦ hFH j x y)
      (u j) (hu j) (hup j) (hu0 j) (v j) (hv j) (hv0 j) (hv1 j) (hv2 j) (heq j)
  exact exists_moore_dirichlet_solution_of_smooth_approximants e lat hK
    (hr.of_le (by norm_num)) hrp hbounded hreg hα
    (mul_nonneg (mul_nonneg hC (by linarith)) (norm_nonneg f))
    (fun j x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) A₀ hA F (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val)
    (fun x ↦ hFlim.tendsto_at x) u (fun j ↦ (hu j).of_le (by norm_num)) hup v hvnorm hv
    hv0 hv1 hv2 heq

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem exists_positive_schauder_approximation
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ u : ℕ → CoordinateSpace n 4 → ℝ, ∃ S : ℝ, 0 < S ∧
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, LatticePeriodic e lat (u j)) ∧
      (∀ j x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef) ∧
      TendstoUniformlyOn (fun j x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
        (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0} ∧
      (∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
        (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) S) := by
  obtain ⟨u, O, lam, M, hO, hDO, hlam, hM, hu, hup, hupos, hdiv,
    hell, hnorm, hholder, hmatnorm, hmatholder, hHlim, hOlim, hMlim⟩ :=
    OAI.Analysis.Calculus.Coefficients.exists_periodic_admissible_cofactor_approximation hn e lat hK
      hr hrp hbounded ψ hψ hψp hψpos hα hα1
  obtain ⟨S, hS, hSb⟩ := hschauder lam M hlam hM
  refine ⟨u, S, hS, hu, hup, hupos, hHlim, hMlim, ?_⟩
  intro j
  exact hSb (u j) (hu j) (hup j) (hupos j)
    (fun x hx ↦ hell j x (hDO hx)) (hnorm j) (hholder j)

omit [FiniteDimensional ℝ P] in
theorem exists_rough_moore_solution_of_convergent_cofactor_family
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α S : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hS : 0 < S)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hup : ∀ j, LatticePeriodic e lat (u j))
    (hupos : ∀ j x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef)
    (hHlim : TendstoUniformlyOn (fun j x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) atTop {x | r x ≤ 0})
    (hMlim : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0})
    (hSest : ∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) S) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  obtain ⟨B, hB, N, hNb⟩ := eventually_periodic_moore_C0_bound hn e lat hK
    (hr.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hrp hbounded (hψ.of_le (by norm_num)) hψp hrpos hψpos u hMlim
  refine ⟨S * (1 + B), mul_pos hS (by linarith), ?_⟩
  intro f
  apply exists_rough_moore_solution_of_schauder_and_C0 hn e lat hK hr hrp hbounded hreg
    hα hα1 hS.le hB.le (fun j ↦ u (N + j)) (fun j ↦ hu (N + j))
    (fun j ↦ hup (N + j)) (fun j ↦ hupos (N + j))
    (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) ?_ (fun j ↦ hSest (N + j)) ?_ f
  · intro x
    exact ((OAI.Analysis.Calculus.Coefficients.tendstoUniformlyOn_nat_add hHlim N).tendsto_at x.property)
  · intro j G hG
    exact hNb (N + j) (by omega) (fun x hx ↦ hupos (N + j) x hx.le) G hG

omit [FiniteDimensional ℝ P] in
/-- Solvability for a C³ potential and genuinely arbitrary periodic Hölder
forcing. The only remaining analytic hypothesis is the uniform Schauder
estimate; smooth solvability, positive coefficient approximation, C⁰ control,
compactness, and original-exponent retention are all proved. -/
theorem exists_C3_moore_dirichlet_solution_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  obtain ⟨u, S, hS, hu, hup, hupos, hHlim, hMlim, hSest⟩ :=
    exists_positive_schauder_approximation hn e lat hK hr.continuous hrp hbounded
      hα.le hα1 hschauder ψ hψ hψp hψpos
  exact exists_rough_moore_solution_of_convergent_cofactor_family hn e lat hK hr hrp hbounded
    hreg hrpos hα hα1 hS ψ hψ hψp hψpos u hu hup hupos hHlim hMlim hSest

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_UnconditionalLinear
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] in
/-- The genuine linearized Moore Dirichlet equation is solvable for arbitrary
periodic Hölder forcing. The uniform Schauder estimate is proved, not an input. -/
theorem exists_C3_moore_dirichlet_solution_unconditional_oai
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  exact exists_C3_moore_dirichlet_solution_of_uniform_schauder
    hn e lat hK hr hrp hbounded hreg hrpos hα hα1.le
    (uniform_periodic_moore_schauder hn e lat hK r (hr.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      hrp hbounded hreg hα hα1) ψ hψ hψp hψpos

end OAI.Analysis.PDE.Dirichlet
end
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.Analysis.PDE.Dirichlet.exists_C3_moore_dirichlet_solution_unconditional_oai.{u_1, u_2, u_3} := @OAI.Analysis.PDE.Dirichlet.exists_C3_moore_dirichlet_solution_unconditional_oai.{u_1, u_2, u_3}
