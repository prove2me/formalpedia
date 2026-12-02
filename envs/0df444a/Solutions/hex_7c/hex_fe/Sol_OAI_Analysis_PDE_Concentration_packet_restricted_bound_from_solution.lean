-- Prove2me | solution 1 for OAI.Analysis.PDE.Concentration.packet_restricted_bound_from_solution
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:00:08.122814+00:00
-- url     : https://prove2.me/submissions/71c9ee6c-619a-4cf0-a2a2-02debfc42b3d

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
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
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006
import Definitions.hex_95.hex_ea.Def_OAIQ538LSB007
import Theorems.hex_f4.hex_4d.Thm_OAI_Analysis_PDE_Concentration_packet_combined_energy_local_weak_bound
import Theorems.hex_45.hex_70.Thm_OAI_Analysis_PDE_Concentration_packet_input_energy_bound
import Theorems.hex_90.hex_26.Thm_OAI_Analysis_PDE_Concentration_packet_output_energy_bound

section
-- module Solutions.OAIQ538LS.Compat
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- Mathlib d13f23b's `exists_contDiff_support_eq_eq_one_iff` (CircleDomains, q146). -/
theorem _root_.exists_contDiff_support_eq_eq_one_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞} {s t : Set E} (hs : IsOpen s)
    (ht : IsClosed t) (h : t ⊆ s) :
    ∃ f : E → ℝ, ContDiff ℝ n f ∧ Set.range f ⊆ Set.Icc 0 1 ∧ Function.support f = s ∧
      (∀ x, x ∈ t ↔ f x = 1) := by
  simpa [contMDiff_iff_contDiff] using
    exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ E) (n := n) hs ht h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Algebra
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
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
-- module Solutions.OAIQ538LS.Calculus_Current_Algebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Algebra of the wave current in `sections/current.tex`.

The complex field here represents the commutative quaternionic plane
`span(1, k)`. The order of quaternionic amplitudes is retained separately
in the outer-product lemmas.
-/

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open scoped Matrix

noncomputable section

theorem complexK_star (z : ℂ) : star (complexK z) = complexK (star z) := by
  ext <;> simp [complexK]

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_AmplitudeBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Phase-independent Gaussian amplitude bounds for the actual wave current. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open scoped Matrix Matrix.Norms.Elementwise

theorem phaseComplex_norm {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) :
    ‖phaseComplex cR cI L x‖ = ‖(⟨cR, cI⟩ : ℂ)‖ := by
  have hsq : Complex.normSq (phaseComplex cR cI L x) = Complex.normSq (⟨cR, cI⟩ : ℂ) := by
    simp only [Complex.normSq_apply, phaseComplex, phaseF, phaseG]
    nlinarith [Real.sin_sq_add_cos_sq (phaseArgument L x),
      congrArg (fun t : ℝ => t * cR ^ 2) (Real.sin_sq_add_cos_sq (phaseArgument L x)),
      congrArg (fun t : ℝ => t * cI ^ 2) (Real.sin_sq_add_cos_sq (phaseArgument L x))]
  simp only [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (phaseComplex cR cI L x), norm_nonneg (⟨cR, cI⟩ : ℂ)]

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Smooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem realQCLM_apply (r : ℝ) : realQCLM r = (r : Quaternion ℝ) := by
  ext <;> simp [realQCLM]

theorem complexKCLM_apply (c : ℂ) : complexKCLM c = complexK c := by
  ext <;> simp [complexKCLM, complexK]

theorem contDiff_complexK : ContDiff ℝ ⊤ (fun c : ℂ => complexK c) := by
  have heq : (fun c : ℂ => complexK c) = complexKCLM :=
    funext (fun c => (complexKCLM_apply c).symm)
  rw [heq]
  exact complexKCLM.contDiff

theorem contDiff_starQ : ContDiff ℝ ⊤ (star : Quaternion ℝ → Quaternion ℝ) := by
  have hr : ContDiff ℝ ⊤ (fun q : Quaternion ℝ => (q.re : Quaternion ℝ)) := by
    convert realQCLM.contDiff.comp quaternionReCLM.contDiff using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    exact (realQCLM_apply _).symm
  convert (hr.add hr).sub contDiff_id using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  ext <;> simp

theorem contDiff_movingEmbed :
    ContDiff ℝ ⊤ (fun p : ℂ × ℂ => movingEmbed p.1 p.2) := by
  have he : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => complexK p.1) :=
    contDiff_complexK.comp contDiff_fst
  have hr : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => (p.2.re : Quaternion ℝ)) := by
    have hp : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => p.2.re) :=
      Complex.reCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : ℂ × ℂ → ℂ))
    convert realQCLM.contDiff.comp hp using 1
    all_goals try with_reducible_and_instances rfl
    funext p
    exact (realQCLM_apply _).symm
  have hi : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => (p.2.im : Quaternion ℝ)) := by
    have hp : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => p.2.im) :=
      Complex.imCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : ℂ × ℂ → ℂ))
    convert realQCLM.contDiff.comp hp using 1
    all_goals try with_reducible_and_instances rfl
    funext p
    exact (realQCLM_apply _).symm
  exact hr.add ((he.mul contDiff_const).mul hi)

theorem contDiffAt_movingUnit {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (movingUnit (d := d)) z := by
  have hy : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => ‖w none‖) z :=
    (contDiffAt_apply ℝ ℂ none z).norm ℂ hY
  have hC : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => (‖w none‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hy
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  change ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => w none / (‖w none‖ : ℂ)) z
  simpa only [div_eq_mul_inv] using
    (contDiffAt_apply ℝ ℂ none z).mul (hC.fun_inv hn)

theorem contDiffAt_modeEnvelope {d : ℕ} (κ : ℝ) (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (modeEnvelope κ v) z := by
  have hy : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => ‖w none‖) z :=
    (contDiffAt_apply ℝ ℂ none z).norm ℂ hY
  have hn : ‖z none‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  have hd : ContDiffAt ℝ ⊤ (fun w => squaredDistance (ratio w) v) z := by
    apply ContDiffAt.sum
    intro i _
    exact ((contDiffAt_ratio z hY i).sub contDiffAt_const).norm_sq ℂ
  unfold modeEnvelope
  fun_prop (disch := assumption)

theorem contDiff_phaseComplex {d : ℕ} (cR cI : ℝ) (L : Index d → ℝ) :
    ContDiff ℝ ⊤ (phaseComplex cR cI L) := by
  have hF : ContDiff ℝ ⊤ (phaseF cR cI L) := by unfold phaseF phaseArgument; fun_prop
  have hG : ContDiff ℝ ⊤ (phaseG cR cI L) := by unfold phaseG phaseArgument; fun_prop
  have heq : phaseComplex cR cI L =
      (fun x => (phaseF cR cI L x : ℂ) + Complex.I * (phaseG cR cI L x : ℂ)) := by
    funext x
    apply Complex.ext <;> simp [phaseComplex]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hF).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hG))

theorem contDiffAt_modeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => modeAmplitude κ cR cI v p.1 p.2)
      (x, z) := by
  have he := (contDiffAt_movingUnit z hY).comp (x, z) contDiffAt_snd
  have hn := (contDiffAt_modeEnvelope κ v z hY).comp (x, z) contDiffAt_snd
  have hp := (contDiff_phaseComplex cR cI (modeCovector κ v)).contDiffAt.comp (x, z) contDiffAt_fst
  have hnc := Complex.ofRealCLM.contDiff.contDiffAt.comp (x, z) hn
  exact contDiff_movingEmbed.contDiffAt.comp (x, z) (he.prodMk (hnc.mul hp))

theorem contDiffAt_tangentField {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a : Index d) :
    ContDiffAt ℝ ⊤ (fun w => tangentField v w a) z := by
  have hr := contDiffAt_ratio z hY
  cases a with
  | none => exact contDiffAt_const
  | some a =>
    cases a with
    | none =>
      change ContDiffAt ℝ ⊤ (fun w => -(∑ i, ratio w i * (v i : ℂ)) / 2) z
      fun_prop
    | some i =>
      change ContDiffAt ℝ ⊤ (fun w => ((v i : ℂ) + ratio w i) / 2) z
      fun_prop

/-- Joint smoothness in all real and imaginary coordinates on `Y ≠ 0`. -/
theorem contDiffAt_modeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => modeCurrent κ cR cI v p.1 p.2 a b)
      (x, z) := by
  have hχ (a : Index d) : ContDiffAt ℝ ⊤
      (fun p : (Index d → ℝ) × (Index d → ℂ) =>
        currentColumn (ratio p.2) (fun j i => (v j i : ℂ))
          (fun j => modeAmplitude (κ j) (cR j) (cI j) (v j) p.1 p.2) a) (x, z) := by
    apply ContDiffAt.sum
    intro j _
    have hV := (contDiffAt_tangentField (v j) z hY a).comp (x, z) contDiffAt_snd
    exact (contDiff_complexK.contDiffAt.comp (x, z) hV).mul
      (contDiff_starQ.contDiffAt.comp (x, z)
        (contDiffAt_modeAmplitude (κ j) (cR j) (cI j) (v j) x z hY))
  exact (hχ a).mul (contDiff_starQ.contDiffAt.comp (x, z) (hχ b))

theorem contDiffAt_waveCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => waveCurrent κ cR cI v p.1 p.2 a b)
      (x, z) :=
  contDiffAt_modeCurrent κ
    (fun j => frequencyNormalization d (κ j) * cR j)
    (fun j => frequencyNormalization d (κ j) * cI j) v x z hY a b

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The holomorphic coordinates and defining function of the periodic fibers.
The fixed-time coordinate here is `T = Y - S₁ = √2 τ`, so that no choice of
square-root normalization enters the inversion argument. -/

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem fiberInverse_Y_ne_zero {d : ℕ} (T F : ℂ) (W : Fin d → ℂ)
    (hN : T + F ≠ 0) (hD : fiberDenominator W ≠ 0) :
    fiberInverse T W F none ≠ 0 := div_ne_zero hN hD

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Holomorphic
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Quaternion

noncomputable section
open scoped Topology

/-- The genuine second derivative of a squared norm after composition. -/
theorem hessian_norm_sq_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => ‖f y‖ ^ 2)) x v) w =
      2 * (inner ℝ (f x) ((fderiv ℝ (fderiv ℝ f) x v) w) +
        inner ℝ (fderiv ℝ f x v) (fderiv ℝ f x w)) := by
  have hf₁ := hf.differentiableAt (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu := hf.norm_sq ℝ
  have hu₂ := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : (fun y => fderiv ℝ (fun q => ‖f q‖ ^ 2) y w) =ᶠ[𝓝 x]
      (fun y => 2 * inner ℝ (f y) (fderiv ℝ f y w)) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    rw [(hy.differentiableAt (by norm_num)).hasFDerivAt.norm_sq.fderiv]
    simp
  have hleft := congrArg (fun L : E →L[ℝ] ℝ => L v) heq.fderiv_eq
  rw [fderiv_clm_apply hu₂ (differentiableAt_const w)] at hleft
  have hfw := hf₂.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hr := (hf₁.hasFDerivAt.inner ℝ hfw).const_mul (2 : ℝ)
  rw [hr.fderiv] at hleft
  simpa [fderivInnerCLM] using hleft

/-- Scalar restriction preserves both actual derivatives of a holomorphic map. -/
theorem hessian_norm_sq_holomorphic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℂ 2 f x) (v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => ‖f y‖ ^ 2)) x v) w =
      2 * (inner ℝ (f x) ((fderiv ℂ (fderiv ℂ f) x v) w) +
        inner ℝ (fderiv ℂ f x v) (fderiv ℂ f x w)) := by
  rw [hessian_norm_sq_comp (hf.restrict_scalars ℝ)]
  have hD := ((hf.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ).fderiv
  have hH := congrArg (fun L => L ![v, w])
    (hf.restrictScalars_iteratedFDeriv (𝕜 := ℝ))
  simp only [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
    iteratedFDeriv_two_apply] at hH
  change (fderiv ℂ (fderiv ℂ f) x v) w = (fderiv ℝ (fderiv ℝ f) x v) w at hH
  rw [← hH, hD]
  rfl

private theorem holomorphic_hessian_algebra (u ja jb h : ℂ) :
    (∑ α : Fin 3, ∑ β : Fin 3,
      (2 * (inner ℝ u (imaginarySlot α * imaginarySlot β * h) +
        inner ℝ (imaginarySlot α * ja) (imaginarySlot β * jb))) •
          (threeSlots α * star (threeSlots β))) =
      (4 : ℝ) • OAI.Analysis.Calculus.Current.complexK (star ja * jb) := by
  ext <;> simp [imaginarySlot, threeSlots, OAI.Analysis.Calculus.Current.complexK, Fin.sum_univ_succ] <;> ring

/-- The holomorphic-square Hessian identity from the manuscript, with actual
Fréchet derivatives rather than a prescribed Hessian array. -/
theorem imaginaryHessian_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : ContDiffAt ℂ 2 f z) (a b : ι) :
    imaginaryHessian (fun y => ‖f y‖ ^ 2) z a b =
      (4 : ℝ) • OAI.Analysis.Calculus.Current.complexK
        (star (fderiv ℂ f z (Pi.single a 1)) * fderiv ℂ f z (Pi.single b 1)) := by
  have hD (c : ι) (α : Fin 3) :
      fderiv ℂ f z (imaginaryDirection c α) =
        imaginarySlot α * fderiv ℂ f z (Pi.single c 1) := by
    simp only [imaginaryDirection, map_smul, smul_eq_mul]
  have hH (α β : Fin 3) :
      (fderiv ℂ (fderiv ℂ f) z (imaginaryDirection a α)) (imaginaryDirection b β) =
        imaginarySlot α * imaginarySlot β *
          ((fderiv ℂ (fderiv ℂ f) z (Pi.single a 1)) (Pi.single b 1)) := by
    simp only [imaginaryDirection, map_smul, smul_apply, smul_eq_mul]
    ring
  simp only [imaginaryHessian, hessianMap, hessian_norm_sq_holomorphic hf, hD, hH]
  exact holomorphic_hessian_algebra _ _ _ _

end
end OAI.Analysis.Calculus.Quaternion
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Hessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

theorem fderiv_fiberMap_single {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) (b : Index d) :
    fderiv ℂ (fun q => fiberMap w a q i) z (Pi.single b 1) = fiberJacobian w a z i b := by
  rw [fderiv_fiberMap w a z _ hY i]
  simp only [Matrix.mulVec_single_one]
  rfl

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Normal
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

theorem fderiv_phi_single {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    fderiv ℂ (phi : (Index d → ℂ) → ℂ) z (Pi.single b 1) = phaseRow (ratio z) b := by
  have he : (fun q : Index d → ℂ => fiberMap 1 10 q none) = phi := by
    funext q
    simp [fiberMap]
  have hh := fderiv_fiberMap_single 1 10 z hY none b
  rw [he] at hh
  simpa [fiberJacobian] using hh

theorem backgroundHessian_formula {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    backgroundHessian z = (4 : ℝ) •
      OAI.Analysis.Calculus.Quaternion.outer (fun b => complexK (star (phaseRow (ratio z) b))) := by
  have he : (fun q : Index d → ℂ => fiberMap 1 10 q none) = phi := by
    funext q
    simp [fiberMap]
  have hf : ContDiffAt ℂ 2 (phi : (Index d → ℂ) → ℂ) z := by
    rw [← he]
    exact contDiffAt_fiberMap_complex 1 10 z hY none
  apply Matrix.ext
  intro a b
  simp only [backgroundHessian, OAI.Analysis.Calculus.Quaternion.imaginaryHessian_norm_sq hf, fderiv_phi_single z hY,
    Matrix.smul_apply, OAI.Analysis.Calculus.Quaternion.outer, ← complexK_star, star_star, map_mul]

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Cutoff
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exact cutoff factor in the regularized wave current. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise ContDiff

theorem phaseCutoff_contDiff : ContDiff ℝ ∞ phaseCutoff := phaseBump.contDiff

end OAI.Analysis.Calculus.Current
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
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Maximum
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

theorem ellipticValue_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {x : E} (ha : ∀ i, 0 ≤ a x i)
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    ellipticValue a v f x ≤ 0 := by
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha i)
    (hessian_nonpos_of_localMax hf hmax (v x i))

/-- Strict maximum principle on an arbitrary compact domain. -/
theorem strict_maximum_principle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (hL : ∀ x ∈ interior K, 0 < ellipticValue a v f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · have hlocal := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)
    have hnonpos := ellipticValue_nonpos_of_localMax (v := v) (ha y hyi) hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)

theorem ellipticValue_add_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E)
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : E) :
    ellipticValue a v (fun y ↦ f y + c • g y) x =
      ellipticValue a v f x + c * ellipticValue a v g x := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) =
      fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y := by
    funext y
    exact ((hf₁ y).hasFDerivAt.add ((hg₁ y).hasFDerivAt.const_smul c)).fderiv
  have hD₂ : fderiv ℝ (fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y) x =
      fderiv ℝ (fderiv ℝ f) x + c • fderiv ℝ (fderiv ℝ g) x :=
    ((hf₂ x).hasFDerivAt.add ((hg₂ x).hasFDerivAt.const_smul c)).fderiv
  unfold ellipticValue
  rw [hD, hD₂]
  simp only [add_apply, smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Weak maximum principle when a strict smooth barrier exists. The usual
positive-definite elliptic case uses the squared Euclidean norm as barrier. -/
theorem maximum_principle_of_barrier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f b : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hb : ContDiff ℝ 2 b)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (hL : ∀ x ∈ interior K, 0 ≤ ellipticValue a v f x)
    (hbL : ∀ x ∈ interior K, 0 < ellipticValue a v b x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    refine strict_maximum_principle (v := v) hK (hf.add (hb.const_smul ε)) ha ?_ ?_ x hx
    · intro y hy
      rw [ellipticValue_add_smul a v hf hb]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε (hbL y hy))
    · intro y hy hyi
      exact add_le_add (hbd y hy hyi) (mul_le_mul_of_nonneg_left (hbmax hy) hε.le)
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z))
      (𝓝[>] 0) (𝓝 (f x - M)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x + ε * b x - (M + ε * b z) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  have := le_of_tendsto ht hle
  linarith

theorem hessian_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) :
    (fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) x v) v = 2 * ‖v‖ ^ 2 := by
  rw [fderiv_norm_sq, fderiv_const_smul (innerSL ℝ).differentiableAt]
  simp only [ContinuousLinearMap.fderiv, smul_apply]
  change (2 : ℕ) • (inner ℝ v v) = 2 * ‖v‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  simp [two_smul, two_mul]

theorem ellipticValue_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E) (x : E) :
    ellipticValue a v (fun y : E ↦ ‖y‖ ^ 2) x = 2 * ∑ i, a x i * ‖v x i‖ ^ 2 := by
  simp only [ellipticValue, hessian_norm_sq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The weak elliptic maximum principle. Nonnegative coefficients and positive
trace suffice; no regularity of the coefficients is needed for this statement. -/
theorem maximum_principle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (htrace : ∀ x ∈ interior K, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x ∈ interior K, 0 ≤ ellipticValue a v f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  apply maximum_principle_of_barrier hK hf (contDiff_norm_sq ℝ) ha hL ?_ hbd
  intro x hx
  rw [ellipticValue_norm_sq]
  exact mul_pos (by norm_num) (htrace x hx)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Hessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Moore_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
The faithful complex representation needed for a signed Moore determinant.
The representation is algebraic in arbitrary matrix dimension. The intended
determinant is the Pfaffian of the associated complex skew-symmetric matrix,
not a nonnegative root of its ordinary determinant.
-/

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix

/-- The Pfaffian is homogeneous of degree `n`, including on indefinite data. -/
theorem pfaffian_smul (n : ℕ) (c : ℂ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffian n (c • M) = c ^ n * pfaffian n M := by
  unfold pfaffian
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [mul_left_comm _ (c ^ n)]
  rw [← Finset.mul_sum]
  ring

theorem mooreDet_smul (n : ℕ) (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (c • A) = c ^ n * mooreDet n A := by
  have h : skewComplexify (c • A) = (c : ℂ) • skewComplexify A := by
    ext ⟨i, a⟩ ⟨j, b⟩
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
      (skewQuaternion_smul c (A i j))
  unfold mooreDet
  rw [h, pfaffian_smul, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.PDE_Energy_Algebra
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Algebraic components of Section 4 of `sections/energy.tex`.

These results formalize the determinant-segment integration and the Schur
inequality. They do not assert the PDE existence or integration-by-parts
theorems used to identify the coefficients of the energy.
-/

namespace OAI.Analysis.PDE.Energy

open _root_.MeasureTheory Matrix
open scoped MatrixOrder

/-- The two scalar coefficients of the rank-one determinant segment. -/
theorem integral_segment (n : ℕ) (X Y : ℝ) :
    (∫ t in (0 : ℝ)..1, t ^ (n + 1) * X + t ^ n * (1 - t) * Y) =
      X / (n + 2) + Y / ((n + 1) * (n + 2)) := by
  have h : (fun t : ℝ => t ^ (n + 1) * X + t ^ n * (1 - t) * Y) =
      (fun t => t ^ (n + 1) * X + (t ^ n * Y - t ^ (n + 1) * Y)) := by
    funext t
    rw [pow_succ]
    ring
  rw [h, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_pow, integral_pow]
  · simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add,
      Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The comparison step in Lemma `energy-comparison`, in dimension `n + 1`.
`Y ≤ (n+1) X` is the estimate furnished there by cofactor integration by parts. -/
theorem segment_energy_comparison (n : ℕ) {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hYX : Y ≤ (n + 1) * X) :
    let E := -(∫ t in (0 : ℝ)..1, t ^ (n + 1) * X + t ^ n * (1 - t) * Y)
    (n : ℝ) / (n + 2) * X ≤ X + E ∧ X + E ≤ X := by
  dsimp only
  rw [integral_segment]
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  constructor
  · have hYdiv : Y / ((n + 1) * (n + 2)) ≤ X / (n + 2) := by
      apply (div_le_iff₀ (mul_pos hn1 hn2)).mpr
      calc
        Y ≤ (n + 1) * X := hYX
        _ = X / (n + 2) * ((n + 1) * (n + 2)) := by field_simp
    have hid : (n : ℝ) / (n + 2) * X = X - 2 * (X / (n + 2)) := by
      field_simp
      ring
    rw [hid]
    linarith
  · have : 0 ≤ X / (n + 2) + Y / ((n + 1) * (n + 2)) := by positivity
    linarith

end OAI.Analysis.PDE.Energy
end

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

theorem pfaffian_paired_zero (n : ℕ) (k : Fin (n + 2)) :
    pfaffian (n + 2) (pairedPerturbation (n + 2) k) = 0 := by
  have hp (σ : Equiv.Perm (Fin (n + 2) × Fin 2)) :
      (∏ i : Fin (n + 2), pairedPerturbation (n + 2) k (σ (i, 0)) (σ (i, 1))) = 0 := by
    rcases pairedPerturbation_sparse (n + 2) k σ 0 1 (by simp) with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ 0) h
    · exact Finset.prod_eq_zero (Finset.mem_univ 1) h
  simp [pfaffian, hp]

theorem mooreDet_coordinateProjector_zero (n : ℕ) (k : Fin (n + 2)) :
    mooreDet (n + 2) (coordinateProjector (n + 2) k) = 0 := by
  rw [mooreDet, skewComplexify_coordinateProjector, pfaffian_paired_zero]
  rfl

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Derivative
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The full first variation of the signed Moore determinant. -/

namespace OAI.LinearAlgebra.Moore

open Matrix

/-- Euler's identity for the homogeneous degree-`n` Pfaffian polynomial. -/
theorem pfaffianDifferential_self (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n M M = (n : ℂ) * pfaffian n M := by
  have hp (σ : Equiv.Perm (Fin n × Fin 2)) (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1))) * M (σ (i, 0)) (σ (i, 1)) =
      ∏ j : Fin n, M (σ (j, 0)) (σ (j, 1)) :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  simp only [pfaffianDifferential, hp, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, pfaffian]
  simp_rw [mul_left_comm _ (n : ℂ), ← Finset.mul_sum]
  ring

/-- Euler contraction identity for the signed Moore determinant. -/
theorem mooreDifferential_self (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A A = (n : ℝ) * mooreDet n A := by
  rw [mooreDifferential, pfaffianDifferential_self, mooreDet]
  simp

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Elliptic
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Moore_Monotone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Strict ellipticity and determinant monotonicity on the positive cone. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Set
open scoped MatrixOrder ComplexOrder

theorem mooreDifferential_nonneg_of_posDef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef) :
    0 ≤ mooreDifferential n A D := by
  obtain ⟨C, hAC, hCA⟩ := exists_quaternion_inverse_of_complexify_posDef A hA
  exact mooreDifferential_nonneg n A D C hA hD hAC hCA
    (mooreDet_pos_of_complexify_posDef A hA).le

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Boundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

theorem complexify_add_pos_identity {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) {t : ℝ} (ht : 0 < t) :
    (complexify (A + t • 1)).PosDef := by
  rw [complexify_add, complexify_real_smul, complexify_one]
  exact Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul ht)

theorem mooreDet_nonneg_of_complexify_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) : 0 ≤ mooreDet n A := by
  have hc := (hasDerivAt_mooreDet_affine A 1 0).continuousAt
  have ht : Tendsto (fun t : ℝ ↦ mooreDet n (A + t • 1)) (𝓝[>] 0)
      (𝓝 (mooreDet n (A + (0 : ℝ) • 1))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ mooreDet n (A + t • 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mooreDet_pos_of_complexify_posDef _ (complexify_add_pos_identity A hA ht)).le
  simpa only [zero_smul, add_zero] using ge_of_tendsto ht hpos

theorem continuous_skewComplexify_entry {n : ℕ} (i j : Fin n × Fin 2) :
    Continuous (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).continuous.comp
    ((continuous_apply j.1).comp (continuous_apply i.1))

theorem continuous_mooreDet (n : ℕ) : Continuous (mooreDet n) := by
  unfold mooreDet pfaffian
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact continuous_skewComplexify_entry (σ (i, 0)) (σ (i, 1))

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

/-- Even at a singular positive semidefinite background, the Moore cofactor
functional is nonnegative on every positive semidefinite direction. -/
theorem mooreDifferential_nonneg_of_posSemidef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (hD : (complexify D).PosSemidef) :
    0 ≤ mooreDifferential n A D := by
  have hi : Continuous (fun t : ℝ ↦
      (A + t • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)), D)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hc : Continuous (fun t : ℝ ↦ mooreDifferential n (A + t • 1) D) :=
    (continuous_mooreDifferential n).comp
      (f := fun t : ℝ ↦ (A + t • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)), D)) hi
  have ht : Tendsto (fun t : ℝ ↦ mooreDifferential n (A + t • 1) D) (𝓝[>] 0)
      (𝓝 (mooreDifferential n (A + (0 : ℝ) • 1) D)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ mooreDifferential n (A + t • 1) D := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mooreDifferential_nonneg_of_posDef _ _ (complexify_add_pos_identity A hA ht) hD
  simpa only [zero_smul, add_zero] using ge_of_tendsto ht hpos

end OAI.LinearAlgebra.Moore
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

theorem realTrace_mul_outer {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) : realTrace (C * OAI.Analysis.Calculus.Quaternion.outer z) = (OAI.Analysis.PDE.Dirichlet.quaternionForm C z).re := by
  change (∑ i, (C * OAI.Analysis.Calculus.Quaternion.outer z) i i).re = (∑ i, ∑ j, star (z i) * C i j * z j).re
  simp only [Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.outer, quaternion_re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using quaternion_re_mul_comm (C i j * z j) (star (z i))

theorem complexify_outer_posSemidef {n : ℕ} (z : Fin n → Quaternion ℝ) :
    (complexify (OAI.Analysis.Calculus.Quaternion.outer z)).PosSemidef :=
  (complexify_posSemidef_iff (OAI.Analysis.Calculus.Quaternion.outer_isHermitian z)).mpr (OAI.Analysis.PDE.Dirichlet.quaternionForm_outer_nonneg z)

/-- Positivity of the actual cofactor matrix, including at singular positive
semidefinite backgrounds. -/
theorem mooreCofactor_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosSemidef) :
    (complexify (mooreCofactor n A)).PosSemidef := by
  apply (complexify_posSemidef_iff (mooreCofactor_isHermitian n A)).mpr
  intro z
  rw [← realTrace_mul_outer, mooreCofactor_pairing n A (OAI.Analysis.Calculus.Quaternion.outer z) (OAI.Analysis.Calculus.Quaternion.outer_isHermitian z)]
  exact mooreDifferential_nonneg_of_posSemidef A (OAI.Analysis.Calculus.Quaternion.outer z) hA (complexify_outer_posSemidef z)

end OAI.LinearAlgebra.Moore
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
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Moore_Smooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

theorem contDiff_mooreDet (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (mooreDet n) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffian n (skewComplexify A))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffian
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact contDiff_skewComplexify_entry k (σ (i, 0)) (σ (i, 1))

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
-- module Solutions.OAIQ538LS.Moore_NullLagrangian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Calculus_Quaternion_IndexedCofactor
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual Moore cofactor on an arbitrary finite coordinate index set. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder ContDiff

variable {ι : Type*} [Fintype ι]

theorem contDiff_indexedCofactor (k : ℕ∞ω) : ContDiff ℝ k (indexedCofactor (ι := ι)) := by
  change ContDiff ℝ k ((matrixFromFinCLM (ι := ι)) ∘
    (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) ∘ (matrixToFinCLM (ι := ι)))
  exact (matrixFromFinCLM (ι := ι)).contDiff.comp
    ((OAI.LinearAlgebra.Moore.contDiff_mooreCofactor (Fintype.card ι) k).comp (matrixToFinCLM (ι := ι)).contDiff)

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Cofactor
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The genuine Moore-cofactor regularizer of the fiber defining function. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder ContDiff

theorem contDiffAt_fiberHessian {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : ContDiffAt ℝ ⊤ (fiberHessian w a) z := by
  have hH : ContDiffAt ℝ ⊤ (fderiv ℝ (fderiv ℝ (fiberDefining w a))) z :=
    ((contDiffAt_fiberDefining w a z hY).fderiv_right (m := ⊤) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).fderiv_right
      (m := ⊤) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have he : ContDiffAt ℝ ⊤
      (OAI.Analysis.Calculus.Quaternion.directionalRealHessian (fun p => OAI.Analysis.Calculus.Quaternion.imaginaryDirection (ι := Index d) p.1 p.2)
        (fiberDefining w a)) z := by
    apply contDiffAt_pi.mpr
    intro p
    apply contDiffAt_pi.mpr
    intro q
    exact (hH.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  simpa only using! (OAI.Analysis.Calculus.Quaternion.hessianCLM OAI.Analysis.Calculus.Quaternion.threeSlots).contDiff.contDiffAt.comp z he

theorem contDiffAt_fiberCofactor {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : ContDiffAt ℝ ⊤ (fiberCofactor w a) z :=
  (OAI.Analysis.Calculus.Quaternion.contDiff_indexedCofactor ⊤).contDiffAt.comp z (contDiffAt_fiberHessian w a z hY)

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_AverageCompact
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual averaging of the finite wave current over compact spatial translations. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology

variable {d : ℕ} {ι α : Type*} [Fintype ι]

theorem isOpen_currentNonzeroDomain : IsOpen (currentNonzeroDomain d) :=
  isOpen_ne.preimage ((continuous_apply none).comp continuous_snd)

theorem contDiffAt_waveField (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ⊤ (waveField κ cR cI v) q := by
  apply contDiffAt_pi.mpr
  intro a
  apply contDiffAt_pi.mpr
  intro b
  exact contDiffAt_waveCurrent κ cR cI v q.1 q.2 hq a b

theorem contDiffOn_waveField (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiffOn ℝ ⊤ (waveField κ cR cI v) (currentNonzeroDomain d) :=
  fun q hq => (contDiffAt_waveField κ cR cI v q hq).contDiffWithinAt

theorem shiftedWave_mem (shift : α → Index d → ℝ) (q : CurrentSpace d) (t : α)
    (hq : q ∈ currentNonzeroDomain d) : q + (shift t, 0) ∈ currentNonzeroDomain d := by
  simpa [currentNonzeroDomain] using hq

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CompactSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of finite compact averages of translates on an invariant open set. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory
open scoped ContDiff Topology
universe u v
variable {E F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]

omit [CompleteSpace F] in
theorem hasFDerivAt_integral_translate {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O)
    {x : E} (hx : x ∈ O) :
    HasFDerivAt (fun y => ∫ t, f (y + s t) ∂μ)
      (∫ t, fderiv ℝ f (x + s t) ∂μ) x := by
  have hft (y : E) (hy : y ∈ O) (t : α) :
      HasFDerivAt (fun z => f (z + s t)) (fderiv ℝ f (y + s t)) y := by
    have hd := (hf.differentiableOn (by simp) _ (hO y hy t)).differentiableAt
      (ho.mem_nhds (hO y hy t))
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      hd.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (s t))
  have hcont : ContinuousOn (fun p : E × α => f (p.1 + s p.2)) (O ×ˢ Set.univ) :=
    hf.continuousOn.comp (continuous_fst.add (hs.comp continuous_snd)).continuousOn
      (fun p hp => hO p.1 hp.1 p.2)
  have hdcont : ContinuousOn (fun p : E × α =>
      fderiv ℝ (fun z => f (z + s p.2)) p.1) (O ×ˢ Set.univ) := by
    apply ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).comp
      (continuous_fst.add (hs.comp continuous_snd)).continuousOn
      (fun p hp => hO p.1 hp.1 p.2)).congr
    intro p hp
    exact (hft p.1 hp.1 p.2).fderiv
  have h := hasFDerivAt_integral_compact ho (fun y t => f (y + s t)) hx hcont hdcont
    (fun y hy t => (hft y hy t).differentiableAt) (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => f (y + s t)) x) =
      (fun t => fderiv ℝ f (x + s t)) := funext fun t => (hft x hx t).fderiv
  rw [he] at h
  exact h

theorem contDiffOn_integral_translate_nat (n : ℕ) {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O) :
    ContDiffOn ℝ n (fun y => ∫ t, f (y + s t) ∂μ) O := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_integral_translate ho f hf s hs hO hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, f (y + s t) ∂μ) O :=
      fun x hx => (hasFDerivAt_integral_translate ho f hf s hs hO hx).differentiableAt.differentiableWithinAt
    have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) O :=
      (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf |>.2
    have hid := ih (fderiv ℝ f) hdf
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_integral_translate ho f hf s hs hO hx).fderiv

theorem contDiffOn_integral_translate {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, f (y + s t) ∂μ) O := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_integral_translate_nat n ho f hf s hs hO

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_RegularizedSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Full smoothness of the compactly averaged regularized current. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

variable {d : ℕ} {ι α : Type*} [Fintype ι]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]

theorem contDiffOn_averagedWaveCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiffOn ℝ ∞
      (fun q : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v q.1 q.2)
      (currentNonzeroDomain d) := by
  have hc := OAI.Analysis.Calculus.Quaternion.contDiffOn_integral_translate isOpen_currentNonzeroDomain
    (waveField κ cR cI v) ((contDiffOn_waveField κ cR cI v).of_le le_top)
    (fun t => (shift t, (0 : Index d → ℂ))) (hshift.prodMk continuous_const)
    (fun q hq t => shiftedWave_mem shift q t hq) (μ := μ)
  simpa only [waveField, averagedWaveCurrent, Prod.fst_add, Prod.snd_add, add_zero] using! hc

theorem contDiffAt_averagedWaveCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ∞
      (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2) q :=
  (contDiffOn_averagedWaveCurrent μ shift hshift κ cR cI v q hq).contDiffAt
    (isOpen_currentNonzeroDomain.mem_nhds hq)

theorem contDiffAt_regularizedCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ∞
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q := by
  have hφ : ContDiffAt ℝ ∞ (phi : (Index d → ℂ) → ℂ) q.2 :=
    (contDiffAt_phi_real q.2 hq).of_le le_top
  have hg : ContDiffAt ℝ ∞ (fun y : CurrentSpace d => phaseCutoff (phi y.2 / (a : ℂ))) q :=
    (phaseCutoff_contDiff.contDiffAt.comp q.2 (hφ.div_const (a : ℂ))).comp q contDiffAt_snd
  have hA := contDiffAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hC : ContDiffAt ℝ ∞ (fun y : CurrentSpace d =>
      (fiberCofactor (1 / 10) a y.2 : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q := by
    simpa only using! ((contDiffAt_fiberCofactor (1 / 10) a q.2 hq).of_le le_top).comp q
      contDiffAt_snd
  exact (hg.smul hA).add ((contDiffAt_const (c := h ^ (50 * (d + 1)))).smul hC)

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Kernel
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalSpatialTranslate_imaginary _root_.OAI.Analysis.PDE.Concentration.physicalSpatialTranslate_spatial _root_.OAI.Analysis.PDE.Concentration.physicalSpatialTranslate_time _root_.OAI.Analysis.PDE.Concentration.spatialFramePi_apply _root_.OAI.Analysis.PDE.Concentration.spatialPiCoordinates_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normalized Japanese-bracket kernel used for spatial regularization. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory
open scoped ContDiff

theorem kernelProfile_pos (d : ℕ) (x : SpatialSpace d) : 0 < kernelProfile d x := by
  apply Real.rpow_pos_of_pos
  positivity

theorem continuous_kernelProfile (d : ℕ) : Continuous (kernelProfile d) := by
  unfold kernelProfile
  have hc : Continuous (fun x : SpatialSpace d => (1 : ℝ) + ‖x‖ ^ 2) := by fun_prop
  exact hc.rpow_const (fun x => Or.inl (ne_of_gt (by positivity)))

theorem integrable_kernelProfile (d : ℕ) : Integrable (kernelProfile d) := by
  apply integrable_rpow_neg_one_add_norm_sq
  simp only [SpatialSpace, finrank_euclideanSpace, Fintype.card_option, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

theorem integral_kernelProfile_pos (d : ℕ) : 0 < ∫ x, kernelProfile d x :=
  integral_pos_of_integrable_nonneg_nonzero (continuous_kernelProfile d)
    (integrable_kernelProfile d) (fun x => (kernelProfile_pos d x).le)
    (ne_of_gt (kernelProfile_pos d 0))

theorem kernelConstant_pos (d : ℕ) : 0 < kernelConstant d :=
  inv_pos.mpr (integral_kernelProfile_pos d)

theorem smoothingKernel_pos (d : ℕ) (h : ℝ) (hh : 0 < h) (x : SpatialSpace d) :
    0 < smoothingKernel d h x := by
  exact mul_pos (mul_pos (kernelConstant_pos d) (inv_pos.mpr (pow_pos hh _)))
    (kernelProfile_pos d _)

theorem integrable_smoothingKernel (d : ℕ) (h : ℝ) (hh : h ≠ 0) :
    Integrable (smoothingKernel d h) :=
  ((integrable_kernelProfile d).comp_smul (inv_ne_zero hh)).const_mul _

theorem integral_smoothingKernel (d : ℕ) (h : ℝ) (hh : 0 < h) :
    ∫ x, smoothingKernel d h x = 1 := by
  simp only [smoothingKernel, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (kernelProfile d) hh.le]
  simp only [SpatialSpace, finrank_euclideanSpace, Fintype.card_option, Fintype.card_fin,
    smul_eq_mul, kernelConstant]
  field_simp [ne_of_gt hh, ne_of_gt (integral_kernelProfile_pos d)]

theorem sourceKernelMeasure_isProbability (d : ℕ) (h : ℝ) (hh : 0 < h) :
    IsProbabilityMeasure (sourceKernelMeasure d h) := by
  constructor
  rw [sourceKernelMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_smoothingKernel d h hh.ne')
    (Filter.Eventually.of_forall fun x => (smoothingKernel_pos d h hh x).le)]
  rw [integral_smoothingKernel d h hh]
  simp

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Periodization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Periodization of the source kernel on the fixed spatial torus of side 100.
The compact cube represents the torus measure; no pointwise summation of a
periodized density is needed for averaging smooth periodic fields. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

theorem measurable_wrapSpatial (d : ℕ) : Measurable (wrapSpatial d) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.subtype_mk
  have hi : Measurable (fun x : SpatialSpace d => x i / 100) := by fun_prop
  exact hi.fract.const_mul 100

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Hessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual quaternionic Hessian of the physically normalized fixed-time fiber. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

theorem physicalComplexLift_apply {d : ℕ} (v : Option (Fin d) → ℂ) :
    physicalComplexLift d v = physicalLift d v := by
  funext b
  cases b with
  | none => simp [physicalComplexLift, physicalLift, Complex.real_smul]
  | some b => cases b <;> simp [physicalComplexLift, physicalLift, Complex.real_smul]

theorem contDiff_physicalEmbedding_complex {d : ℕ} (τ : ℂ) :
    ContDiff ℂ 2 (physicalEmbedding (d := d) τ) := by
  simpa only [physicalComplexLift_apply, physicalEmbedding] using!
    (physicalComplexLift d).contDiff.add (contDiff_const (c := physicalTimeOffset τ))

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Inverse
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The explicit biholomorphic inverse in physical fixed-time coordinates. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

theorem physicalCoordinates_left_inverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    physicalFiberInverse a τ (physicalFiberCoordinates a τ q) = q := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  let z := physicalEmbedding τ q
  have hYz : z none ≠ 0 := hY
  have ht : Real.sqrt 2 • τ = z none - z (some none) := by
    have h := imaginaryTime_physicalEmbedding τ q
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    change (z none - z (some none)) / (Real.sqrt 2 : ℂ) = τ at h
    rw [div_eq_iff hs] at h
    simpa only [Complex.real_smul, mul_comm] using h.symm
  have hH : inverseHeight a τ (physicalFiberCoordinates a τ q) = z none := by
    simp only [inverseHeight, physicalFiberCoordinates, Complex.real_smul, mul_div_cancel₀ _ ha']
    change (Real.sqrt 2 * τ + phi z) / fiberDenominator (ratio z) = z none
    rw [show (Real.sqrt 2 : ℂ) * τ = z none - z (some none) from ht,
      ← fiberDenominator_mul_height z]
    exact mul_div_cancel_left₀ _ hD
  funext b
  cases b with
  | none =>
    simp only [physicalFiberInverse, hH]
    exact physicalEmbedding_first τ q
  | some i =>
    simp only [physicalFiberInverse, physicalFiberCoordinates, hH]
    change ratio z i * z none = q (some i)
    rw [show ratio z i * z none = z (some (some i)) by simp [ratio, hYz]]
    simp [z, physicalEmbedding, physicalLift, physicalTimeOffset]

theorem contDiffAt_physicalFiberInverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℂ ⊤ (physicalFiberInverse a τ) u := by
  have hH : ContDiffAt ℂ ⊤ (inverseHeight a τ) u := by
    unfold inverseHeight fiberDenominator fiberQuadratic
    simp only [Complex.real_smul]
    fun_prop (disch := exact hD)
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiffAt ℂ ⊤ (fun v => Real.sqrt 2 • inverseHeight a τ v - τ) u
    exact (hH.const_smul (Real.sqrt 2)).sub contDiffAt_const
  | some i =>
    change ContDiffAt ℂ ⊤ (fun v => v (some i) * inverseHeight a τ v) u
    exact (by fun_prop : ContDiffAt ℂ ⊤ (fun v : Option (Fin d) → ℂ => v (some i)) u).mul hH

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Jacobian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The real Jacobian of the inverse physical fiber coordinates. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open scoped Topology

theorem contDiffAt_physicalFiberCoordinates {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0) :
    ContDiffAt ℂ 2 (physicalFiberCoordinates a τ) q := by
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    have he : (fun p : Option (Fin d) → ℂ => fiberMap 1 10 (physicalEmbedding τ p) none) =
        (fun p => phi (physicalEmbedding τ p)) := by funext p; simp [fiberMap]
    have hh := (contDiffAt_fiberMap_complex 1 10 (physicalEmbedding τ q) hY none).comp q
      (contDiff_physicalEmbedding_complex τ).contDiffAt
    dsimp only [Function.comp_def] at hh
    rw [he] at hh
    exact hh.div_const a
  | some i =>
    have he : (fun p : Option (Fin d) → ℂ => fiberMap 1 10 (physicalEmbedding τ p) (some i)) =
        (fun p => ratio (physicalEmbedding τ p) i) := by funext p; simp [fiberMap]
    have hh := (contDiffAt_fiberMap_complex 1 10 (physicalEmbedding τ q) hY (some i)).comp q
      (contDiff_physicalEmbedding_complex τ).contDiffAt
    dsimp only [Function.comp_def] at hh
    rw [he] at hh
    exact hh

theorem physicalInverseJacobian_ne_zero {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    physicalInverseJacobian a τ u ≠ 0 := by
  have hY : physicalEmbedding τ (physicalFiberInverse a τ u) none ≠ 0 := by
    rw [physicalEmbedding_inverse]
    exact fiberInverse_Y_ne_zero _ _ _ hN hD
  have hf := ((contDiffAt_physicalFiberCoordinates a τ _ hY).restrict_scalars ℝ).differentiableAt (by norm_num)
  have hg := ((contDiffAt_physicalFiberInverse a τ u hD).restrict_scalars ℝ).differentiableAt (by norm_num)
  have hNcont : ContinuousAt (fun v : Option (Fin d) → ℂ => Real.sqrt 2 • τ + a • v none) u :=
    continuousAt_const.add ((continuous_apply none).continuousAt.const_smul a)
  have hDcont : ContinuousAt (fun v : Option (Fin d) → ℂ => fiberDenominator (fun i => v (some i))) u := by
    unfold fiberDenominator fiberQuadratic
    fun_prop
  have heq : (physicalFiberCoordinates a τ ∘ physicalFiberInverse a τ) =ᶠ[𝓝 u] id := by
    filter_upwards [hNcont.eventually_ne hN, hDcont.eventually_ne hD] with v hvN hvD
    exact physicalCoordinates_right_inverse a τ v ha hvN hvD
  have hchain := hf.hasFDerivAt.comp u hg.hasFDerivAt
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  rw [hchain.fderiv, fderiv_id] at hd
  have hdet := congrArg (fun L : (Option (Fin d) → ℂ) →L[ℝ] (Option (Fin d) → ℂ) => L.det) hd
  change (LinearMap.comp
      (fderiv ℝ (physicalFiberCoordinates a τ) (physicalFiberInverse a τ u)).toLinearMap
      (fderiv ℝ (physicalFiberInverse a τ) u).toLinearMap).det = (LinearMap.id).det at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro hz
  change (fderiv ℝ (physicalFiberInverse a τ) u).toLinearMap.det = 0 at hz
  rw [hz, mul_zero] at hdet
  exact zero_ne_one hdet

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Parameters
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A fixed compact parameter ball for the physical fibers. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

theorem isCompact_fiberParameterBall (d : ℕ) : IsCompact (fiberParameterBall d) := by
  have hp : Continuous (fun u : Option (Fin d) → ℂ => ∑ i, ‖u i‖ ^ 2) := by fun_prop
  have hc : IsClosed (fiberParameterBall d) := isClosed_le hp continuous_const
  apply (isCompact_closedBall (0 : Option (Fin d) → ℂ) 1).of_isClosed_subset hc
  intro u hu
  simp only [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  exact fun i => (fiberParameterBall_coordinate hu i).trans (by norm_num)

theorem contDiffAt_physicalFiberInverse_joint {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberInverse a p.1 p.2) (τ, u) := by
  have hH : ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => inverseHeight a p.1 p.2) (τ, u) := by
    unfold inverseHeight fiberDenominator fiberQuadratic
    simp only [Complex.real_smul]
    fun_prop (disch := exact hD)
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => Real.sqrt 2 • inverseHeight a p.1 p.2 - p.1) (τ, u)
    exact (hH.const_smul (Real.sqrt 2)).sub contDiffAt_fst
  | some i =>
    change ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => p.2 (some i) * inverseHeight a p.1 p.2) (τ, u)
    exact (by fun_prop : ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => p.2 (some i)) (τ, u)).mul hH

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_Extension_Sum
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Variational

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

omit [NormedSpace ℝ E] in
theorem summable_discrete_translates (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hc : HasCompactSupport φ) (x : E) :
    Summable (fun z ↦ φ (x + L z)) := by
  have hf : (Function.support (fun z ↦ φ (x + L z))).Finite :=
    (OAI.Analysis.PDE.Variational.locallyFinite_discrete_translates L hL hc).point_finite x
  exact summable_of_hasFiniteSupport hf

theorem contDiff_smoothReciprocal : ContDiff ℝ ∞ smoothReciprocal := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have he : smoothReciprocal =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 0) := by
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)] with y hy
      simp [smoothReciprocal,Real.smoothTransition.zero_of_nonpos (show 2*y-1 ≤ 0 by linarith)]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.div
      contDiffAt_id ht)

theorem smoothReciprocal_mul {t : ℝ} (ht : 1 ≤ t) : smoothReciprocal t * t = 1 := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
  simp [smoothReciprocal,Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t-1 by linarith),ht0]

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Moore_OuterPencil
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The arbitrary-rank-one determinant segment and its exact energy integral. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion
open scoped MatrixOrder ComplexOrder

theorem mooreDet_outer_zero (n : ℕ) (v : Fin (n + 2) → Quaternion ℝ) :
    mooreDet (n + 2) (OAI.Analysis.Calculus.Quaternion.outer v) = 0 := by
  rw [← columnExtension_projector v (0 : Fin (n + 2)), mooreDet_congruence,
    mooreDet_coordinateProjector_zero, mul_zero]

theorem mooreDet_outer_pencil (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (v : Fin (n + 2) → Quaternion ℝ) (t s : ℝ) :
    mooreDet (n + 2) (t • A + s • OAI.Analysis.Calculus.Quaternion.outer v) =
      t ^ (n + 2) * mooreDet (n + 2) A +
      s * t ^ (n + 1) * mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) := by
  by_cases ht : t = 0
  · simp [ht, mooreDet_smul, mooreDet_outer_zero]
  · have hm : t • A + s • OAI.Analysis.Calculus.Quaternion.outer v = t • (A + (s / t) • OAI.Analysis.Calculus.Quaternion.outer v) := by
      rw [smul_add, smul_smul]
      congr 1
      rw [mul_div_cancel₀ s ht]
    rw [hm, mooreDet_smul, mooreDet_add_outer_differential]
    have hpow : t ^ (n + 2) = t ^ (n + 1) * t := pow_succ t (n + 1)
    rw [hpow]
    field_simp

theorem mooreDet_outer_segment (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (v : Fin (n + 2) → Quaternion ℝ) (t : ℝ) :
    mooreDet (n + 2) (t • A + (1 - t) • OAI.Analysis.Calculus.Quaternion.outer v) =
      t ^ (n + 2) * mooreDet (n + 2) A +
      (1 - t) * t ^ (n + 1) * mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) :=
  mooreDet_outer_pencil n A v t (1 - t)

theorem integral_mooreDet_outer_segment (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (v : Fin (n + 2) → Quaternion ℝ) :
    (∫ t in (0 : ℝ)..1, mooreDet (n + 2) (t • A + (1 - t) • OAI.Analysis.Calculus.Quaternion.outer v)) =
      mooreDet (n + 2) A / ((n : ℝ) + 3) +
      mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have hf : (fun t : ℝ ↦ mooreDet (n + 2) (t • A + (1 - t) • OAI.Analysis.Calculus.Quaternion.outer v)) =
      fun t ↦ t ^ ((n + 1) + 1) * mooreDet (n + 2) A +
        t ^ (n + 1) * (1 - t) * mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) := by
    funext t
    rw [mooreDet_outer_segment]
    ring
  rw [hf, OAI.Analysis.PDE.Energy.integral_segment]
  norm_num [Nat.cast_add, Nat.cast_one]
  congr 2 <;> ring

theorem mooreDifferential_outer_nonneg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ)
    (hA : (complexify A).PosSemidef) : 0 ≤ mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) :=
  mooreDifferential_nonneg_of_posSemidef A (OAI.Analysis.Calculus.Quaternion.outer v) hA (complexify_outer_posSemidef v)

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_WeakLaplacian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory InnerProductSpace Laplacian Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem continuous_laplacian_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdd : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hd.fderiv_right (by norm_num)
  exact (hdd.continuous.clm_apply continuous_const).clm_apply continuous_const

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem second_directional_eq_hessian {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v x : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v = (fderiv ℝ (fderiv ℝ f) x v) v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hd.differentiable (by norm_num) x) (differentiableAt_const v)]
  simp

theorem integral_second_directional_test {f η : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) (v : E) :
    (∫ x, f x * fderiv ℝ (fun y => fderiv ℝ η y v) x v) =
      ∫ x, η x * fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hdf : ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdη : ContDiff ℝ 1 (fun x => fderiv ℝ η x v) :=
    (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hddf : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v) :=
    (hdf.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
  have hddη : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ η y v) x v) :=
    (hdη.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
  have hsη := hs.fderiv_apply ℝ v
  have hssη := hsη.fderiv_apply ℝ v
  have hfirst := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E))
    ((hddf.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hdf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    ((hdf.continuous.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (fun x _ => hdf.differentiable (by norm_num) x)
    (fun x _ => hη.differentiable (by norm_num) x)
  have hsecond := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E))
    ((hdf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    ((hf.continuous.mul hddη).integrable_of_hasCompactSupport hssη.mul_left)
    ((hf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    (fun x _ => hf.differentiable (by norm_num) x)
    (fun x _ => hdη.differentiable (by norm_num) x)
  rw [hsecond, hfirst, neg_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  exact mul_comm _ _

theorem integral_laplacian_test {f η : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) :
    (∫ x, (Δ η) x * f x) = ∫ x, η x * (Δ f) x := by
  let v := stdOrthonormalBasis ℝ E
  have hformula (g : E → ℝ) (hg : ContDiff ℝ 2 g) (x : E) :
      Δ g x = ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (v i)) x (v i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g v]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      second_directional_eq_hessian hg]
  simp_rw [hformula η hη, hformula f hf, Finset.sum_mul, Finset.mul_sum]
  have hL (i) : Integrable (fun x =>
      fderiv ℝ (fun y => fderiv ℝ η y (v i)) x (v i) * f x) := by
    have hd : ContDiff ℝ 1 (fun y => fderiv ℝ η y (v i)) :=
      (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hdd : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ η y (v i)) x (v i)) :=
      (hd.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
    exact (hdd.mul hf.continuous).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ (v i)).fderiv_apply ℝ (v i)).mul_right
  have hR (i) : Integrable (fun x =>
      η x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) := by
    have hd : ContDiff ℝ 1 (fun y => fderiv ℝ f y (v i)) :=
      (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hdd : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
      (hd.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
    exact (hη.continuous.mul hdd).integrable_of_hasCompactSupport hs.mul_right
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i)]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_comm] using integral_second_directional_test hf hη hs (v i)

theorem nonpos_of_nonpositive_test_integrals {g : E → ℝ} (hg : Continuous g)
    {U : Set E} (hU : IsOpen U)
    (htest : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) → (∫ x, η x * g x) ≤ 0) :
    ∀ x ∈ U, g x ≤ 0 := by
  intro x hx
  by_contra! hpos
  have hnb : U ∩ {y | 0 < g y} ∈ nhds x :=
    inter_mem (hU.mem_nhds hx) ((isOpen_lt continuous_const hg).mem_nhds hpos)
  obtain ⟨η, hsU, hs, hη, hrange, hxη⟩ := exists_contDiff_tsupport_subset (n := ⊤) hnb
  have hηnonneg (y : E) : 0 ≤ η y := (hrange ⟨y, rfl⟩).1
  have hnonneg (y : E) : 0 ≤ η y * g y := by
    by_cases hy : η y = 0
    · simp [hy]
    · exact mul_nonneg (hηnonneg y) (hsU (subset_tsupport η hy)).2.le
  have hprod : Continuous (fun y => η y * g y) := hη.continuous.mul hg
  have hpositive : 0 < ∫ y, η y * g y :=
    hprod.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) hs.mul_right hnonneg
      (by simpa only [hxη, one_mul] using hpos.ne')
  exact (htest η hη hs (hsU.trans Set.inter_subset_left) hηnonneg).not_gt hpositive

/-- A weak upper Laplacian bound gives the classical upper bound, including
on an open subdomain when tests are required to be supported there. -/
theorem laplacian_le_of_weak_inequality {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {U : Set E} (hU : IsOpen U) {δ : ℝ}
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) →
      (∫ x, (Δ η) x * f x) ≤ δ * ∫ x, η x) :
    ∀ x ∈ U, Δ f x ≤ δ := by
  have hΔ := continuous_laplacian_of_contDiff_two hf
  have hnonpos : ∀ x ∈ U, Δ f x - δ ≤ 0 :=
    nonpos_of_nonpositive_test_integrals (g := fun x => Δ f x - δ)
      (hΔ.sub continuous_const) hU (by
    intro η hη hs hsU hn
    have hi₁ : Integrable (fun x => η x * Δ f x) :=
      (hη.continuous.mul hΔ).integrable_of_hasCompactSupport hs.mul_right
    have hi₂ : Integrable (fun x => η x * δ) :=
      (hη.continuous.mul continuous_const).integrable_of_hasCompactSupport hs.mul_right
    simp_rw [mul_sub]
    rw [integral_sub hi₁ hi₂, integral_mul_const,
      ← integral_laplacian_test hf (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hs]
    linarith [hweak η hη hs hsU hn])
  intro x hx
  exact sub_nonpos.mp (hnonpos x hx)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LocalLaplacian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory InnerProductSpace Laplacian Filter Set Metric
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A local C² function admits a globally C² representative on a smaller
neighborhood. No global regularity of the original function is required. -/
theorem exists_global_contDiff_two_eq_near {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) :
    ∃ F : E → ℝ, ∃ V : Set E, ContDiff ℝ 2 F ∧ IsOpen V ∧ x ∈ V ∧
      V ⊆ U ∧ EqOn F f V := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hs : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    intro y hy
    apply hball
    have hy' : dist y x ≤ r / 2 := hy
    exact lt_of_le_of_lt hy' (by linarith)
  refine ⟨fun y => b y * f y, ball x (r / 4), ?_, isOpen_ball, mem_ball_self (by positivity),
    ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport b
    · exact b.contDiffAt.mul ((hf y (hs hy)).contDiffAt (hU.mem_nhds (hs hy)))
    · apply (show ContDiffAt ℝ 2 (fun _ : E => (0 : ℝ)) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp only [hz, Pi.zero_apply, zero_mul]
  · intro y hy
    exact hball (lt_trans (show dist y x < r / 4 from hy) (by linarith))
  · intro y hy
    dsimp only
    rw [b.one_of_mem_closedBall (show dist y x ≤ b.rIn from
      (show dist y x < r / 4 from hy).le), one_mul]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The weak upper Laplacian estimate is classical on the open domain
where the energy is C². This version does not assume smoothness across
the boundary of that domain. -/
theorem laplacian_le_of_weak_inequality_on {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {δ : ℝ}
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) →
      (∫ x, (Δ η) x * f x) ≤ δ * ∫ x, η x) :
    ∀ x ∈ U, Δ f x ≤ δ := by
  intro x hx
  obtain ⟨F, V, hF, hV, hxV, hVU, heq⟩ := exists_global_contDiff_two_eq_near hU hf hx
  have hbound : ∀ y ∈ V, Δ F y ≤ δ := laplacian_le_of_weak_inequality hF hV (by
    intro η hη hs hsV hn
    have he : (∫ y, Δ η y * F y) = ∫ y, Δ η y * f y := by
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ V
      · rw [heq hy]
      · have hys : y ∉ tsupport η := fun h => hy (hsV h)
        have hz : Δ η y = 0 := by
          rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hys)).self_of_nhds]
          simp only [Pi.zero_def, laplacian_const, Pi.zero_apply]
        simp only [hz, zero_mul]
    rw [he]
    exact hweak η hη hs (hsV.trans hVU) hn)
  have he : F =ᶠ[𝓝 x] f := eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  simpa only [(laplacian_congr_nhds he).self_of_nhds] using hbound x hxV

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Supermean
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Filter InnerProductSpace Laplacian
open scoped ENNReal Topology

theorem hessian_linear_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => (L y) ^ 2)) x v) w = 2 * L v * L w := by
  simp_rw [pow_two]
  rw [OAI.Analysis.PDE.Dirichlet.hessian_mul L.contDiff L.contDiff]
  have hD : fderiv ℝ L = fun _ => L := funext fun y => L.fderiv
  rw [hD]
  have hDD : fderiv ℝ (fun _ : E => L) x = 0 := (hasFDerivAt_const L x).fderiv
  rw [hDD]
  simp only [zero_apply, mul_zero, zero_add]
  ring

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CorrectedEnergy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory InnerProductSpace Laplacian Set
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem laplacian_euclidean_coordinate_square (i : ι) (x : EuclideanSpace ℝ ι) :
    Δ (fun y : EuclideanSpace ℝ ι => (y i) ^ 2) x = 2 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun ι ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∑ j : ι, (fderiv ℝ (fderiv ℝ (fun y => (y i) ^ 2)) x
    ((EuclideanSpace.basisFun ι ℝ) j)) ((EuclideanSpace.basisFun ι ℝ) j)) = 2
  have hh (v w : EuclideanSpace ℝ ι) :
      (fderiv ℝ (fderiv ℝ (fun y => (y i) ^ 2)) x v) w = 2 * v i * w i :=
    hessian_linear_square (EuclideanSpace.proj i) x v w
  simp_rw [hh]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

omit [DecidableEq ι] in
theorem contDiff_coordinateCylinderCorrection (i j : ι) :
    ContDiff ℝ 2 (coordinateCylinderCorrection i j) := by
  unfold coordinateCylinderCorrection
  fun_prop

theorem laplacian_coordinateCylinderCorrection (i j : ι) (z : EuclideanSpace ℝ ι) :
    Δ (coordinateCylinderCorrection i j) z = -4 := by
  have h₁ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => 16 - (y i) ^ 2) z := by fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => (y j) ^ 2) z := by fun_prop
  have hi : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => (y i) ^ 2) z := by fun_prop
  have hc : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ ι => (16 : ℝ)) z := contDiffAt_const
  change (Laplacian.laplacian ((fun y : EuclideanSpace ℝ ι => 16 - (y i) ^ 2) -
    (fun y : EuclideanSpace ℝ ι => (y j) ^ 2)) : EuclideanSpace ℝ ι → ℝ) z = -4
  rw [h₁.laplacian_sub h₂]
  have he := hc.laplacian_sub hi
  simp only [Pi.sub_def] at he
  rw [he, laplacian_const, laplacian_euclidean_coordinate_square,
    laplacian_euclidean_coordinate_square]
  norm_num

/-- The source's quadratic correction converts a weak upper Laplacian
bound for the energy into a nonnegative classical superharmonic function.
The index type includes the energy construction's `Fin 1 × Fin 3` time block. -/
theorem corrected_energy_of_weak_bound (i j : ι)
    {F : EuclideanSpace ℝ ι → ℝ} {U : Set (EuclideanSpace ℝ ι)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {δ : ℝ} (hδ : 0 ≤ δ)
    (hweak : ∀ η : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) →
      (∫ x, Δ η x * F x) ≤ δ * ∫ x, η x)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ U) (hnonneg : 0 ≤ F z)
    (hrad : (z i) ^ 2 + (z j) ^ 2 ≤ 16) :
    0 ≤ F z + (δ / 4) * coordinateCylinderCorrection i j z ∧
      Δ (fun y => F y + (δ / 4) * coordinateCylinderCorrection i j y) z ≤ 0 := by
  have hFz := (hF z hz).contDiffAt (hU.mem_nhds hz)
  have hΔ := laplacian_le_of_weak_inequality_on hU hF hweak z hz
  constructor
  · exact add_nonneg hnonneg (mul_nonneg (by positivity)
      (by dsimp [coordinateCylinderCorrection] <;> linarith))
  · have hC := (contDiff_coordinateCylinderCorrection i j).contDiffAt (x := z)
    have he := hFz.laplacian_add (hC.const_smul (δ / 4))
    simp only [Pi.add_def] at he
    change Δ (fun y => F y + (δ / 4) • coordinateCylinderCorrection i j y) z ≤ 0
    rw [he]
    have hs := laplacian_smul (δ / 4) hC
    simp only [Pi.smul_def] at hs
    rw [hs, laplacian_coordinateCylinderCorrection, smul_eq_mul]
    linarith

end OAI.Analysis.PDE.Concentration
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

theorem realCoefficients_quadratic {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (ξ : Fin n × Fin s → ℝ) :
    (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * (ξ p * ξ q)) =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm A (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ)).re := by
  let H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ := fun p q ↦ ξ p * ξ q
  have hH : H.IsSymm := by
    apply Matrix.ext
    intro p q
    exact mul_comm _ _
  have he := realTrace_hessianMap A e H hH
  rw [show OAI.Analysis.Calculus.Quaternion.hessianMap e H = OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ) from OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne e ξ,
    OAI.LinearAlgebra.Moore.realTrace_mul_outer] at he
  exact he.symm

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenOperator
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Green's identity for actual divergence-free real second-order operators. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open _root_.MeasureTheory Measure

section Differential
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

theorem contDiff_realFlux (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v) (i : I) :
    ContDiff ℝ 1 (realFlux d K v i) := by
  apply ContDiff.sum
  intro j _
  exact (hK i j).mul ((hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

theorem fderiv_realFlux (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v) (i : I) (x a : E) :
    fderiv ℝ (realFlux d K v i) x a =
      ∑ j, (fderiv ℝ (K i j) x a * fderiv ℝ v x (d j) +
        K i j x * fderiv ℝ (fderiv ℝ v) x a (d j)) := by
  have hV (j : I) : ContDiff ℝ 1 (fun y ↦ fderiv ℝ v y (d j)) :=
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  unfold realFlux
  rw [fderiv_fun_sum (fun j _ ↦ ((hK i j).mul (hV j)).differentiable (by norm_num) x)]
  simp only [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul ((hK i j).differentiable (by norm_num) x)
    ((hV j).differentiable (by norm_num) x)]
  simp only [_root_.add_apply, _root_.smul_apply,
    smul_eq_mul, directional_twice hv]
  ring

theorem realFlux_divergence (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (d i) = 0) (x : E) :
    (∑ i, fderiv ℝ (realFlux d K v i) x (d i)) =
      ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
  simp_rw [fderiv_realFlux d K hK hv, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ fderiv ℝ (K i j) x (d i) * fderiv ℝ v x (d j))]
  simp only [← Finset.sum_mul, hdiv, zero_mul, Finset.sum_const_zero, zero_add]

end Differential

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenCofactor
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.PDE_Energy_Comparison
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The determinant-segment energy comparison, with the cofactor estimate
derived from actual zero-boundary integration by parts. -/

noncomputable section
namespace OAI.Analysis.PDE.Energy

open Matrix Set _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Green
open scoped MatrixOrder ComplexOrder

section HessianContinuity
open scoped Matrix.Norms.Elementwise

theorem continuous_quaternionHessian_three {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    Continuous (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) :=
  (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ).continuous

end HessianContinuity

theorem continuous_mass_integrand {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) (hu : Continuous u) :
    Continuous (fun x ↦ (-u x) * OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
  hu.neg.mul ((OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp (continuous_quaternionHessian_three e hψ))

theorem continuous_background_integrand {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    Continuous (fun x ↦ (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have hAc : Continuous (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y)) :=
    continuous_quaternionHessian_three e (hB.add hu)
  have hDc : Continuous (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B) :=
    continuous_quaternionHessian_three e hB
  have hpair : Continuous (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s ↦
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x, OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) :=
    hAc.prodMk hDc
  have hd : Continuous (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s ↦ OAI.LinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
    simpa only using! (OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).comp hpair
  exact hu.continuous.neg.mul hd

theorem hessian_sum {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x + OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x := by
  simpa only [one_smul] using OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu 1 x

theorem hessian_segment {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + t • u y) x =
      t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x +
        (1 - t) • OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x := by
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu, hessian_sum e hB hu]
  module

/-- The matrix pencil in the definition is exactly the Hessian of the
potential segment used in the paper. -/
theorem determinantSegmentEnergy_eq_potential_integral {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u) :
    determinantSegmentEnergy e S B u =
      ∫ x in S, u x * ∫ t in (0 : ℝ)..1,
        OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + t • u y) x) := by
  simp_rw [hessian_segment e hB hu]
  rfl

theorem determinant_segment_energy_formula {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s)} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hrank : ∀ x ∈ S, ∃ w : Fin (n + 2) → Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w) :
    determinantSegmentEnergy e S B u =
      -(determinantMass e S (fun y ↦ B y + u y) u / ((n : ℝ) + 3) +
        cofactorBackgroundMass e S B u / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
  let A := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y)
  let D := OAI.Analysis.PDE.Dirichlet.quaternionHessian e B
  have hXi := continuous_integrableOn_bounded hb (continuous_mass_integrand e (hB.add hu) hu.continuous)
  have hYi := continuous_integrableOn_bounded hb (continuous_background_integrand e hB hu)
  have he : determinantSegmentEnergy e S B u =
      ∫ x in S, -(((-u x) * OAI.LinearAlgebra.Moore.mooreDet (n + 2) (A x)) / ((n : ℝ) + 3) +
        ((-u x) * OAI.LinearAlgebra.Moore.mooreDifferential (n + 2) (A x) (D x)) /
          (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
    apply setIntegral_congr_fun hS
    intro x hx
    dsimp only
    obtain ⟨w,hw⟩ := hrank x hx
    change u x * (∫ t in (0 : ℝ)..1, OAI.LinearAlgebra.Moore.mooreDet (n + 2) (t • A x + (1-t) • D x)) = _
    have hw' : D x = OAI.Analysis.Calculus.Quaternion.outer w := hw
    rw [hw', OAI.LinearAlgebra.Moore.integral_mooreDet_outer_segment]
    ring
  rw [he, integral_neg, integral_add (hXi.div_const _) (hYi.div_const _),
    integral_div, integral_div]
  rfl

theorem determinantMass_of_equation {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : MeasurableSet S)
    (ψ u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (lam : ℝ)
    (heq : ∀ x ∈ S, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) = lam * μ x) :
    determinantMass e S ψ u = lam * ∫ x in S, (-u x) * μ x := by
  rw [determinantMass, ← integral_const_mul]
  apply setIntegral_congr_fun hS
  intro x hx
  dsimp only
  rw [heq x hx]
  ring

theorem scaled_energy_comparison {a X R lam : ℝ} (hlam : 0 < lam)
    (h : a * (lam * X) ≤ lam * X + R ∧ lam * X + R ≤ lam * X) :
    a * X ≤ X + R / lam ∧ X + R / lam ≤ X := by
  have he : lam * (R / lam) = R := by field_simp
  constructor
  · apply (mul_le_mul_iff_left₀ hlam).mp
    nlinarith [h.1]
  · apply (mul_le_mul_iff_left₀ hlam).mp
    nlinarith [h.2]

end OAI.Analysis.PDE.Energy
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Estimates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

end OAI.Analysis.PDE.Dirichlet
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
-- module Solutions.OAIQ538LS.PDE_Green_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth defining-function cutoffs, including a uniformly bounded scaled
normal derivative. These are used for tangential-flux integration by parts. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem eventually_cutoff_argument_gt_one {r : ℝ} (hr : r < 0) :
    ∀ᶠ k : ℕ in atTop, 1 < -((k : ℝ) + 1) * r := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (-r))
  have hn : 1 < (N : ℝ) * (-r) := (div_lt_iff₀ (neg_pos.mpr hr)).mp hN
  filter_upwards [eventually_ge_atTop N] with k hk
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (neg_nonneg.mpr hr.le)
  nlinarith

theorem boundaryCutoff_tendsto {r : ℝ} (hr : r < 0) :
    Tendsto (boundaryCutoff r) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cutoff_argument_gt_one hr] with k hk
  exact (Real.smoothTransition.one_of_one_le hk.le).symm

theorem transitionSlope_cutoff_tendsto (r : ℝ) :
    Tendsto (fun k : ℕ ↦ transitionSlope (-((k : ℝ) + 1) * r)) atTop (𝓝 0) := by
  by_cases hr : r < 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cutoff_argument_gt_one hr] with k hk
    exact (transitionSlope_zero_right hk).symm
  · have hz (k : ℕ) : transitionSlope (-((k : ℝ) + 1) * r) = 0 := by
      apply transitionSlope_zero_nonpos
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (le_of_not_gt hr)
    simp only [hz]
    exact tendsto_const_nhds

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_CutoffIntegral
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Dominated-convergence statements for the defining-function cutoffs. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {S : Set E}

theorem integral_transitionSlope_tendsto_zero {r b : E → ℝ}
    (hr : Continuous r) (hbi : IntegrableOn b S μ) :
    Tendsto (fun k : ℕ ↦ ∫ x in S, transitionSlope (-((k : ℝ) + 1) * r x) * b x ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨C,hC0,hC⟩ := exists_transitionSlope_bound
  have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict S)
    (F := fun k x ↦ transitionSlope (-((k : ℝ) + 1) * r x) * b x)
    (f := fun _ ↦ (0 : ℝ)) (fun x ↦ C * ‖b x‖) ?_ ?_ ?_ ?_
  · simpa only [integral_zero] using h
  · intro k
    exact (continuous_transitionSlope.comp (continuous_const.mul hr)).aestronglyMeasurable.mul
      hbi.aestronglyMeasurable
  · exact hbi.norm.const_mul C
  · intro k
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg (b x))
  · apply Filter.Eventually.of_forall
    intro x
    simpa only [zero_mul] using (transitionSlope_cutoff_tendsto (r x)).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ b x) atTop (𝓝 (b x)))

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_RegularBoundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Regular level sets give the normal quotient bound needed by cutoff Green. -/

noncomputable section
open Set Filter _root_.MeasureTheory Measure
open scoped Topology NNReal

namespace OAI.Analysis.PDE.Green

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A function vanishing on a regular level set is bounded locally by the defining
function. The chart and its Lipschitz bound come from the inverse function theorem. -/
theorem implicit_zero_local_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (φ : ImplicitFunctionData ℝ E ℝ G) {q : E → ℝ} {q' : E →L[ℝ] ℝ}
    (hq : HasStrictFDerivAt q q' φ.pt)
    (hz : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → q y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 φ.pt,
      ‖q y‖ ≤ C * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
  have hG := φ.hasStrictFDerivAt.to_localInverse
  rw [HasStrictFDerivAt.localInverse_def] at hG
  change HasStrictFDerivAt φ.implicitFunction.uncurry _ _ at hG
  obtain ⟨K, U, hU, hKU⟩ := hG.exists_lipschitzOnWith
  obtain ⟨L, V, hV, hLV⟩ := hq.exists_lipschitzOnWith
  let R : E → E := fun y => φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun y)
  have hbase : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt :=
    φ.implicitFunction_apply_image.self_of_nhds
  have hfix : Tendsto (fun y => (φ.leftFun φ.pt, φ.rightFun y)) (𝓝 φ.pt)
      (𝓝 (φ.prodFun φ.pt)) :=
    continuousAt_const.prodMk φ.hasStrictFDerivAt_rightFun.continuousAt
  have hR : Tendsto R (𝓝 φ.pt) (𝓝 φ.pt) := by
    simpa only [R, Function.comp_def, Function.uncurry_apply_pair, ImplicitFunctionData.prodFun_apply, hbase]
      using hG.continuousAt.tendsto.comp hfix
  refine ⟨(L : ℝ) * K, by positivity, ?_⟩
  filter_upwards [hV, hR hV, φ.hasStrictFDerivAt.continuousAt.tendsto hU,
    hfix hU, φ.implicitFunction_apply_image,
    φ.leftFun_implicitFunction_eq_leftFun, hR hz] with y hy hRy hUy hUfy hIy hrY hzY
  have hqR : q (R y) = 0 := hzY hrY
  have hdist : dist y (R y) ≤ (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
    calc
      dist y (R y) = dist (φ.implicitFunction.uncurry (φ.prodFun y))
          (φ.implicitFunction.uncurry (φ.leftFun φ.pt, φ.rightFun y)) := by
            simpa only [Function.uncurry_apply_pair, ImplicitFunctionData.prodFun_apply, R] using
              congrArg (fun z => dist z (R y)) hIy.symm
      _ ≤ (K : ℝ) * dist (φ.prodFun y) (φ.leftFun φ.pt, φ.rightFun y) :=
        hKU.dist_le_mul _ hUy _ hUfy
      _ = (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
        simp [ImplicitFunctionData.prodFun_apply, dist_eq_norm]
  calc
    ‖q y‖ = dist (q y) (q (R y)) := by rw [hqR, dist_zero_right]
    _ ≤ (L : ℝ) * dist y (R y) := hLV.dist_le_mul _ hy _ hRy
    _ ≤ (L : ℝ) * ((K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖) :=
      mul_le_mul_of_nonneg_left hdist L.coe_nonneg
    _ = _ := by ring

/-- The local quotient estimate expressed without chart data. -/
theorem regular_zero_local_bound {r q : E → ℝ} {x : E}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : fderiv ℝ r x ≠ 0) (hrx : r x = 0)
    (hz : ∀ y, r y = 0 → q y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖ := by
  let r' := fderiv ℝ r x
  let hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top r' hrne
  let φ := (hr.hasStrictFDerivAt (by norm_num) (x := x)).implicitFunctionDataOfComplemented
    r r' hsurj r'.ker_closedComplemented_of_finiteDimensional_range
  have hzero : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → q y = 0 := by
    apply Filter.Eventually.of_forall
    intro y hy
    apply hz y
    change r y = r x at hy
    exact hy.trans hrx
  simpa only [φ, HasStrictFDerivAt.implicitFunctionDataOfComplemented, hrx, sub_zero]
    using implicit_zero_local_bound φ (hq.hasStrictFDerivAt (by norm_num)) hzero

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Away from the zero set a continuous quotient is locally bounded. -/
theorem nonzero_local_bound {r q : E → ℝ} {x : E}
    (hr : Continuous r) (hq : Continuous q) (hrx : r x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖ := by
  let C := ‖q x / r x‖ + 1
  have hc : ContinuousAt (fun y => ‖q y / r y‖) x :=
    ((hq.continuousAt).div hr.continuousAt hrx).norm
  have he : ∀ᶠ y in 𝓝 x, ‖q y / r y‖ < C :=
    hc.eventually (gt_mem_nhds (by dsimp [C] <;> linarith))
  have hn : ∀ᶠ y in 𝓝 x, r y ≠ 0 := hr.continuousAt.eventually_ne hrx
  refine ⟨C, by dsimp [C] <;> positivity, ?_⟩
  filter_upwards [he, hn] with y hy hyn
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hyn)] at hy
  exact hy.le

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Compactness upgrades pointwise local domination to a uniform estimate. -/
theorem compact_local_bound {K : Set E} (hK : IsCompact K) {q r : E → ℝ}
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ C * ‖r y‖ := by
  classical
  choose C hC hloc using hlocal
  let U (x : E) (hx : x ∈ K) : Set E := {y | ‖q y‖ ≤ C x hx * ‖r y‖}
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hloc
  refine ⟨∑ x ∈ t, C x x.property, Finset.sum_nonneg (fun x _ => hC x x.property), ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
  have hle : C x x.property ≤ ∑ z ∈ t, C z z.property :=
    Finset.single_le_sum (f := fun z : K => C z z.property)
      (fun z _ => hC z z.property) hx
  exact hxy.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Uniform normal quotient bound on a compact set from actual regularity. -/
theorem regular_zero_compact_bound {K : Set E} (hK : IsCompact K) {r q : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : ∀ x ∈ K, r x = 0 → fderiv ℝ r x ≠ 0)
    (hz : ∀ y, r y = 0 → q y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ C * ‖r y‖ := by
  apply compact_local_bound hK
  intro x hx
  by_cases hrx : r x = 0
  · exact regular_zero_local_bound hr hq (hrne x hx hrx) hrx hz
  · exact nonzero_local_bound hr.continuous hq.continuous hrx

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_BoxGreen
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Green identities on a periodic cell: opposite faces cancel before the
defining-function cutoff is removed. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem integral_boundaryCutoff_inter_tendsto
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {K : Set E} {r f : E → ℝ}
    (hr : Continuous r) (hf : Continuous f) (hfi : IntegrableOn f K μ) :
    Tendsto (fun k : ℕ => ∫ x in K, boundaryCutoff (r x) k * f x ∂μ) atTop
      (𝓝 (∫ x in K ∩ {x | r x < 0}, f x ∂μ)) := by
  have hN : MeasurableSet {x | r x < 0} := (isOpen_lt hr continuous_const).measurableSet
  have ht : Tendsto (fun k : ℕ => ∫ x in K, boundaryCutoff (r x) k * f x ∂μ) atTop
      (𝓝 (∫ x in K, {x | r x < 0}.indicator f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    · intro k
      exact ((Real.smoothTransition.continuous.comp (continuous_const.mul hr)).mul hf).aestronglyMeasurable
    · exact hfi.norm
    · intro k
      apply Filter.Eventually.of_forall
      intro x
      rw [norm_mul]
      have hc : ‖boundaryCutoff (r x) k‖ ≤ 1 := by
        unfold boundaryCutoff
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg (f x))
    · apply Filter.Eventually.of_forall
      intro x
      by_cases hx : r x < 0
      · rw [Set.indicator_of_mem (show x ∈ {x | r x < 0} from hx)]
        simpa only [one_mul] using (boundaryCutoff_tendsto hx).mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))
      · rw [Set.indicator_of_notMem (show x ∉ {x | r x < 0} from hx)]
        simpa only [boundaryCutoff_zero (le_of_not_gt hx), zero_mul]
          using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  simpa only [integral_indicator hN, Measure.restrict_restrict hN, Set.inter_comm] using ht

/-- A periodic cell may have matching opposite faces, faces outside the
sublevel, or zero flux on both faces. Its actual tangential divergence integrates
to zero without any boundedness assumption on the full sublevel set. -/
theorem integral_divergence_cell_sublevel_zero {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x = 0)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (r (i.insertNth (b i) y) = r (i.insertNth (a i) y) ∧
        F i (i.insertNth (b i) y) = F i (i.insertNth (a i) y)) ∨
      (0 ≤ r (i.insertNth (b i) y) ∧ 0 ≤ r (i.insertNth (a i) y)) ∨
      (F i (i.insertNth (b i) y) = 0 ∧ F i (i.insertNth (a i) y) = 0)) :
    (∫ x in Icc a b ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let β := fun x => q x / r x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  obtain ⟨C, hC0, hC⟩ := regular_zero_compact_bound isCompact_Icc
    (hr.of_le (by norm_num)) hq hrne hzero
  have hβ : IntegrableOn β (Icc a b) := by
    change Integrable (q / r) (volume.restrict (Icc a b))
    apply (show IntegrableOn (fun _ : Fin (m + 1) → ℝ => C) (Icc a b) volume from
      continuous_const.integrableOn_Icc).mono'
      (hq.continuous.measurable.div hr.continuous.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    change ‖q x / r x‖ ≤ C
    by_cases hrx : r x = 0
    · simpa [hrx] using hC0
    · rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hrx)).mpr (hC x hx)
  have hfactor (x) : q x = r x * β x := by
    dsimp [β]
    by_cases hx : r x = 0
    · simpa only [hx, zero_mul] using hzero x hx
    · field_simp
  have hdc : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have hpath (k : ℕ) : (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) =
      -(∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * β x) := by
    have hg := integral_product_divergence_box a b hab F hF
      (contDiff_boundaryCutoff (hr.of_le (by norm_num)) k) (by
        intro i y hy
        rcases hface i y hy with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
        · rw [h1,h2]
        · rw [boundaryCutoff_zero h1, boundaryCutoff_zero h2]
          simp
        · rw [h1,h2]
          simp)
    have hflux (x : Fin (m + 1) → ℝ) :
        (∑ i, fderiv ℝ (fun y => boundaryCutoff (r y) k) x (Pi.single i 1) * F i x) =
          transitionSlope (-((k : ℝ) + 1) * r x) * β x := by
      simp_rw [fderiv_boundaryCutoff (hr.of_le (by norm_num))]
      calc
        _ = (-((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r x)) * q x := by
          dsimp [q]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hfactor]; unfold transitionSlope; ring
    simpa only [hflux] using hg
  have ht := integral_boundaryCutoff_inter_tendsto (μ := volume) (K := Icc a b)
    hr.continuous hdc hdc.integrableOn_Icc
  have hz := (integral_transitionSlope_tendsto_zero hr.continuous hβ).neg
  have hz' : Tendsto (fun k : ℕ => ∫ x in Icc a b, boundaryCutoff (r x) k * divF x)
      atTop (𝓝 0) := by
    simpa only [hpath, neg_zero] using hz
  exact tendsto_nhds_unique ht hz'

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_SecondGreen
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The second Green identity when the normal quadratic coefficient vanishes. -/

noncomputable section
open Set Filter _root_.MeasureTheory Measure
open scoped Topology

namespace OAI.Analysis.PDE.Green

section Differential
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

theorem weightedFlux_divergence (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x : E) :
    (∑ i, fderiv ℝ (fun y => u y * F i y) x (d i)) =
      (∑ i, fderiv ℝ u x (d i) * F i x) + u x * (∑ i, fderiv ℝ (F i) x (d i)) := by
  simp_rw [fderiv_fun_mul (hu.differentiable (by norm_num) x)
    ((hF _).differentiable (by norm_num) x), _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end Differential

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_CellGreen
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The periodic-cell divergence and Green identities in volume-preserving coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem fderiv_comp_linear_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} (hf : ContDiff ℝ 1 f) (x v : E) :
    fderiv ℝ (fun y => f (L y)) x v = fderiv ℝ f (L x) (L v) := by
  simpa [Function.comp_def] using congrArg (fun Q : E →L[ℝ] ℝ => Q v)
    (fderiv_comp x (hf.differentiable (by norm_num) (L x)) L.differentiableAt)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_EuclideanCell
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Periodic cells in Euclidean spaces with an arbitrary finite coordinate index. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem euclideanCoordinates_symm_single {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (i : Fin (m + 1)) :
    (euclideanCoordinates c).symm (Pi.single i 1) = EuclideanSpace.single (c.symm i) 1 := by
  ext j
  change ((Pi.single i (1 : ℝ)) : Fin (m + 1) → ℝ) (c j) =
    ((Pi.single (c.symm i) (1 : ℝ)) : ι → ℝ) j
  by_cases hj : j = c.symm i
  · subst j
    simp
  · have hcj : c j ≠ i := by
      intro hh
      apply hj
      exact c.injective (hh.trans (c.apply_symm_apply i).symm)
    simp [hj, hcj]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_PencilBoundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The common fiber/background null direction cancels every pencil's normal cofactor. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Green

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise

theorem quaternionHessian_add_mul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x + t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x := by
  simpa only [smul_eq_mul] using OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu t x

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_FiberIntegral
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Moving-fiber integration of the determinant energy. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

theorem continuous_spatialPencilEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    Continuous (spatialPencilEnergyDensity e B u) := by
  have hBH := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB
  have huH := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu
  have hmat : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1) :=
    (hBH.comp continuous_fst).add (continuous_snd.smul (huH.comp continuous_fst))
  have hsub : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
        Fin.succ Fin.succ) := by
    exact continuous_pi (fun i => continuous_pi (fun j =>
      (continuous_apply j.succ).comp ((continuous_apply i.succ).comp hmat)))
  have hdet : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
        Fin.succ Fin.succ)) := by
    simpa only using! (OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp hsub
  have hp : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + p.2 * u y) p.1).submatrix
        Fin.succ Fin.succ)) := by
    simpa only [quaternionHessian_add_mul e (hB.of_le (by norm_num))
      (hu.of_le (by norm_num))] using hdet
  exact hu.continuous.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hp 0 1)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ParametricIntegral
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth parameter dependence of a compact integral over a fixed domain.
The integrand need only be smooth on an open neighborhood of the parameterized
compact set, which is essential for the rational physical fiber coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped ContDiff Topology

universe u v
variable {E A F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]

omit [CompleteSpace F] in
theorem hasFDerivAt_compact_parametric_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (f : E × A → F)
    (hf : ContDiffOn ℝ ∞ f Ω) (s : α → A) (hs : Continuous s)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t, f (y, s t) ∂μ)
      (∫ t, partialFirstDerivative f (x, s t) ∂μ) x := by
  have hmap : Continuous (fun p : E × α => (p.1, s p.2)) :=
    continuous_fst.prodMk (hs.comp continuous_snd)
  have hmaps : Set.MapsTo (fun p : E × α => (p.1, s p.2)) (U ×ˢ Set.univ) Ω :=
    fun p hp => hdom p.1 hp.1 p.2
  have hcont : ContinuousOn (fun p : E × α => f (p.1, s p.2)) (U ×ˢ Set.univ) :=
    hf.continuousOn.comp hmap.continuousOn hmaps
  have hdcont : ContinuousOn (fun p : E × α =>
      fderiv ℝ (fun y => f (y, s p.2)) p.1) (U ×ˢ Set.univ) := by
    apply ((contDiffOn_partialFirstDerivative hΩ hf).continuousOn.comp
      hmap.continuousOn hmaps).congr
    intro p hp
    exact (hasFDerivAt_first_section hΩ hf p.1 (s p.2) (hdom p.1 hp.1 p.2)).fderiv
  have h := OAI.Analysis.Calculus.Quaternion.hasFDerivAt_integral_compact hU (fun y t => f (y, s t)) hx hcont hdcont
    (fun y hy t => (hasFDerivAt_first_section hΩ hf y (s t) (hdom y hy t)).differentiableAt)
    (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => f (y, s t)) x) =
      (fun t => partialFirstDerivative f (x, s t)) := funext fun t =>
    (hasFDerivAt_first_section hΩ hf x (s t) (hdom x hx t)).fderiv
  rw [he] at h
  exact h

theorem contDiffOn_compact_parametric_integral_nat (n : ℕ)
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (s : α → A) (hs : Continuous s) (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ n (fun y => ∫ t, f (y, s t) ∂μ) U := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, f (y, s t) ∂μ) U := fun x hx =>
      (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).differentiableAt.differentiableWithinAt
    have hid := ih (partialFirstDerivative f) (contDiffOn_partialFirstDerivative hΩ hf)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).fderiv

theorem contDiffOn_compact_parametric_integral
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (s : α → A) (hs : Continuous s) (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, f (y, s t) ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_compact_parametric_integral_nat n hU hΩ f hf s hs hdom

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ParametricSet
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth set integrals over a measurable subset of a fixed compact set.
No null-boundary assumption or artificial extension across the compact set is
required: its interior measure is pulled back to the compact subtype. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory
open scoped ContDiff Topology

universe u
variable {E A F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem contDiffOn_compact_setIntegral (μ : Measure A) {K S : Set A}
    (hK : IsCompact K) (_ : MeasurableSet S) (hSK : S ⊆ K) (hμK : μ K < ⊤)
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (hdom : ∀ x ∈ U, ∀ t ∈ K, (x, t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in S, f (x, t) ∂μ) U := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (μ.restrict S) := ⟨by
    simpa only [Measure.restrict_apply_univ] using (measure_mono hSK).trans_lt hμK⟩
  let ν : Measure K := (μ.restrict S).comap Subtype.val
  have hh := contDiffOn_compact_parametric_integral (μ := ν) hU hΩ f hf
    (fun t : K => (t : A)) continuous_subtype_val (fun x hx t => hdom x hx t t.property)
  have he : (fun x => ∫ t : K, f (x, (t : A)) ∂ν) =
      (fun x => ∫ t in S, f (x, t) ∂μ) := by
    funext x
    have h := integral_subtype_comap (μ := μ.restrict S) hK.isClosed.measurableSet
      (fun t : A => f (x, t))
    simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet,
      inter_eq_right.mpr hSK] using! h
  rw [he] at hh
  exact hh

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_DensitySmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the actual determinant-pencil and combined current energy
densities, obtained by differentiating the compact pencil integral. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_quaternionHessian_infty {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := ∞) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).fderiv_right (m := ∞) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hH : ContDiff ℝ ∞ (OAI.Analysis.PDE.Dirichlet.realHessian ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (OAI.Analysis.Calculus.Quaternion.hessianCLM e).contDiff.comp hH

theorem contDiff_spatialPencilEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (spatialPencilEnergyDensity e B u) := by
  have hBH := contDiff_quaternionHessian_infty e hB
  have huH := contDiff_quaternionHessian_infty e hu
  have hmat : ContDiff ℝ ∞ (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1) :=
    (hBH.comp contDiff_fst).add (contDiff_snd.smul (huH.comp contDiff_fst))
  have hsub : ContDiff ℝ ∞ (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
        Fin.succ Fin.succ) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact (contDiff_apply_apply ℝ (Quaternion ℝ) i.succ j.succ).comp hmat
  let f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ → ℝ := fun p =>
    OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
      Fin.succ Fin.succ)
  have hf : ContDiff ℝ ∞ f := by
    simpa only [f] using! (OAI.LinearAlgebra.Moore.contDiff_mooreDet n ∞).comp hsub
  have hI : ContDiff ℝ ∞ (fun x => ∫ t in Ioc (0 : ℝ) 1, f (x, t)) := by
    apply contDiffOn_univ.mp
    exact contDiffOn_compact_setIntegral volume isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self isCompact_Icc.measure_lt_top isOpen_univ isOpen_univ
      f hf.contDiffOn (by intros; trivial)
  have he : spatialPencilEnergyDensity e B u =
      (fun x => u x * ∫ t in Ioc (0 : ℝ) 1, f (x, t)) := by
    funext x
    simp only [spatialPencilEnergyDensity, f,
      quaternionHessian_add_mul e (hB.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hu.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  rw [he]
  exact hu.mul hI

theorem contDiff_quaternion_real (k : ℕ∞ω) :
    ContDiff ℝ k (fun q : Quaternion ℝ => q.re) := by
  let L : Quaternion ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff

theorem contDiff_combinedEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (combinedEnergyDensity e lam A B u) := by
  have hmass : ContDiff ℝ ∞ (fun x => (A x 0 0).re) :=
    (contDiff_quaternion_real ∞).comp ((contDiff_apply_apply ℝ (Quaternion ℝ) 0 0).comp hA)
  exact (hu.neg.mul hmass).add (contDiff_const.mul (contDiff_spatialPencilEnergyDensity e hB hu))

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Change
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact change of variables from the moving physical fiber to a fixed ball. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current

theorem isOpen_openFiberParameterBall (d : ℕ) : IsOpen (openFiberParameterBall d) :=
  isOpen_lt (by fun_prop) continuous_const

theorem openFiberParameterBall_subset (d : ℕ) :
    openFiberParameterBall d ⊆ OAI.Analysis.Calculus.Current.fiberParameterBall d := by
  intro u hu
  change (∑ i, ‖u i‖ ^ 2) ≤ (1 / 100 : ℝ)
  exact (show (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ) from hu).le

theorem physicalFiberInverse_injOn_parameter_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    InjOn (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) (OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
  intro u hu v hv huv
  have hu' := OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse a τ u ha.ne'
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)
  have hv' := OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse a τ v ha.ne'
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hv) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hv)
  rw [← hu', ← hv', huv]

theorem physicalFiberInverse_image_open_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' openFiberParameterBall d =
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} := by
  ext q
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' := openFiberParameterBall_subset d hu
    rw [Set.mem_ofPred_eq, OAI.Analysis.Calculus.Current.physical_inverse_defining a τ u ha.ne'
      (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu') (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu')]
    change (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ) at hu
    linarith
  · intro hq
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1 from hq.le.trans (by norm_num))
    refine ⟨OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q, ?_,
      OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ q ha.ne' hreg.1 hreg.2⟩
    change (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) < (1 / 100 : ℝ)
    have hh := physical_defining_coordinates a τ q
    change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 at hq
    linarith

theorem physicalFiberInverse_image_closed_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' OAI.Analysis.Calculus.Current.fiberParameterBall d =
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0} := by
  ext q
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Set.mem_ofPred_eq, OAI.Analysis.Calculus.Current.physical_inverse_defining a τ u ha.ne'
      (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)]
    change (∑ i, ‖u i‖ ^ 2) ≤ (1 / 100 : ℝ) at hu
    linarith
  · intro hq
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1 from hq.trans (by norm_num))
    refine ⟨OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q, ?_,
      OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ q ha.ne' hreg.1 hreg.2⟩
    change (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) ≤ (1 / 100 : ℝ)
    have hh := physical_defining_coordinates a τ q
    change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 at hq
    linarith

theorem physical_fiber_integral_change {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (f : (Option (Fin d) → ℂ) → ℝ) :
    (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}, f q) =
      ∫ u in openFiberParameterBall d,
        |OAI.Analysis.Calculus.Current.physicalInverseJacobian a τ u| * f (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u) := by
  rw [← physicalFiberInverse_image_open_ball a τ ha ht]
  have hd : ∀ u ∈ openFiberParameterBall d,
      HasFDerivWithinAt (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ)
        (fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) u) (openFiberParameterBall d) u := by
    intro u hu
    have hh := (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ u
      (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator (openFiberParameterBall_subset d hu))).restrict_scalars ℝ
    exact (hh.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  simpa only [OAI.Analysis.Calculus.Current.physicalInverseJacobian, smul_eq_mul] using
    (integral_image_eq_integral_abs_det_fderiv_smul volume
      (isOpen_openFiberParameterBall d).measurableSet hd
      ((physicalFiberInverse_injOn_parameter_ball a τ ha ht).mono (openFiberParameterBall_subset d)) f)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_JacobianSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the ordinary real-volume Jacobian on the nonsingular
physical parameter domain. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open OAI.Analysis.Calculus.Current
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_continuousLinearMap_det (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ∞ω) :
    ContDiff ℝ k (fun L : E →L[ℝ] E => L.det) := by
  classical
  let b := Module.finBasis ℝ E
  let T : (E →L[ℝ] E) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have he (L : E →L[ℝ] E) : L.det = (T L).det := by
    exact (LinearMap.det_toMatrix b L.toLinearMap).symm
  simp_rw [he, Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact (contDiff_apply_apply ℝ ℝ (σ i) i).comp T.contDiff

theorem contDiffAt_physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : OAI.Analysis.Calculus.Current.fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) =>
      OAI.Analysis.Calculus.Current.physicalInverseJacobian a p.1 p.2) (τ, u) := by
  let E := Option (Fin d) → ℂ
  let P := ℂ × E
  have hj := (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a τ u hD).restrict_scalars ℝ
  have hf : ContDiffAt ℝ ⊤
      (Function.uncurry (fun (p : P) (v : E) => OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1 v)) ((τ, u), u) := by
    have hg : ContDiffAt ℝ ⊤ (fun v : P × E => (v.1.1, v.2)) ((τ, u), u) := by
      dsimp only [P, E]
      fun_prop
    simpa only [Function.comp_def, Function.uncurry] using! hj.comp ((τ, u), u) hg
  have hp : ContDiffAt ℝ ∞
      (fun p : P => fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1) p.2) (τ, u) :=
    hf.fderiv contDiffAt_snd (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  exact (contDiff_continuousLinearMap_det E ∞).contDiffAt.comp (τ, u) hp

theorem contDiffAt_abs_physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : OAI.Analysis.Calculus.Current.fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) =>
      |OAI.Analysis.Calculus.Current.physicalInverseJacobian a p.1 p.2|) (τ, u) := by
  exact (contDiffAt_physicalInverseJacobian a τ u hD).abs
    (OAI.Analysis.Calculus.Current.physicalInverseJacobian_ne_zero a τ u ha hN hD)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_MovingFiberSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth dependence of actual moving-fiber integrals.  The fixed-domain
formula is proved by the real Jacobian change of variables, not assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff Topology

theorem isOpen_physicalParameterDomain (d : ℕ) (a : ℝ) :
    IsOpen (physicalParameterDomain d a) := by
  have hN : Continuous (fun p : ℂ × (Option (Fin d) → ℂ) =>
      Real.sqrt 2 • p.1 + a • p.2 none) := by fun_prop
  have hD : Continuous (fun p : ℂ × (Option (Fin d) → ℂ) =>
      OAI.Analysis.Calculus.Current.fiberDenominator (fun i => p.2 (some i))) := by
    unfold OAI.Analysis.Calculus.Current.fiberDenominator OAI.Analysis.Calculus.Current.fiberQuadratic
    fun_prop
  exact (isOpen_ne.preimage hN).inter (isOpen_ne.preimage hD)

theorem contDiffOn_physical_fiber_integral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {d : ℕ} (a : ℝ) (ha : 0 < a) (τ : E → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (f : E × (Option (Fin d) → ℂ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞
      (fun x => ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (τ x) q < 0}, f (x, q))
      {x | a < ‖τ x‖} := by
  let T : E × (Option (Fin d) → ℂ) → ℂ × (Option (Fin d) → ℂ) :=
    fun p => (τ p.1, p.2)
  have hT : ContDiff ℝ ∞ T := (hτ.comp contDiff_fst).prodMk contDiff_snd
  let Ω := T ⁻¹' physicalParameterDomain d a
  have hΩ : IsOpen Ω := (isOpen_physicalParameterDomain d a).preimage hT.continuous
  have hU : IsOpen {x | a < ‖τ x‖} := isOpen_lt continuous_const hτ.continuous.norm
  let g : E × (Option (Fin d) → ℂ) → ℝ := fun p =>
    |OAI.Analysis.Calculus.Current.physicalInverseJacobian a (τ p.1) p.2| * f (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse a (τ p.1) p.2)
  have hg : ContDiffOn ℝ ∞ g Ω := by
    intro p hp
    have hp' : Real.sqrt 2 • τ p.1 + a • p.2 none ≠ 0 ∧
        OAI.Analysis.Calculus.Current.fiberDenominator (fun i => p.2 (some i)) ≠ 0 := hp
    have hJ := (contDiffAt_abs_physicalInverseJacobian a (τ p.1) p.2 ha.ne'
      hp'.1 hp'.2).comp p hT.contDiffAt
    have hI : ContDiffAt ℝ ∞
        (fun z : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalFiberInverse a z.1 z.2)
        (τ p.1, p.2) :=
      ((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a (τ p.1) p.2 hp'.2).restrict_scalars ℝ).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    have hI' := hI.comp p hT.contDiffAt
    have hF := hf.contDiffAt.comp p (contDiffAt_fst.prodMk hI')
    exact (hJ.mul hF).contDiffWithinAt
  have hdom : ∀ x ∈ {x | a < ‖τ x‖}, ∀ u ∈ OAI.Analysis.Calculus.Current.fiberParameterBall d, (x, u) ∈ Ω := by
    intro x hx u hu
    exact ⟨OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a (τ x) ha (le_of_lt hx) hu,
      OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu⟩
  have hfixed := contDiffOn_compact_setIntegral volume (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d)
    (isOpen_openFiberParameterBall d).measurableSet (openFiberParameterBall_subset d)
    (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d).measure_lt_top hU hΩ g hg hdom
  apply hfixed.congr
  intro x hx
  exact physical_fiber_integral_change a (τ x) ha (le_of_lt hx) (fun q => f (x, q))

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Periodic
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of actual periodic-cell physical fiber integrals. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiffOn_periodicPhysicalFiberIntegral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {d k : ℕ} (a : ℝ) (ha : 0 < a) (τ : E → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (f : (E × (Fin k → ℝ)) × (Option (Fin d) → ℂ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (periodicPhysicalFiberIntegral a τ f) {z | a < ‖τ z‖} := by
  have hinner := contDiffOn_physical_fiber_integral a ha
    (fun p : E × (Fin k → ℝ) => τ p.1) (hτ.comp contDiff_fst) f hf
  exact contDiffOn_compact_setIntegral volume isCompact_Icc measurableSet_Icc
    (Subset.rfl) isCompact_Icc.measure_lt_top
    (isOpen_lt continuous_const hτ.continuous.norm)
    (isOpen_lt continuous_const (hτ.continuous.comp continuous_fst).norm)
    _ hinner (by intros; assumption)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ProductVolume
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Volume-preserving real/complex separation of the three spatial slots. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory
open scoped ContDiff

theorem volume_preserving_uncurry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ).symm := by
  let e := (MeasurableEquiv.curry ι κ ℝ).symm
  refine ⟨e.measurable, ?_⟩
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have he : e ⁻¹' Set.pi univ s = Set.pi univ (fun i => Set.pi univ (fun j => s (i, j))) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩
  rw [he, volume_pi_pi]
  simp only [volume_pi_pi, Fintype.prod_prod_type]

theorem measurePreserving_complexRealCoordinates (ι : Type*) [Fintype ι] :
    MeasurePreserving (complexRealCoordinates ι) := by
  have h : MeasurePreserving
      (MeasurableEquiv.piCongrRight (fun _ : ι => Complex.measurableEquivPi)) :=
    volume_preserving_pi (fun _ => Complex.volume_preserving_equiv_pi)
  exact h.trans (volume_preserving_uncurry ι (Fin 2))

theorem measurePreserving_spatialRealComplexEquiv (ι : Type*) [Fintype ι] :
    MeasurePreserving (spatialRealComplexEquiv ι) := by
  exact (((PiLp.volume_preserving_ofLp (ι × Fin 3)).trans
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (spatialRealComplexIndex ι).symm)).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ))).trans
    ((MeasurePreserving.id volume).prod (measurePreserving_complexRealCoordinates ι).symm)

theorem contDiff_spatialRealComplexEmbedding (ι : Type*) [Fintype ι] (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : (ι → ℝ) × (ι → ℂ) => spatialRealComplexEmbedding ι p.1 p.2) :=
  (spatialRealComplexEmbeddingLinear ι).toContinuousLinearMap.contDiff

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Fubini
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Identification of the real-coordinate fiber volume with the physical
periodic real / complex spatial volume. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff

theorem measurePreserving_physicalSpatialEquiv (d : ℕ) :
    MeasurePreserving (physicalSpatialEquiv d) :=
  (measurePreserving_spatialRealComplexEquiv (Fin (d + 1))).trans
    ((MeasurePreserving.id volume).prod
      (volume_measurePreserving_piCongrLeft (fun _ => ℂ) (finSuccEquiv d)))

theorem contDiff_physicalSpatialEmbedding (d : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : (Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ) =>
      physicalSpatialEmbedding d p.1 p.2) := by
  simp only [physicalSpatialEmbedding_eq]
  have hq : ContDiff ℝ k
      (fun p : (Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ) =>
        fun i => p.2 (finSuccEquiv d i)) := by fun_prop
  exact (contDiff_spatialRealComplexEmbedding (Fin (d + 1)) k).comp
    (contDiff_fst.prodMk hq)

theorem isOpen_physical_fiber {d : ℕ} (a : ℝ) (τ : ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    IsOpen {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} := by
  apply (OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (1 / 10) a τ).continuousOn.isOpen_preimage
    (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ) ?_ isOpen_Iio
  intro q hq
  change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 at hq
  exact OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht (by change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1; linarith)

theorem physicalSpatialFiber_integral {d : ℕ} (a : ℝ) (τ : ℂ) (ha : 0 < a)
    (ht : a ≤ ‖τ‖) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : IntegrableOn f (physicalSpatialFiber d a τ)) :
    (∫ y in physicalSpatialFiber d a τ, f y) =
      ∫ x in Icc (0 : Fin (d + 1) → ℝ) 1,
        ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0},
          f (physicalSpatialEmbedding d x q) := by
  classical
  let e := physicalSpatialEquiv d
  let K := Icc (0 : Fin (d + 1) → ℝ) 1
  let D := {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}
  have hKD : MeasurableSet (K ×ˢ D) := measurableSet_Icc.prod
    (isOpen_physical_fiber a τ ha ht).measurableSet
  have hS : MeasurableSet (e ⁻¹' (K ×ˢ D)) := hKD.preimage e.measurable
  have hmp := (measurePreserving_physicalSpatialEquiv d).symm
  have hi := hmp.integrable_comp_of_integrable ((integrable_indicator_iff hS).2 hf)
  have he : (fun p => ((e ⁻¹' (K ×ˢ D)).indicator f) (e.symm p)) =
      (K ×ˢ D).indicator (fun p => f (e.symm p)) := by
    funext p
    have hp : e.symm p ∈ e ⁻¹' (K ×ˢ D) ↔ p ∈ K ×ˢ D := by
      change e (e.symm p) ∈ K ×ˢ D ↔ p ∈ K ×ˢ D
      rw [e.apply_symm_apply]
    simp only [indicator, hp]
  have hp : IntegrableOn (fun p => f (e.symm p)) (K ×ˢ D) :=
    (integrable_indicator_iff hKD).1 (he ▸ hi)
  change (∫ y in e ⁻¹' (K ×ˢ D), f y) = _
  rw [← integral_indicator hS]
  calc
    _ = ∫ p, ((e ⁻¹' (K ×ˢ D)).indicator f) (e.symm p) :=
      (hmp.integral_comp e.symm.measurableEmbedding _).symm
    _ = ∫ p in K ×ˢ D, f (e.symm p) := by rw [he, integral_indicator hKD]
    _ = _ := by
      rw [Measure.volume_eq_prod] at hp ⊢
      exact setIntegral_prod _ hp

theorem physicalSpatialFiber_bounded (d : ℕ) (a : ℝ) (τ : ℂ) (ha : 0 < a)
    (ht : a ≤ ‖τ‖) : Bornology.IsBounded (physicalSpatialFiber d a τ) := by
  have hK := isCompact_Icc (α := Fin (d + 1) → ℝ)
    (a := 0) (b := 1)
  have hD := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel (d := d) a τ ha ht (0 : ℝ) (by norm_num)
  have hc := (hK.prod hD).image (contDiff_physicalSpatialEmbedding d 0).continuous
  apply hc.isBounded.subset
  intro y hy
  refine ⟨physicalSpatialEquiv d y, ⟨hy.1, ?_⟩, (physicalSpatialEquiv d).symm_apply_apply y⟩
  exact (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ((physicalSpatialEquiv d y).2) < 0 from hy.2).le

theorem contDiffOn_real_physical_fiber_integral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {d : ℕ} (a : ℝ) (ha : 0 < a) (τ : E → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (f : E × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞
      (fun z => ∫ y in physicalSpatialFiber d a (τ z), f (z, y))
      {z | a < ‖τ z‖} := by
  have hL : ContDiff ℝ ∞
      (fun p : (E × (Fin (d + 1) → ℝ)) × (Option (Fin d) → ℂ) =>
        (p.1.1, physicalSpatialEmbedding d p.1.2 p.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_physicalSpatialEmbedding d ∞).comp
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have hphys := contDiffOn_periodicPhysicalFiberIntegral a ha τ hτ _ (hf.comp hL)
  apply hphys.congr
  intro z hz
  exact physicalSpatialFiber_integral a (τ z) ha (le_of_lt hz)
    (OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded (physicalSpatialFiber_bounded d a (τ z) ha (le_of_lt hz))
      (hf.continuous.comp (continuous_const.prodMk continuous_id)))

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ActualSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the actual combined energy in the original three real
extended-time coordinates, with ordinary Euclidean fiber volume. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_fiberEmbedding (n s : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
      fiberEmbedding n s p.1 p.2) :=
  ((energyTimeInjectionLinear n s).toContinuousLinearMap.contDiff.comp contDiff_fst).add
    ((spatialInjection n s).contDiff.comp contDiff_snd)

theorem contDiff_energyComplexTime (k : ℕ∞ω) : ContDiff ℝ k energyComplexTime := by
  have h₁ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 1)) := by fun_prop
  have h₂ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 2)) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂))

theorem physicalEnergyCell_fiber (d : ℕ) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹' physicalEnergyCell d a =
      physicalSpatialFiber d a (energyComplexTime z) := by
  ext y
  change (timeSpaceEquiv (d + 1) 3 (fiberEmbedding (d + 1) 3 z y)).2 ∈
      physicalSpatialFiber d a
        (energyComplexTime (timeSpaceEquiv (d + 1) 3 (fiberEmbedding (d + 1) 3 z y)).1) ↔ _
  rw [← timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_ActualEnergy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian Set
open scoped ContDiff Matrix.Norms.Elementwise

theorem isOpen_physicalEnergyAnnulus (a : ℝ) : IsOpen (physicalEnergyAnnulus a) := by
  have hc := (OAI.Analysis.PDE.Green.contDiff_energyComplexTime 0).continuous.norm
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem energyComplexTime_norm_sq (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2 = (z (0, 1)) ^ 2 + (z (0, 2)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [OAI.Analysis.PDE.Green.energyComplexTime, Complex.normSq_apply, pow_two]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_MeanKernel
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem contDiff_meanPotential : ContDiff ℝ ∞ (meanPotential : E → ℝ) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

omit [FiniteDimensional ℝ E] in
theorem contDiff_meanWeight : ContDiff ℝ ∞ (meanWeight : E → ℝ) := by
  have hd : ContDiff ℝ ∞ (deriv expNegInvGlue) :=
    (contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).2
  exact contDiff_const.mul (hd.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_nonneg (x : E) : 0 ≤ meanPotential x := expNegInvGlue.nonneg _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanWeight_nonneg (x : E) : 0 ≤ meanWeight x :=
  mul_nonneg (by norm_num) expNegInvGlue.monotone.deriv_nonneg

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_zero {x : E} (hx : 1 ≤ ‖x‖) : meanPotential x = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  nlinarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanWeight_zero {x : E} (hx : 1 < ‖x‖) : meanWeight x = 0 := by
  have hs : 1 - ‖x‖ ^ 2 < 0 := by nlinarith
  have he : expNegInvGlue =ᶠ[𝓝 (1 - ‖x‖ ^ 2)] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
    exact expNegInvGlue.zero_of_nonpos (le_of_lt ht)
  simp only [meanWeight, he.deriv_eq, deriv_const, mul_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_support : tsupport (meanPotential : E → ℝ) ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (meanPotential_zero (le_of_lt (lt_of_not_ge hn)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanWeight_support : tsupport (meanWeight : E → ℝ) ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (meanWeight_zero (lt_of_not_ge hn))

theorem hasCompactSupport_meanPotential : HasCompactSupport (meanPotential : E → ℝ) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) meanPotential_support

theorem hasCompactSupport_meanWeight : HasCompactSupport (meanWeight : E → ℝ) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) meanWeight_support

omit [FiniteDimensional ℝ E] in
theorem fderiv_meanPotential (x y : E) :
    fderiv ℝ meanPotential x y = -meanWeight x * ⟪x, y⟫_ℝ := by
  have hs := ((show ContDiff ℝ ∞ expNegInvGlue from
    expNegInvGlue.contDiff).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (1 - ‖x‖ ^ 2)).hasDerivAt
  have hi := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1
  have h := hs.comp_hasFDerivAt x hi
  change HasFDerivAt (meanPotential : E → ℝ) _ x at h
  rw [h.fderiv]
  simp [meanWeight]
  ring

variable [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] in
theorem meanWeight_pos {x : E} (hx : ‖x‖ < 1) : 0 < meanWeight x := by
  have ht : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hd (t : ℝ) : deriv expNegInvGlue t = (t⁻¹) ^ 2 * expNegInvGlue t := by
    simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) t).deriv
  rw [meanWeight, hd]
  exact mul_pos (by norm_num) (mul_pos (sq_pos_of_pos (inv_pos.mpr ht)) (expNegInvGlue.pos_of_pos ht))

omit [MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] in
theorem meanWeight_lower_on_half_ball : ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ closedBall (0 : E) (1 / 2), c ≤ meanWeight x := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : E) (1 / 2)).exists_isMinOn
    ⟨0, by simp⟩ contDiff_meanWeight.continuous.continuousOn
  refine ⟨meanWeight x, meanWeight_pos ?_, hmin⟩
  have hn : ‖x‖ ≤ 1 / 2 := by simpa using hx
  linarith

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_MeanIdentity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set InnerProductSpace Laplacian
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A radial weighted mean identity, obtained by actual integration by parts.
Its positive compact potential turns the sign of the Laplacian into the
monotonicity of local spatial averages. -/
theorem integral_mean_radial_derivative {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    (∫ x, meanWeight x * fderiv ℝ f x x) = ∫ x, meanPotential x * Δ f x := by
  let v := stdOrthonormalBasis ℝ E
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD (i) : ContDiff ℝ 1 (fun x => fderiv ℝ f x (v i)) :=
    hdf.clm_apply contDiff_const
  have hDD (i) : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
    ((hD i).fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply
      continuous_const
  have hL (i) : Integrable (fun x => meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i)) :=
    ((contDiff_meanWeight.continuous.mul (continuous_id.inner continuous_const)).mul
      (hD i).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_meanWeight.mul_right.mul_right)
  have hR (i) : Integrable (fun x => meanPotential x *
      fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
    (contDiff_meanPotential.continuous.mul (hDD i)).integrable_of_hasCompactSupport
      hasCompactSupport_meanPotential.mul_right
  have hIBP (i) :
      (∫ x, meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i)) =
        ∫ x, meanPotential x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) := by
    have hpD : Continuous (fun x : E => fderiv ℝ meanPotential x (v i)) :=
      (contDiff_meanPotential.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ ∞ by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).continuous.clm_apply
        continuous_const
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure E))
      ((hpD.mul (hD i).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_meanPotential.fderiv_apply ℝ (v i)).mul_right)
      (hR i)
      ((contDiff_meanPotential.continuous.mul (hD i).continuous).integrable_of_hasCompactSupport
        hasCompactSupport_meanPotential.mul_right)
      (fun x _ => contDiff_meanPotential.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x)
      (fun x _ => (hD i).differentiable (by norm_num) x)
    simp_rw [fderiv_meanPotential, neg_mul, integral_neg, neg_neg] at hh
    exact hh.symm
  have he (x : E) : meanWeight x * fderiv ℝ f x x =
      ∑ i, meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i) := by
    have hsum := congrArg (fderiv ℝ f x) (v.sum_repr' x)
    simp only [map_sum, map_smul, smul_eq_mul] at hsum
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
    ring
  have hΔ (x : E) : meanPotential x * Δ f x =
      ∑ i, meanPotential x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f v, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [second_directional_eq_hessian hf]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [he, hΔ]
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i)]
  exact Finset.sum_congr rfl (fun i _ => hIBP i)

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem laplacian_affine_dilate {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : E) (r : ℝ) (x : E) :
    Δ (fun y => f (a + r • y)) x = r ^ 2 * Δ f (a + r • x) := by
  have hg : ContDiff ℝ 2 (fun y => f (a + y)) := hf.comp (contDiff_const.add contDiff_id)
  have hh := iteratedFDeriv_comp_const_smul r hg
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [show (fun y => f (a + r • y)) = (fun y => (fun z => f (a + z)) (r • y)) from rfl, hh]
  simp only [iteratedFDeriv_comp_add_left, smul_apply, smul_eq_mul,
    Finset.mul_sum]

theorem mean_radial_derivative_nonpos {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hΔ : ∀ x ∈ Metric.closedBall (0 : E) 1, Δ f x ≤ 0) :
    (∫ x, meanWeight x * fderiv ℝ f x x) ≤ 0 := by
  rw [integral_mean_radial_derivative hf]
  apply integral_nonpos
  intro x
  change meanPotential x * Δ f x ≤ 0
  by_cases hx : x ∈ Metric.closedBall (0 : E) 1
  · exact mul_nonpos_of_nonneg_of_nonpos (meanPotential_nonneg x) (hΔ x hx)
  · have hn : 1 < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    rw [meanPotential_zero hn.le, zero_mul]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_WeightedAverage
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem hasDerivAt_weightedBallAverage {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) (r : ℝ) :
    HasDerivAt (weightedBallAverage f x)
      (∫ y, meanWeight y * fderiv ℝ f (x + r • y) y) r := by
  have hdf := (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuous
  have hc : Continuous (fun p : ℝ × E => meanWeight p.2 * fderiv ℝ f (x + p.1 • p.2) p.2) :=
    (contDiff_meanWeight.continuous.comp continuous_snd).mul
      ((hdf.comp (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply continuous_snd)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod
    (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn hc.continuousOn
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  let β : ContDiffBump (0 : E) :=
    {rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num}
  have hb : Integrable (fun y : E => D * β y) :=
    (continuous_const.mul β.continuous).integrable_of_hasCompactSupport β.hasCompactSupport.mul_left
  have hd (s : ℝ) (y : E) : HasDerivAt (fun t : ℝ => meanWeight y * f (x + t • y))
      (meanWeight y * fderiv ℝ f (x + s • y) y) s := by
    have hg : HasDerivAt (fun t : ℝ => x + t • y) y s :=
      by simpa using ((hasDerivAt_id s).smul_const y).const_add x
    exact ((hf.differentiable (by norm_num) (x + s • y)).hasFDerivAt.comp_hasDerivAt s hg).const_mul
      (meanWeight y)
  have hF (s : ℝ) : Continuous (fun y : E => meanWeight y * f (x + s • y)) :=
    contDiff_meanWeight.continuous.mul (hf.continuous.comp (continuous_const.add (continuous_id.const_smul s)))
  have hcont' : Continuous (fun y : E => meanWeight y * fderiv ℝ f (x + r • y) y) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure E)) (F := fun s y => meanWeight y * f (x + s • y))
    (F' := fun s y => meanWeight y * fderiv ℝ f (x + s • y) y)
    (closedBall_mem_nhds r (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall (fun s => (hF s).aestronglyMeasurable))
    ((hF r).integrable_of_hasCompactSupport hasCompactSupport_meanWeight.mul_right)
    hcont'.aestronglyMeasurable (bound := fun y => D * β y) ?_ hb
    (Filter.Eventually.of_forall (fun y s _ => hd s y))
  · exact h.2
  · apply Filter.Eventually.of_forall
    intro y s hs
    by_cases hy : y ∈ closedBall (0 : E) 1
    · have he : β y = 1 := β.one_of_mem_closedBall hy
      rw [he, mul_one]
      exact (hC (s, y) ⟨hs, hy⟩).trans (le_max_left _ _)
    · have hw : meanWeight y = 0 := by
        apply meanWeight_zero
        simpa only [mem_closedBall, dist_zero_right, not_le] using hy
      rw [hw, zero_mul, norm_zero]
      exact mul_nonneg hD β.nonneg

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LocalSupermean
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem derivative_weightedBallAverage_nonpos {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E) {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hΔ : ∀ y ∈ closedBall x R, Δ f y ≤ 0) :
    deriv (weightedBallAverage f x) r ≤ 0 := by
  let g : E → ℝ := fun y => f (x + r • y)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.const_smul r))
  have hnonpos : (∫ y, meanWeight y * fderiv ℝ g y y) ≤ 0 :=
    mean_radial_derivative_nonpos hg (by
      intro y hy
      change Δ (fun y => f (x + r • y)) y ≤ 0
      rw [laplacian_affine_dilate hf]
      apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hΔ _ _)
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      have hy' : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
      exact (mul_le_of_le_one_right hr.le hy').trans hrR)
  have hdg (y : E) : fderiv ℝ g y y = r * fderiv ℝ f (x + r • y) y := by
    have hin : HasFDerivAt (fun z : E => x + r • z) (r • ContinuousLinearMap.id ℝ E) y :=
      (((ContinuousLinearMap.id ℝ E).hasFDerivAt).const_smul r).const_add x
    have h := (hf.differentiable (by norm_num) (x + r • y)).hasFDerivAt.comp y hin
    change HasFDerivAt g _ y at h
    rw [h.fderiv]
    simp
  have he : r * deriv (weightedBallAverage f x) r = ∫ y, meanWeight y * fderiv ℝ g y y := by
    rw [(hasDerivAt_weightedBallAverage hf x r).deriv, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [hdg]
    ring
  have hprod : r * deriv (weightedBallAverage f x) r ≤ 0 := he.symm ▸ hnonpos
  nlinarith

/-- A genuine deterministic local supermean inequality for a C² function
whose Laplacian is nonpositive only on the ball in question. -/
theorem weightedBallAverage_le {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E) {R : ℝ} (hR : 0 ≤ R) (hΔ : ∀ y ∈ closedBall x R, Δ f y ≤ 0) :
    weightedBallAverage f x R ≤ f x * ∫ y : E, meanWeight y := by
  have hd : Differentiable ℝ (weightedBallAverage f x) :=
    fun r => (hasDerivAt_weightedBallAverage hf x r).differentiableAt
  have hm : AntitoneOn (weightedBallAverage f x) (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
    intro r hr
    rw [interior_Icc] at hr
    exact derivative_weightedBallAverage_nonpos hf x hr.1 hr.2.le hΔ
  have he : weightedBallAverage f x 0 = f x * ∫ y : E, meanWeight y := by
    simp [weightedBallAverage, integral_const_mul, mul_comm]
  rw [← he]
  exact hm ⟨le_rfl, hR⟩ ⟨hR, le_rfl⟩ hR

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_RadialBarrier
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set

theorem contDiffOn_cylinderRadialBarrier :
    ContDiffOn ℝ 2 cylinderRadialBarrier (Ioi 0) := by
  have hl : ContDiffOn ℝ 2 Real.log (Ioi 0) :=
    fun r hr => (Real.contDiffAt_log.mpr hr.ne').contDiffWithinAt
  exact ((contDiffOn_const.add ((contDiffOn_id.pow 2).div_const 100)).mul
    (contDiffOn_const.sub hl)).add (((contDiffOn_id.pow 2).sub contDiffOn_const).div_const 100)

theorem hasDerivAt_cylinderRadialBarrier {r : ℝ} (hr : 0 < r) :
    HasDerivAt cylinderRadialBarrier (cylinderRadialBarrierDeriv r) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').const_sub (Real.log 3)
  have hsq := (hasDerivAt_id r).pow 2
  have h := (((hsq.div_const 100).const_add 1).mul hlog).add
    ((hsq.sub_const 9).div_const 100)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp [cylinderRadialBarrier]
  · dsimp [cylinderRadialBarrierDeriv]
    field_simp
    ring

theorem hasDerivAt_cylinderRadialBarrierDeriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt cylinderRadialBarrierDeriv
      ((Real.log 3 - Real.log r) / 50 - 1 / 100 + 1 / r ^ 2) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').const_sub (Real.log 3)
  have h := ((((hasDerivAt_id r).div_const 50).mul hlog).add
    ((hasDerivAt_id r).div_const 100)).sub ((hasDerivAt_id r).inv hr.ne')
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp [cylinderRadialBarrierDeriv, one_div]
  · dsimp only [id_eq]
    field_simp
    ring

theorem cylinderRadialBarrier_radial_laplacian {r : ℝ} (hr : 0 < r) :
    deriv (deriv cylinderRadialBarrier) r + deriv cylinderRadialBarrier r / r =
      (Real.log 3 - Real.log r) / 25 := by
  have he : deriv cylinderRadialBarrier =ᶠ[nhds r] cylinderRadialBarrierDeriv := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    exact (hasDerivAt_cylinderRadialBarrier hx).deriv
  rw [he.deriv_eq, (hasDerivAt_cylinderRadialBarrierDeriv hr).deriv,
    (hasDerivAt_cylinderRadialBarrier hr).deriv]
  dsimp [cylinderRadialBarrierDeriv]
  field_simp
  ring

theorem cylinderRadialBarrier_bounds {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    (Real.log 3 - Real.log r) / 2 ≤ cylinderRadialBarrier r ∧
      cylinderRadialBarrier r ≤ 2 * (Real.log 3 - Real.log r) := by
  let t := Real.log 3 - Real.log r
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hr hr3)
  have hl : Real.log (r / 3) ≤ r / 3 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hr.ne' (by norm_num : (3 : ℝ) ≠ 0)] at hl
  have hquad : 9 - r ^ 2 ≤ 18 * t := by
    dsimp [t]
    nlinarith [sq_nonneg (r - 3)]
  have hr2 : r ^ 2 ≤ 9 := by nlinarith
  have hmul : r ^ 2 * t ≤ 9 * t := mul_le_mul_of_nonneg_right hr2 ht
  have hnonneg : 0 ≤ r ^ 2 * t := mul_nonneg (sq_nonneg r) ht
  change t / 2 ≤ (1 + r ^ 2 / 100) * t + (r ^ 2 - 9) / 100 ∧
    (1 + r ^ 2 / 100) * t + (r ^ 2 - 9) / 100 ≤ 2 * t
  constructor <;> nlinarith

theorem cylinderRadialBarrier_pos {r : ℝ} (hr : 0 < r) (hr3 : r < 3) :
    0 < cylinderRadialBarrier r := by
  have hl : 0 < Real.log 3 - Real.log r := sub_pos.mpr (Real.log_lt_log hr hr3)
  exact (half_pos hl).trans_le (cylinderRadialBarrier_bounds hr hr3.le).1

theorem cylinderRadialBarrier_subsolution {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    cylinderRadialBarrier r / 100 ≤
      deriv (deriv cylinderRadialBarrier) r + deriv cylinderRadialBarrier r / r := by
  rw [cylinderRadialBarrier_radial_laplacian hr]
  have hb := (cylinderRadialBarrier_bounds hr hr3).2
  have hl := sub_nonneg.mpr (Real.log_le_log hr hr3)
  linarith

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_RadialComparison
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped Topology ContDiff

/-- The zeroth-order term gives a strict one-dimensional maximum principle,
without imposing a global smooth extension across the interval endpoints. -/
theorem radialHelmholtz_maximum {f : ℝ → ℝ} {a b : ℝ} (_ : a < b)
    (hct : ContinuousOn f (Icc a b)) (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hL : ∀ r ∈ Ioo a b, 0 ≤ radialHelmholtz f r) (ha : f a ≤ 0) (hb : f b ≤ 0) :
    ∀ r ∈ Icc a b, f r ≤ 0 := by
  intro r hr
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ hct
  by_cases hzi : z ∈ Ioo a b
  · have hlocal : IsLocalMax f z := hmax.isLocalMax
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hzi) Ioo_subset_Icc_self)
    obtain ⟨F, V, hF, hV, hzV, _, hEq⟩ :=
      exists_global_contDiff_two_eq_near isOpen_Ioo hf hzi
    have he : F =ᶠ[nhds z] f := eventuallyEq_of_mem (hV.mem_nhds hzV) hEq
    have hlocalF : IsLocalMax F z := by
      filter_upwards [he, hlocal] with y hy hfy
      rw [hy, he.self_of_nhds]
      exact hfy
    have hdd : deriv (deriv f) z ≤ 0 := by
      rw [← he.deriv.deriv_eq]
      exact OAI.Analysis.PDE.Dirichlet.second_deriv_nonpos_of_localMax hF hlocalF
    have hfirst : deriv f z = 0 := hlocal.deriv_eq_zero
    have hh := hL z hzi
    dsimp [radialHelmholtz] at hh
    rw [hfirst, zero_div, add_zero] at hh
    exact (hmax hr).trans (by linarith)
  · have hze : z = a ∨ z = b := by
      rcases hz with ⟨hza, hzb⟩
      simp only [mem_Ioo, not_and_or, not_lt] at hzi
      rcases hzi with h | h
      · exact Or.inl (le_antisymm h hza)
      · exact Or.inr (le_antisymm hzb h)
    exact (hmax hr).trans (hze.elim (fun h => h ▸ ha) (fun h => h ▸ hb))

theorem radialHelmholtz_sub {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) {r : ℝ} (hr : r ∈ U) :
    radialHelmholtz (fun x => f x - g x) r = radialHelmholtz f r - radialHelmholtz g r := by
  have hfd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hgd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ g x :=
    ((hg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have he : deriv (fun x => f x - g x) =ᶠ[nhds r] (fun x => deriv f x - deriv g x) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact deriv_fun_sub (hfd x hx) (hgd x hx)
  have hdf : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hdg : ContDiffOn ℝ 1 (deriv g) U := hg.deriv_of_isOpen hU (by norm_num)
  have hdfd : DifferentiableAt ℝ (deriv f) r :=
    ((hdf r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  have hdgd : DifferentiableAt ℝ (deriv g) r :=
    ((hdg r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  dsimp [radialHelmholtz]
  rw [he.deriv_eq, he.self_of_nhds, deriv_fun_sub hdfd hdgd]
  ring

theorem radialHelmholtz_const_mul {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (c : ℝ) {r : ℝ} (hr : r ∈ U) :
    radialHelmholtz (fun x => c * f x) r = c * radialHelmholtz f r := by
  have hfd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have he : deriv (fun x => c * f x) =ᶠ[nhds r] (fun x => c * deriv f x) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact deriv_const_mul c (hfd x hx)
  have hdf : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hdfd : DifferentiableAt ℝ (deriv f) r :=
    ((hdf r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  dsimp [radialHelmholtz]
  rw [he.deriv_eq, he.self_of_nhds, deriv_const_mul c hdfd]
  ring

theorem radialHelmholtz_comparison {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfct : ContinuousOn f (Icc a b)) (hgct : ContinuousOn g (Icc a b))
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hg : ContDiffOn ℝ 2 g (Ioo a b))
    (hL : ∀ r ∈ Ioo a b, radialHelmholtz g r ≤ radialHelmholtz f r)
    (ha : f a ≤ g a) (hb : f b ≤ g b) : ∀ r ∈ Icc a b, f r ≤ g r := by
  have hh := radialHelmholtz_maximum hab (hfct.sub hgct) (hf.sub hg)
    (fun r hr => by
      change 0 ≤ radialHelmholtz (fun x => f x - g x) r
      rw [radialHelmholtz_sub isOpen_Ioo hf hg hr]
      exact sub_nonneg.mpr (hL r hr))
    (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)
  intro r hr
  exact sub_nonpos.mp (hh r hr)

/-- A nonnegative radial supersolution propagates the inner boundary value
to every fixed outer radius with only a logarithmic loss. -/
theorem radialHelmholtz_logarithmic_lower {H : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha3 : a < 3) (hct : ContinuousOn H (Icc a 3))
    (hH : ContDiffOn ℝ 2 H (Ioo a 3))
    (hL : ∀ r ∈ Ioo a 3, radialHelmholtz H r ≤ 0)
    (hHa : 0 ≤ H a) (hH3 : 0 ≤ H 3) :
    ∀ r ∈ Icc a 3,
      H a / cylinderRadialBarrier a * cylinderRadialBarrier r ≤ H r := by
  let c := H a / cylinderRadialBarrier a
  have hRpos := cylinderRadialBarrier_pos ha ha3
  have hc : 0 ≤ c := div_nonneg hHa hRpos.le
  have hsub : Icc a 3 ⊆ Ioi 0 := fun r hr => ha.trans_le hr.1
  have hRc : ContinuousOn cylinderRadialBarrier (Icc a 3) :=
    contDiffOn_cylinderRadialBarrier.continuousOn.mono hsub
  have hRd : ContDiffOn ℝ 2 cylinderRadialBarrier (Ioo a 3) :=
    contDiffOn_cylinderRadialBarrier.mono (Ioo_subset_Icc_self.trans hsub)
  apply radialHelmholtz_comparison ha3 (continuousOn_const.mul hRc) hct
    (contDiffOn_const.mul hRd) hH
  · intro r hr
    change radialHelmholtz H r ≤ radialHelmholtz (fun x => c * cylinderRadialBarrier x) r
    rw [radialHelmholtz_const_mul isOpen_Ioo hRd c hr]
    apply (hL r hr).trans
    apply mul_nonneg hc
    exact sub_nonneg.mpr (cylinderRadialBarrier_subsolution (ha.trans hr.1) hr.2.le)
  · change c * cylinderRadialBarrier a ≤ H a
    dsimp [c]
    rw [div_mul_cancel₀ _ hRpos.ne']
  · change c * cylinderRadialBarrier 3 ≤ H 3
    simpa only [cylinderRadialBarrier_three, mul_zero] using hH3

theorem radialHelmholtz_unit_lower {H : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hct : ContinuousOn H (Icc a 3))
    (hH : ContDiffOn ℝ 2 H (Ioo a 3))
    (hL : ∀ r ∈ Ioo a 3, radialHelmholtz H r ≤ 0)
    (hHa : 0 ≤ H a) (hH3 : 0 ≤ H 3) :
    H a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤ H 1 := by
  have ha3 : a < 3 := by linarith
  have hb := radialHelmholtz_logarithmic_lower ha ha3 hct hH hL hHa hH3 1
    ⟨ha1.le, by norm_num⟩
  have hRa := cylinderRadialBarrier_pos ha ha3
  have hR1 := cylinderRadialBarrier_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
  have hlog : 0 < Real.log 3 - Real.log a := sub_pos.mpr (Real.log_lt_log ha ha3)
  have hlow : Real.log 3 / 2 ≤ cylinderRadialBarrier 1 := by
    simpa using (cylinderRadialBarrier_bounds (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 3)).1
  have hupper := (cylinderRadialBarrier_bounds ha ha3.le).2
  apply le_trans _ hb
  calc
    _ = H a * ((Real.log 3 / 2) / (2 * (Real.log 3 - Real.log a))) := by
      field_simp
      ; ring
    _ ≤ H a * (cylinderRadialBarrier 1 / cylinderRadialBarrier a) := by
      apply mul_le_mul_of_nonneg_left _ hHa
      exact div_le_div₀ (by positivity) hlow hRa hupper
    _ = _ := by ring

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Calculus
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

theorem hasDerivAt_cylinderRadial (θ : ℝ) :
    HasDerivAt cylinderRadial (cylinderAngular θ) θ := by
  exact ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

theorem hasDerivAt_cylinderAngular (θ : ℝ) :
    HasDerivAt cylinderAngular (-cylinderRadial θ) θ := by
  refine ((((Real.hasDerivAt_sin θ).neg).smul_const (cylinderAxis 1)).add
    ((Real.hasDerivAt_cos θ).smul_const (cylinderAxis 2))).congr_deriv (Eq.symm ?_)
  · simp [cylinderRadial, neg_smul, add_comm]

theorem hasDerivAt_cylinderPoint_time (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint s r θ) (cylinderAxis 0) t := by
  simpa [cylinderPoint] using ((hasDerivAt_id t).smul_const (cylinderAxis 0)).add_const (r • cylinderRadial θ)

theorem hasDerivAt_cylinderPoint_radius (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint t s θ) (cylinderRadial θ) r := by
  simpa [cylinderPoint] using ((hasDerivAt_id r).smul_const (cylinderRadial θ)).const_add (t • cylinderAxis 0)

theorem hasDerivAt_cylinderPoint_angle (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint t r s) (r • cylinderAngular θ) θ := by
  exact ((hasDerivAt_cylinderRadial θ).const_smul r).const_add _

theorem cylinderPoint_add_two_pi (t r θ : ℝ) :
    cylinderPoint t r (θ + 2 * Real.pi) = cylinderPoint t r θ := by
  simp [cylinderPoint, cylinderRadial]

theorem cylinderAngular_add_two_pi (θ : ℝ) :
    cylinderAngular (θ + 2 * Real.pi) = cylinderAngular θ := by
  simp [cylinderAngular]

theorem contDiff_cylinderPoint :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) := by
  exact (contDiff_fst.smul contDiff_const).add
    ((contDiff_fst.comp contDiff_snd).smul
      ((((Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)).smul contDiff_const).add
        ((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).smul contDiff_const))))

section Curve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chain rule for a second derivative along a curve, with its acceleration
kept explicit. -/
theorem second_deriv_along_curve {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {γ v : ℝ → E} (hγ : ∀ s, HasDerivAt γ (v s) s) {s : ℝ} {a : E}
    (hv : HasDerivAt v a s) :
    deriv (deriv (fun s => f (γ s))) s =
      (fderiv ℝ (fderiv ℝ f) (γ s) (v s)) (v s) + fderiv ℝ f (γ s) a := by
  have he : deriv (fun s => f (γ s)) = fun s => fderiv ℝ f (γ s) (v s) := by
    funext t
    exact (((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hγ t)).deriv
  rw [he]
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (((hdf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (hγ s)).clm_apply hv).deriv

end Curve

theorem cylinder_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r =
      (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderRadial θ)) (cylinderRadial θ) := by
  simpa using second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_radius t s θ)
    (hasDerivAt_const r (cylinderRadial θ))

theorem cylinder_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint s r θ))) t =
      (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderAxis 0)) (cylinderAxis 0) := by
  simpa using second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_time s r θ)
    (hasDerivAt_const t (cylinderAxis 0))

theorem cylinder_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint t r s))) θ =
      r ^ 2 * ((fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderAngular θ)) (cylinderAngular θ)) -
        r * fderiv ℝ f (cylinderPoint t r θ) (cylinderRadial θ) := by
  rw [second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_angle t r s)
    ((hasDerivAt_cylinderAngular θ).const_smul r)]
  simp only [map_smul, map_neg, smul_apply, smul_eq_mul]
  ring

theorem cylinder_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (fun s => f (cylinderPoint t s θ)) r =
      fderiv ℝ f (cylinderPoint t r θ) (cylinderRadial θ) := by
  exact (((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt r
    (hasDerivAt_cylinderPoint_radius t r θ)).deriv

theorem cylinder_hessian_rotation (B : CylinderSpace →L[ℝ] CylinderSpace →L[ℝ] ℝ) (θ : ℝ) :
    B (cylinderRadial θ) (cylinderRadial θ) + B (cylinderAngular θ) (cylinderAngular θ) =
      B (cylinderAxis 1) (cylinderAxis 1) + B (cylinderAxis 2) (cylinderAxis 2) := by
  simp only [cylinderRadial, cylinderAngular, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul]
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
      (B (cylinderAxis 1) (cylinderAxis 1) + B (cylinderAxis 2) (cylinderAxis 2)) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

theorem cylinder_laplacian_identity {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) (hr : r ≠ 0) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
      deriv (fun s => f (cylinderPoint t s θ)) r / r +
      deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
      deriv (deriv (fun s => f (cylinderPoint s r θ))) t = Δ f (cylinderPoint t r θ) := by
  rw [cylinder_second_radius hf, cylinder_first_radius hf, cylinder_second_angle hf,
    cylinder_second_time hf]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Fin.sum_univ_three]
  have he := cylinder_hessian_rotation (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ)) θ
  dsimp [cylinderAxis] at he ⊢
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * r ^ 2) he]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_IntervalAverage
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set OAI.Analysis.PDE.Green
open scoped ContDiff Topology

section Smooth
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem contDiff_intervalAverage {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, f (x, t)) := by
  have hh := OAI.Analysis.PDE.Green.contDiffOn_compact_setIntegral volume (K := Icc a b) (S := Ioc a b)
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    isOpen_univ isOpen_univ f hf.contDiffOn (fun _ _ _ _ => mem_univ _)
  simp only [← intervalIntegral.integral_of_le hab] at hh
  exact contDiffOn_univ.mp hh

end Smooth

theorem deriv_intervalAverage {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (fun x => ∫ t in a..b, f (x, t)) x =
      ∫ t in a..b, deriv (fun y => f (y, t)) x := by
  let K := Icc a b
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let ν : Measure K := (volume.restrict (Ioc a b)).comap Subtype.val
  have hh := OAI.Analysis.PDE.Green.hasFDerivAt_compact_parametric_integral (μ := ν) isOpen_univ isOpen_univ
    f hf.contDiffOn (fun t : K => (t : ℝ)) continuous_subtype_val
    (fun _ _ _ => mem_univ _) (mem_univ x)
  have hint (g : ℝ → ℝ) : (∫ t : K, g t ∂ν) = ∫ t in a..b, g t := by
    have h := integral_subtype_comap (s := Icc a b) (μ := volume.restrict (Ioc a b))
      measurableSet_Icc g
    simpa only [ν, K, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_right.mpr Ioc_subset_Icc_self, intervalIntegral.integral_of_le hab] using! h
  have he : (fun y => ∫ t : K, f (y, t) ∂ν) = (fun y => ∫ t in a..b, f (y, t)) := by
    funext y
    exact hint (fun t => f (y, t))
  rw [he] at hh
  rw [hh.hasDerivAt.deriv]
  have hd : Continuous (fun t : K => OAI.Analysis.PDE.Green.partialFirstDerivative f (x, t)) := by
    exact ((contDiffOn_univ.mp (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative isOpen_univ hf.contDiffOn)).continuous).comp
      (continuous_const.prodMk continuous_subtype_val)
  rw [ContinuousLinearMap.integral_apply
    (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rw [← hint]
  apply integral_congr_ae
  filter_upwards [] with t
  exact (OAI.Analysis.PDE.Green.hasFDerivAt_first_section isOpen_univ hf.contDiffOn x t (mem_univ _)).hasDerivAt.deriv.symm

theorem contDiff_firstPartial {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) := by
  have he : (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) =
      (fun p => OAI.Analysis.PDE.Green.partialFirstDerivative f p 1) := by
    funext p
    exact (OAI.Analysis.PDE.Green.hasFDerivAt_first_section isOpen_univ hf.contDiffOn p.1 p.2 (mem_univ _)).hasDerivAt.deriv
  rw [he]
  exact (contDiffOn_univ.mp (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative isOpen_univ hf.contDiffOn)).clm_apply contDiff_const

theorem continuous_firstPartial_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    Continuous (fun t => deriv (fun y => f (y, t)) x) :=
  (contDiff_firstPartial hf).continuous.comp (continuous_const.prodMk continuous_id)

theorem continuous_secondPartial_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    Continuous (fun t => deriv (deriv (fun y => f (y, t))) x) :=
  (contDiff_firstPartial (contDiff_firstPartial hf)).continuous.comp (continuous_const.prodMk continuous_id)

theorem second_deriv_intervalAverage {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (deriv (fun x => ∫ t in a..b, f (x, t))) x =
      ∫ t in a..b, deriv (deriv (fun y => f (y, t))) x := by
  have he : deriv (fun x => ∫ t in a..b, f (x, t)) =
      (fun x => ∫ t in a..b, deriv (fun y => f (y, t)) x) := by
    funext x
    exact deriv_intervalAverage hf hab x
  rw [he, deriv_intervalAverage (contDiff_firstPartial hf) hab]

theorem deriv_weighted_intervalAverage {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (fun x => ∫ t in a..b, w t * f (x, t)) x =
      ∫ t in a..b, w t * deriv (fun y => f (y, t)) x := by
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => w p.2 * f p) :=
    (hw.comp contDiff_snd).mul hf
  rw [deriv_intervalAverage hF hab]
  apply intervalIntegral.integral_congr
  intro t _
  exact deriv_const_mul (w t)
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x)

theorem second_deriv_weighted_intervalAverage {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (deriv (fun x => ∫ t in a..b, w t * f (x, t))) x =
      ∫ t in a..b, w t * deriv (deriv (fun y => f (y, t))) x := by
  have he : deriv (fun x => ∫ t in a..b, w t * f (x, t)) =
      (fun x => ∫ t in a..b, w t * deriv (fun y => f (y, t)) x) := by
    funext x
    exact deriv_weighted_intervalAverage hf hw hab x
  rw [he, deriv_weighted_intervalAverage (contDiff_firstPartial hf) hw hab]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_AngularAverage
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff

theorem contDiff_cylinderAngularAverage {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.1 p.2) := by
  apply contDiff_intervalAverage (f := fun p : (ℝ × ℝ) × ℝ => f (cylinderPoint p.1.1 p.1.2 p.2))
    (a := 0) (b := 2 * Real.pi) _ (by positivity)
  exact hf.comp (contDiff_cylinderPoint.comp
    ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))

theorem contDiff_cylinder_radius_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (cylinderPoint t p.1 p.2)) :=
  hf.comp (contDiff_cylinderPoint.comp (contDiff_const.prodMk contDiff_id))

theorem contDiff_cylinder_time_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (cylinderPoint p.1 r p.2)) :=
  hf.comp (contDiff_cylinderPoint.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))

theorem cylinder_integral_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t r s))) θ) = 0 := by
  let g : ℝ → ℝ := fun θ => f (cylinderPoint t r θ)
  have hg : ContDiff ℝ ∞ g := (contDiff_cylinder_radius_angle hf t).comp (contDiff_const.prodMk contDiff_id)
  have hgd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hgdd : Continuous (deriv (deriv g)) := (contDiff_infty_iff_deriv.mp hgd).2.continuous
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv g) θ) = 0
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun _ _ => hgd.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) _) (hgdd.intervalIntegrable _ _)]
  have hd (θ : ℝ) : deriv g θ = fderiv ℝ f (cylinderPoint t r θ) (r • cylinderAngular θ) :=
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_cylinderPoint_angle t r θ)).deriv
  rw [hd, hd]
  have he := cylinderPoint_add_two_pi t r 0
  have ha := cylinderAngular_add_two_pi 0
  simp only [zero_add] at he ha
  rw [he, ha, sub_self]

theorem cylinderAngularAverage_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (fun s => cylinderAngularAverage f t s) r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => f (cylinderPoint t s θ)) r :=
  deriv_intervalAverage (contDiff_cylinder_radius_angle hf t) (by positivity) r

theorem cylinderAngularAverage_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (deriv (fun s => cylinderAngularAverage f t s)) r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t s θ))) r :=
  second_deriv_intervalAverage (contDiff_cylinder_radius_angle hf t) (by positivity) r

theorem cylinderAngularAverage_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (deriv (fun s => cylinderAngularAverage f s r)) t =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint s r θ))) t :=
  second_deriv_intervalAverage (contDiff_cylinder_time_angle hf r) (by positivity) t

private theorem integral_four_sum {A B C D : ℝ → ℝ} {a b : ℝ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) :
    (∫ x in a..b, A x + B x + C x + D x) =
      (∫ x in a..b, A x) + (∫ x in a..b, B x) +
        (∫ x in a..b, C x) + (∫ x in a..b, D x) := by
  have hAB : Continuous (fun x => A x + B x) := hA.add hB
  have hABC : Continuous (fun x => A x + B x + C x) := hAB.add hC
  rw [intervalIntegral.integral_add (hABC.intervalIntegrable a b) (hD.intervalIntegrable a b)]
  rw [intervalIntegral.integral_add (hAB.intervalIntegrable a b) (hC.intervalIntegrable a b)]
  rw [intervalIntegral.integral_add (hA.intervalIntegrable a b) (hB.intervalIntegrable a b)]

theorem continuous_cylinder_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (fun s => f (cylinderPoint t s θ)) r) :=
  continuous_firstPartial_slice (contDiff_cylinder_radius_angle hf t) r

theorem continuous_cylinder_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (deriv (fun s => f (cylinderPoint t s θ))) r) :=
  continuous_secondPartial_slice (contDiff_cylinder_radius_angle hf t) r

theorem continuous_cylinder_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (deriv (fun s => f (cylinderPoint s r θ))) t) :=
  continuous_secondPartial_slice (contDiff_cylinder_time_angle hf r) t

theorem continuous_cylinder_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (deriv (deriv (fun θ => f (cylinderPoint t r θ)))) := by
  have hang : ContDiff ℝ ∞ (fun θ => f (cylinderPoint t r θ)) :=
    (contDiff_cylinder_radius_angle hf t).comp (contDiff_const.prodMk contDiff_id)
  exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hang).2).2.continuous

private theorem integrated_cylinder_laplacian {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) (hr : r ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t s θ))) r) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => f (cylinderPoint t s θ)) r) / r +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint s r θ))) t) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) := by
  have hrad1 := continuous_cylinder_first_radius hf t r
  have hrad2 := continuous_cylinder_second_radius hf t r
  have htime2 := continuous_cylinder_second_time hf t r
  have hang2 := continuous_cylinder_second_angle hf t r
  have he : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
        deriv (fun s => f (cylinderPoint t s θ)) r / r +
        deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
        deriv (deriv (fun s => f (cylinderPoint s r θ))) t) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) :=
    intervalIntegral.integral_congr (fun θ _ => cylinder_laplacian_identity
      (hf.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) t r θ hr)
  rw [integral_four_sum hrad2 (hrad1.div_const r) (hang2.div_const (r ^ 2)) htime2,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    cylinder_integral_second_angle hf, zero_div, add_zero] at he
  exact he

/-- Exact angular averaging of the three-dimensional Laplacian. -/
theorem cylinderAngularAverage_laplacian {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) (hr : r ≠ 0) :
    deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
      deriv (fun s => cylinderAngularAverage f t s) r / r +
      deriv (deriv (fun s => cylinderAngularAverage f s r)) t =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) := by
  rw [cylinderAngularAverage_second_radius hf, cylinderAngularAverage_first_radius hf,
    cylinderAngularAverage_second_time hf]
  exact integrated_cylinder_laplacian hf t r hr

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_AwayZeroExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology

theorem contDiff_awayZeroCutoff (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (awayZeroCutoff a ha) :=
  contDiff_const.sub (awayZeroBump a ha).contDiff

theorem awayZeroCutoff_eq_zero_near (a : ℝ) (ha : 0 < a) :
    awayZeroCutoff a ha =ᶠ[𝓝 (0 : ℂ)] 0 := by
  filter_upwards [(awayZeroBump a ha).eventuallyEq_one] with z hz
  simp only [awayZeroCutoff, hz, Pi.one_apply, sub_self, Pi.zero_apply]

theorem awayZeroCutoff_eq_one_near (a : ℝ) (ha : 0 < a) {z : ℂ} (hz : a ≤ ‖z‖) :
    awayZeroCutoff a ha =ᶠ[𝓝 z] 1 := by
  have hnorm : a / 2 < ‖z‖ := by linarith
  filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hnorm)] with w hw
  have hb : awayZeroBump a ha w = 0 := (awayZeroBump a ha).zero_of_le_dist
    (by simpa only [dist_zero_right, awayZeroBump] using hw.le)
  simp only [awayZeroCutoff, hb, sub_zero, Pi.one_apply]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_awayZeroExtension (a : ℝ) (ha : 0 < a) {Y : E → ℂ}
    (hY : ContDiff ℝ ∞ Y) {f : E → F}
    (hf : ∀ x, Y x ≠ 0 → ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (awayZeroExtension a ha Y f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Y x = 0
  · apply (show ContDiffAt ℝ ∞ (fun _ : E => (0 : F)) x from contDiffAt_const).congr_of_eventuallyEq
    have hzero : Tendsto Y (𝓝 x) (𝓝 0) := by
      simpa only [ContinuousAt, hx] using (hY.continuous.continuousAt : ContinuousAt Y x)
    filter_upwards [(awayZeroCutoff_eq_zero_near a ha).comp_tendsto hzero] with y hy
    change awayZeroCutoff a ha (Y y) = 0 at hy
    simp only [awayZeroExtension, hy, zero_smul]
  · exact ((contDiff_awayZeroCutoff a ha).comp hY).contDiffAt.smul (hf x hx)

omit [NormedSpace ℝ E] in
theorem awayZeroExtension_eq_near (a : ℝ) (ha : 0 < a) {Y : E → ℂ}
    (hY : Continuous Y) (f : E → F) {x : E} (hx : a ≤ ‖Y x‖) :
    awayZeroExtension a ha Y f =ᶠ[𝓝 x] f := by
  filter_upwards [(awayZeroCutoff_eq_one_near a ha hx).comp_tendsto hY.continuousAt] with y hy
  change awayZeroCutoff a ha (Y y) = 1 at hy
  simp only [awayZeroExtension, hy, one_smul]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_BallMean
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem halfBall_integral_le_weighted {f : E → ℝ} (hf : Continuous f)
    (x : E) {r c : ℝ} (hr : 0 ≤ r)
    (hc : ∀ y ∈ closedBall (0 : E) (1 / 2), c ≤ meanWeight y)
    (hn : ∀ y ∈ closedBall x r, 0 ≤ f y) :
    c * (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤
      weightedBallAverage f x r := by
  have hcont : Continuous (fun y : E => f (x + r • y)) :=
    hf.comp (continuous_const.add (continuous_id.const_smul r))
  have hi := hcont.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0 : E) (1 / 2))
  have hwi : Integrable (fun y : E => meanWeight y * f (x + r • y)) :=
    (contDiff_meanWeight.continuous.mul hcont).integrable_of_hasCompactSupport
      hasCompactSupport_meanWeight.mul_right
  have hnonneg {y : E} (hy : ‖y‖ ≤ 1) : 0 ≤ f (x + r • y) := by
    apply hn
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hy
  rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
  apply integral_mono ((integrable_indicator_iff measurableSet_closedBall).mpr (hi.const_mul c)) hwi
  intro y
  dsimp only
  by_cases hy : y ∈ closedBall (0 : E) (1 / 2)
  · rw [indicator_of_mem hy]
    apply mul_le_mul_of_nonneg_right (hc y hy)
    apply hnonneg
    have h : ‖y‖ ≤ 1 / 2 := by simpa using hy
    linarith
  · rw [indicator_of_notMem hy]
    by_cases hy1 : ‖y‖ ≤ 1
    · exact mul_nonneg (meanWeight_nonneg y) (hnonneg hy1)
    · rw [meanWeight_zero (lt_of_not_ge hy1), zero_mul]

theorem exists_uniform_halfBall_mean_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x : E) (r : ℝ), 0 ≤ r →
      (∀ y ∈ closedBall x r, 0 ≤ f y) → (∀ y ∈ closedBall x r, Δ f y ≤ 0) →
      (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤ C * f x := by
  obtain ⟨c, hc, hminor⟩ := meanWeight_lower_on_half_ball (E := E)
  let C : ℝ := (∫ y : E, meanWeight y) / c + 1
  have hm : 0 ≤ ∫ y : E, meanWeight y := integral_nonneg meanWeight_nonneg
  refine ⟨C, by dsimp [C] <;> positivity, ?_⟩
  intro f hf x r hr hn hΔ
  have h1 := halfBall_integral_le_weighted hf.continuous x hr hminor hn
  have h2 := weightedBallAverage_le hf x hr hΔ
  have hfx := hn x (mem_closedBall_self hr)
  have h3 : (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤
      ((∫ y : E, meanWeight y) / c) * f x := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    nlinarith [h1.trans h2]
  dsimp [C]
  nlinarith

theorem halfBall_affine_integral (f : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r) :
    (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) =
      (r ^ Module.finrank ℝ E)⁻¹ * ∫ y in closedBall x (r / 2), f y := by
  classical
  let g : E → ℝ := (closedBall x (r / 2)).indicator f
  have he (y : E) : (closedBall (0 : E) (1 / 2)).indicator
      (fun y => f (x + r • y)) y = g (x + r • y) := by
    have hm : x + r • y ∈ closedBall x (r / 2) ↔ y ∈ closedBall (0 : E) (1 / 2) := by
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      rw [div_eq_mul_inv r 2]
      simpa using (mul_le_mul_iff_right₀ hr : r * ‖y‖ ≤ r * (1 / 2) ↔ ‖y‖ ≤ 1 / 2)
    by_cases hy : y ∈ closedBall (0 : E) (1 / 2)
    · simp only [indicator_of_mem hy, g, indicator_of_mem (hm.mpr hy)]
    · simp only [indicator_of_notMem hy, g, indicator_of_notMem (mt hm.mp hy)]
  rw [← integral_indicator measurableSet_closedBall]
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => g (x + z)) r (hR := hr.le),
    integral_add_left_eq_self g x]
  rw [integral_indicator measurableSet_closedBall]
  rfl

theorem exists_uniform_ball_mean_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x : E) (r : ℝ), 0 < r →
      (∀ y ∈ closedBall x r, 0 ≤ f y) → (∀ y ∈ closedBall x r, Δ f y ≤ 0) →
      (∫ y in closedBall x (r / 2), f y) ≤ C * r ^ Module.finrank ℝ E * f x := by
  obtain ⟨C, hC, hmean⟩ := exists_uniform_halfBall_mean_constant (E := E)
  refine ⟨C, hC, ?_⟩
  intro f hf x r hr hn hΔ
  have h := hmean f hf x r hr.le hn hΔ
  rw [halfBall_affine_integral f x hr] at h
  have hp : 0 < r ^ Module.finrank ℝ E := pow_pos hr _
  have h' := (mul_le_mul_iff_right₀ hp).mpr h
  simpa only [mul_inv_cancel_left₀ hp.ne', mul_left_comm, mul_assoc] using h'

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CompactChain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Metric

/-- The continuous image of a compact convex parameter set has uniformly
bounded finite chains at every fixed spatial resolution. -/
theorem compact_convex_image_uniform_chain
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : Type*} [PseudoMetricSpace F] {K : Set P} (hK : IsCompact K)
    (hc : Convex ℝ K) {φ : P → F} (hφ : ContinuousOn φ K)
    {s : ℝ} (hs : 0 < s) : ∃ N : ℕ, 0 < N ∧
      ∀ p ∈ K, ∀ q ∈ K, ∃ γ : ℕ → F,
        γ 0 = φ p ∧ γ N = φ q ∧ (∀ k ≤ N, γ k ∈ φ '' K) ∧
        (∀ k < N, dist (γ (k + 1)) (γ k) ≤ s) := by
  obtain ⟨δ, hδ, hδmap⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hφ) s hs
  obtain ⟨M, hM, hMb⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / δ)
  have hNr : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 2 * M / δ).trans hN
  have hNn : 0 < N := by exact_mod_cast hNr
  refine ⟨N, hNn, ?_⟩
  intro p hp q hq
  let v : ℕ → P := fun k => AffineMap.lineMap p q ((k : ℝ) / N)
  refine ⟨fun k => φ (v k), ?_, ?_, ?_, ?_⟩
  · simp [v]
  · simp [v, hNn.ne']
  · intro k hk
    refine ⟨v k, ?_, rfl⟩
    apply hc.lineMap_mem hp hq
    constructor
    · positivity
    · exact (div_le_one hNr).mpr (by exact_mod_cast hk)
  · intro k hk
    have hv (j : ℕ) (hj : j ≤ N) : v j ∈ K := by
      apply hc.lineMap_mem hp hq
      exact ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast hj)⟩
    apply le_of_lt (hδmap _ (hv _ (Nat.succ_le_of_lt hk)) _ (hv _ hk.le) ?_)
    have hpq : dist p q ≤ 2 * M := by
      have hd := norm_sub_le p q
      rw [dist_eq_norm]
      linarith [hMb p hp, hMb q hq]
    have he : dist (((k + 1 : ℕ) : ℝ) / N) ((k : ℝ) / N) = 1 / N := by
      rw [Real.dist_eq]
      have ha : (((k + 1 : ℕ) : ℝ) / N) - ((k : ℝ) / N) = 1 / N := by
        push_cast
        ring
      rw [ha, abs_of_pos (by positivity)]
    change dist (AffineMap.lineMap p q _) (AffineMap.lineMap p q _) < δ
    rw [dist_lineMap_lineMap, he]
    calc
      1 / (N : ℝ) * dist p q ≤ 1 / (N : ℝ) * (2 * M) :=
        mul_le_mul_of_nonneg_left hpq (by positivity)
      _ < δ := by
        have h := (div_lt_iff₀ hδ).mp hN
        rw [div_mul_eq_mul_div, one_mul]
        apply (div_lt_iff₀ hNr).mpr
        nlinarith

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_SmoothExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A local smooth function can be used in global calculus identities without
assuming a smooth extension: a cutoff constructs an extension agreeing on a
whole neighborhood of the chosen closed subset. -/
theorem exists_global_smooth_eq_near_closed {f : E → ℝ} {K U : Set E}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, F =ᶠ[nhds x] f := by
  obtain ⟨W, hW, hKW, hWU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨V, hV, hKV, hVW⟩ := normal_exists_closure_subset hK hW hKW
  obtain ⟨β, hβ, _, hβsupp, hβone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW isClosed_closure hVW
  have hβts : tsupport β ⊆ U := by simpa [tsupport, hβsupp] using hWU
  refine ⟨fun x => β x * f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport β
    · exact hβ.contDiffAt.mul ((hf x (hβts hx)).contDiffAt (hU.mem_nhds (hβts hx)))
    · have he : (fun y => β y * f y) =ᶠ[nhds x] (fun _ => 0) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x hx
    filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    rw [(hβone y).mp (subset_closure hy), one_mul]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_BallChain
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Neighboring ball averages of a nonnegative superharmonic function are
comparable, with a constant independent of the function and the centers. -/
theorem exists_ball_overlap_constant {s : ℝ} (hs : 0 < s) : ∃ D : ℝ, 0 < D ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x x' : E), dist x' x ≤ s →
      (∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      (∫ y in closedBall x' s, f y) ≤ D * ∫ y in closedBall x s, f y := by
  obtain ⟨C, hC, hmean⟩ := exists_uniform_ball_mean_constant (E := E)
  let V : ℝ := volume.real (closedBall (0 : E) s)
  have hV : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos volume 0 hs).ne'
    measure_closedBall_lt_top.ne
  let D : ℝ := C * (6 * s) ^ Module.finrank ℝ E / V
  have hD : 0 < D := by dsimp [D] <;> positivity
  refine ⟨D, hD, ?_⟩
  intro f hf x x' hdist hn hΔ
  have hsub {y : E} (hy : y ∈ closedBall x s) : closedBall y (6 * s) ⊆ closedBall x (7 * s) := by
    intro z hz
    have hzy : dist z y ≤ 6 * s := hz
    have hyx : dist y x ≤ s := hy
    change dist z x ≤ 7 * s
    linarith [dist_triangle z y x]
  have hpoint (y : E) (hy : y ∈ closedBall x s) :
      (∫ z in closedBall x' s, f z) ≤ C * (6 * s) ^ Module.finrank ℝ E * f y := by
    have ht : closedBall x' s ⊆ closedBall y (3 * s) := by
      intro z hz
      have hzx : dist z x' ≤ s := hz
      have hxy : dist x y ≤ s := by simpa only [mem_closedBall, dist_comm] using hy
      change dist z y ≤ 3 * s
      linarith [dist_triangle z x' y, dist_triangle x' x y]
    have hnb : ∀ z ∈ closedBall y (3 * s), 0 ≤ f z := by
      intro z hz
      apply hn z (hsub hy ?_)
      exact closedBall_subset_closedBall (by linarith) hz
    have hle : (∫ z in closedBall x' s, f z) ≤ ∫ z in closedBall y (3 * s), f z := by
      apply setIntegral_mono_set
        (hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall y (3 * s)))
      · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
        exact hnb z hz
      · exact Eventually.of_forall ht
    have hb := hmean f hf y (6 * s) (by positivity)
      (fun z hz => hn z (hsub hy hz)) (fun z hz => hΔ z (hsub hy hz))
    have hhalf : 6 * s / 2 = 3 * s := by ring
    rw [hhalf] at hb
    exact hle.trans hb
  have hi : IntegrableOn f (closedBall x s) :=
    hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x s)
  have : IsFiniteMeasure (volume.restrict (closedBall x s)) :=
    ⟨by simpa using (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := x) (r := s))⟩
  have hmain := integral_mono_ae (μ := volume.restrict (closedBall x s))
    (integrable_const (∫ z in closedBall x' s, f z))
    (hi.const_mul (C * (6 * s) ^ Module.finrank ℝ E))
    (by filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy; exact hpoint y hy)
  rw [integral_const, integral_const_mul, smul_eq_mul] at hmain
  simp only [measureReal_def, Measure.restrict_apply_univ] at hmain
  rw [← measureReal_def, Measure.addHaar_real_closedBall_center] at hmain
  change V * (∫ z in closedBall x' s, f z) ≤
    C * (6 * s) ^ Module.finrank ℝ E * ∫ y in closedBall x s, f y at hmain
  dsimp [D]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hV).mpr
  nlinarith [hmain]

theorem exists_uniform_compact_ball_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiff ℝ 2 f →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, ∀ z ∈ φ '' K, (∫ y in closedBall z s, f y) ≤ M * f x := by
  obtain ⟨N, _, hchains⟩ := compact_convex_image_uniform_chain hK hc hφ hs
  obtain ⟨D, hD, hover⟩ := exists_ball_overlap_constant (E := E) hs
  obtain ⟨C, hC, hmean⟩ := exists_uniform_ball_mean_constant (E := E)
  refine ⟨D ^ N * (C * (2 * s) ^ Module.finrank ℝ E), by positivity, ?_⟩
  intro f hf hn hΔ x hx z hz
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨γ, hγ0, hγN, hγK, hγdist⟩ := hchains p hp q hq
  have hiter : ∀ j ≤ N, (∫ y in closedBall (γ j) s, f y) ≤
      D ^ j * ∫ y in closedBall (γ 0) s, f y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hjN : j < N := Nat.lt_of_succ_le hj
      have hstep := hover f hf (γ j) (γ (j + 1)) (hγdist j hjN)
        (hn _ (hγK j hjN.le)) (hΔ _ (hγK j hjN.le))
      calc
        _ ≤ D * ∫ y in closedBall (γ j) s, f y := hstep
        _ ≤ D * (D ^ j * ∫ y in closedBall (γ 0) s, f y) :=
          mul_le_mul_of_nonneg_left (ih hjN.le) hD.le
        _ = _ := by rw [pow_succ]; ring
  have hstart := hmean f hf (φ p) (2 * s) (by positivity)
    (fun y hy => hn _ ⟨p, hp, rfl⟩ y (closedBall_subset_closedBall (by linarith) hy))
    (fun y hy => hΔ _ ⟨p, hp, rfl⟩ y (closedBall_subset_closedBall (by linarith) hy))
  have htwo : 2 * s / 2 = s := by ring
  rw [htwo] at hstart
  have hend := hiter N le_rfl
  rw [hγ0, hγN] at hend
  exact hend.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstart (pow_nonneg hD.le N))

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Current
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff ComplexOrder

theorem continuous_nullSpatialShift (d : ℕ) : Continuous (nullSpatialShift (d := d)) := by
  apply continuous_pi
  intro i
  cases i with
  | none => dsimp only [nullSpatialShift]; fun_prop
  | some i => cases i <;> dsimp only [nullSpatialShift] <;> fun_prop

theorem continuous_spatialCubeVector (d : ℕ) : Continuous (spatialCubeVector (d := d)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm.continuous.comp
  exact continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i))

theorem latticeKernelMeasure_isProbability {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h : ℝ) (hh : 0 < h) :
    IsProbabilityMeasure (latticeKernelMeasure R h) := by
  let := OAI.Analysis.Calculus.Current.sourceKernelMeasure_isProbability d h hh
  exact (Measure.isProbabilityMeasure_map_iff
    ((OAI.Analysis.Calculus.Current.measurable_wrapSpatial d).comp R.symm.continuous.measurable).aemeasurable).mpr inferInstance

theorem continuous_latticeCubeShift {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Continuous (latticeCubeShift R) :=
  (continuous_nullSpatialShift d).comp (R.continuous.comp (continuous_spatialCubeVector d))

variable {d : ℕ} {ι : Type*} [Fintype ι]

attribute [local instance] OAI.Analysis.PDE.Concentration.instContinuousENormMatrixIndexQuaternionReal
theorem latticeRegularizedCurrent_contDiffAt (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : OAI.Analysis.Calculus.Current.CurrentSpace d) (hq : q ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (fun y : OAI.Analysis.Calculus.Current.CurrentSpace d => latticeRegularizedCurrent R h a κ cR cI v y.1 y.2) q := by
  let := latticeKernelMeasure_isProbability R h hh
  exact OAI.Analysis.Calculus.Current.contDiffAt_regularizedCurrent _ _ (continuous_latticeCubeShift R) h a κ cR cI v q hq

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_FourierMultiplier
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.circleMeasurableSpace OAI.circleBorelSpace

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory FourierTransform
open scoped ContDiff FourierTransform RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_finiteWave_le {ι : Type*} [Fintype ι] (ξ : ι → E) (a : ι → ℂ) (x : E) :
    ‖finiteWave ξ a x‖ ≤ ∑ i, ‖a i‖ := by
  calc
    _ ≤ ∑ i, ‖a i * planeWave (ξ i) x‖ := norm_sum_le _ _
    _ = _ := by simp

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Covariance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

theorem realLift_apply {ι κ : Type*} (H : Matrix ι κ ℝ) (i : ι) (j : κ) :
    realLift H i j = H i j • (1 : Q) := by
  simp only [realLift, Matrix.map_apply, Algebra.algebraMap_eq_smul_one]

theorem realLift_mul {ι κ η : Type*} [Fintype κ]
    (H : Matrix ι κ ℝ) (B : Matrix κ η ℝ) : realLift (H * B) = realLift H * realLift B := by
  apply Matrix.ext
  intro i j
  simp only [realLift, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem slotMatrix_mul_apply {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix (Fin n × Fin s) ι Q) (a : Fin n) (j : ι) :
    (slotMatrix n s e * B) a j = ∑ α, e α * B (a, α) j := by
  classical
  simp [slotMatrix, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]

theorem mul_starSlot_apply {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix ι (Fin n × Fin s) Q) (i : ι) (a : Fin n) :
    (B * (slotMatrix n s e)ᴴ) i a = ∑ α, B i (a, α) * star (e α) := by
  classical
  simp [slotMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite]

/-- The quaternionic Hessian map is compression of the real Hessian by the
slot matrix. This also fixes the multiplication order in covariance. -/
theorem hessianMap_eq_slotMatrix {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e H = slotMatrix n s e * realLift H * (slotMatrix n s e)ᴴ := by
  classical
  apply Matrix.ext
  intro a b
  rw [mul_starSlot_apply]
  simp_rw [slotMatrix_mul_apply, realLift_apply, mul_smul_comm, mul_one,
    Finset.sum_mul, smul_mul_assoc]
  unfold OAI.Analysis.Calculus.Quaternion.hessianMap
  rw [Finset.sum_comm]

theorem realLift_transpose {ι κ : Type*} (H : Matrix ι κ ℝ) :
    realLift Hᵀ = (realLift H)ᴴ := by
  apply Matrix.ext
  intro i j
  simp [realLift, Matrix.conjTranspose_apply]

theorem hessianMap_transpose {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e Hᵀ = (OAI.Analysis.Calculus.Quaternion.hessianMap e H)ᴴ := by
  rw [hessianMap_eq_slotMatrix, hessianMap_eq_slotMatrix]
  simp only [realLift_transpose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CurrentCovariance
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix

theorem slotLift_mul_starSlot {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.PDE.Dirichlet.realLift (slotLift (s := s) R) * (OAI.Analysis.PDE.Dirichlet.slotMatrix n s e)ᴴ =
      (OAI.Analysis.PDE.Dirichlet.slotMatrix n s e)ᴴ * OAI.Analysis.PDE.Dirichlet.realLift R := by
  classical
  apply Matrix.ext
  intro p b
  rcases p with ⟨a, α⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, slotLift, OAI.Analysis.PDE.Dirichlet.slotMatrix,
    Matrix.conjTranspose_apply, OAI.Analysis.PDE.Dirichlet.realLift_apply, apply_ite, ite_mul]

theorem hessianMap_mul_slotLift {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e (H * slotLift R) = OAI.Analysis.Calculus.Quaternion.hessianMap e H * OAI.Analysis.PDE.Dirichlet.realLift R := by
  rw [OAI.Analysis.PDE.Dirichlet.hessianMap_eq_slotMatrix, OAI.Analysis.PDE.Dirichlet.hessianMap_eq_slotMatrix]
  rw [OAI.Analysis.PDE.Dirichlet.realLift_mul, Matrix.mul_assoc, Matrix.mul_assoc, slotLift_mul_starSlot]
  simp only [Matrix.mul_assoc]

/-- Quaternionic Hessian covariance for real index changes. This algebraic
identity does not require orthogonality, positivity, or invertibility. -/
theorem hessianMap_slotLift_congruence {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e ((slotLift R)ᵀ * H * slotLift R) =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * OAI.Analysis.Calculus.Quaternion.hessianMap e H * OAI.Analysis.PDE.Dirichlet.realLift R := by
  rw [hessianMap_mul_slotLift]
  have he : (slotLift (s := s) R)ᵀ * H = (Hᵀ * slotLift R)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [he, OAI.Analysis.PDE.Dirichlet.hessianMap_transpose, hessianMap_mul_slotLift, Matrix.conjTranspose_mul,
    OAI.Analysis.PDE.Dirichlet.hessianMap_transpose, Matrix.conjTranspose_conjTranspose]

theorem realMatrixAction_coordinateVector {n s : ℕ}
    (Q : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (i j : Fin n × Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction Q (OAI.Analysis.PDE.Dirichlet.coordinateVector j) i = Q i j := by
  simp [OAI.Analysis.PDE.Dirichlet.realMatrixAction, OAI.Analysis.PDE.Dirichlet.coordinateVector, Matrix.mulVec, dotProduct]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CovarianceLocal
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix

theorem second_fderiv_comp_linear_on
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} {U : Set F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : L x ∈ U) (v w : E) :
    (fderiv ℝ (fderiv ℝ (f ∘ L)) x v) w =
      (fderiv ℝ (fderiv ℝ f) (L x) (L v)) (L w) := by
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hpre.uniqueDiffOn hx
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hpre hx,
    iteratedFDerivWithin_of_isOpen 2 hU hx] at h
  have he := congrArg (fun T => T ![v, w]) h
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using he

theorem realHessian_linear_comp_on {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (Q : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : OAI.Analysis.PDE.Dirichlet.realMatrixAction Q x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.realHessian (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q) x =
      Qᵀ * OAI.Analysis.PDE.Dirichlet.realHessian f (OAI.Analysis.PDE.Dirichlet.realMatrixAction Q x) * Q := by
  apply Matrix.ext
  intro i j
  change (fderiv ℝ (fderiv ℝ (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q)) x (OAI.Analysis.PDE.Dirichlet.coordinateVector i))
    (OAI.Analysis.PDE.Dirichlet.coordinateVector j) = _
  rw [second_fderiv_comp_linear_on (OAI.Analysis.PDE.Dirichlet.realMatrixAction Q) hU hf hx,
    ← OAI.Analysis.PDE.Dirichlet.realHessian_bilinear]
  simp only [realMatrixAction_coordinateVector, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

theorem quaternionHessian_slot_comp_on {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (R : Matrix (Fin n) (Fin n) ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hx : OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)) x =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) * OAI.Analysis.PDE.Dirichlet.realLift R := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian
  rw [realHessian_linear_comp_on hU hf _ _ hx, hessianMap_slotLift_congruence]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CurrentTransform
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix ContDiff

attribute [local instance] OAI.Analysis.PDE.Concentration.instNormedAddCommGroupMatrixFinQuaternionReal_solutions
attribute [local instance] OAI.Analysis.PDE.Concentration.instNormedSpaceRealMatrixFinQuaternion_solutions
local instance instContinuousSMulRealMatrixFinQuaternion_solutions_r7b0089_1 {n : ℕ} : ContinuousSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousSMul ℝ (Fin n → Fin n → Quaternion ℝ))
local instance instContinuousConstSMulRealMatrixFinQuaternion_solutions_r7b0089_1 {n : ℕ} : ContinuousConstSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousConstSMul ℝ (Fin n → Fin n → Quaternion ℝ))
theorem contDiffAt_rotatedCurrent {n s : ℕ} {N : ℕ∞ω} (R : Matrix (Fin n) (Fin n) ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hA : ContDiffAt ℝ N A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)) :
    ContDiffAt ℝ N (rotatedCurrent R A) x :=
  (matrixConjugationCLM R).contDiff.contDiffAt.comp x
    (hA.comp x (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)).contDiff.contDiffAt)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullRotation
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix

private theorem fin_cases_one_p0 {d : ℕ} {β : Sort*} (a : β) (f : Fin (d + 1) → β) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := by
  rw [← Fin.succ_zero_eq_one]
  rfl

theorem slot_action_apply {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (i : Fin n) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x (i, α) = ∑ j, R i j * x (j, α) := by
  simp [OAI.Analysis.PDE.Dirichlet.realMatrixAction, Matrix.mulVec, dotProduct, slotLift, Fintype.sum_prod_type,
    ite_mul]

theorem nullRotation_action_time {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (0, α) =
      (x (0, α) + x (1, α)) / Real.sqrt 2 := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ]
  ring

theorem nullRotation_action_longitudinal {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (1, α) =
      (x (1, α) - x (0, α)) / Real.sqrt 2 := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ, fin_cases_one_p0]
  ring

theorem nullRotation_action_transverse {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s)
    (i : Fin d) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (i.succ.succ, α) = x (i.succ.succ, α) := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullCoordinates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Current

theorem nullCoordinateProjection_real (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : OAI.Analysis.Calculus.Current.Index d) :
    (nullCoordinateProjection d x).1 i = x ((nullIndexEquiv d).symm i, 0) := rfl

theorem nullCoordinateProjection_imaginary (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : OAI.Analysis.Calculus.Current.Index d) :
    (nullCoordinateProjection d x).2 i =
      (x ((nullIndexEquiv d).symm i, 1) : ℂ) +
        Complex.I * (x ((nullIndexEquiv d).symm i, 2) : ℂ) := rfl

theorem nullCoordinateProjection_coordinateVector (d : ℕ) (i : Fin (d + 2)) (α : Fin 3) :
    nullCoordinateProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) =
      OAI.Analysis.Calculus.Current.currentDirection (nullIndexEquiv d i, α) := by
  apply Prod.ext
  · funext j
    rw [nullCoordinateProjection_real]
    fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply,
      Pi.single_apply, Prod.ext_iff, Equiv.symm_apply_eq]
  · funext j
    rw [nullCoordinateProjection_imaginary]
    fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply,
      Pi.single_apply, Prod.ext_iff, Equiv.symm_apply_eq, apply_ite]
    tauto

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullCurrent
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

theorem contDiffAt_nullIndexedCurrent {d : ℕ} {N : ℕ∞ω}
    {A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hA : ContDiffAt ℝ N A (nullCoordinateProjection d x)) :
    ContDiffAt ℝ N (nullIndexedCurrent A) x :=
  (nullMatrixReindex d).contDiff.contDiffAt.comp x
    (hA.comp x (nullCoordinateProjection d).contDiff.contDiffAt)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullHessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix

theorem nullImaginaryProjection_apply (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    nullImaginaryProjection d x = (nullCoordinateProjection d x).2 := rfl

theorem nullImaginaryProjection_coordinateVector (d : ℕ) (i : Fin (d + 2)) (α : Fin 3) :
    nullImaginaryProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) =
      OAI.Analysis.Calculus.Quaternion.imaginaryDirection (nullIndexEquiv d i) α := by
  rw [nullImaginaryProjection_apply, nullCoordinateProjection_coordinateVector]
  fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.Calculus.Quaternion.imaginaryDirection, OAI.Analysis.Calculus.Quaternion.imaginarySlot]
  ext j
  by_cases hj : j = nullIndexEquiv d i <;> simp [hj]

theorem quaternionHessian_nullImaginary {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    {U : Set (OAI.Analysis.Calculus.Current.Index d → ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : nullImaginaryProjection d x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d) x =
      nullMatrixReindex d (OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (nullImaginaryProjection d x)) := by
  apply Matrix.ext
  intro a b
  change OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d) x a b =
    OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (nullImaginaryProjection d x) (nullIndexEquiv d a) (nullIndexEquiv d b)
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.Calculus.Quaternion.imaginaryHessian]
  apply Finset.sum_congr rfl
  intro α hα
  apply Finset.sum_congr rfl
  intro β hβ
  rw [second_fderiv_comp_linear_on (nullImaginaryProjection d) hU hf hx,
    nullImaginaryProjection_coordinateVector, nullImaginaryProjection_coordinateVector]

/-- Full spacetime covariance of the actual differentiated Hessian of a
function of the source's complex null coordinates, locally on its domain. -/
theorem quaternionHessian_physical_null {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    {U : Set (OAI.Analysis.Calculus.Current.Index d → ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => f (physicalToNullCurrentPoint d y).2) x =
      matrixConjugationCLM (nullRotation d)
        (nullMatrixReindex d (OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (physicalToNullCurrentPoint d x).2)) := by
  have hpre : IsOpen ((nullImaginaryProjection d) ⁻¹' U) :=
    hU.preimage (nullImaginaryProjection d).continuous
  have hfc := hf.comp_continuousLinearMap (nullImaginaryProjection d)
  have hcov := quaternionHessian_slot_comp_on OAI.Analysis.Calculus.Quaternion.threeSlots hpre hfc (nullRotation d) x hx
  change OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
    ((f ∘ nullImaginaryProjection d) ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d))) x = _
  rw [hcov]
  change matrixConjugationCLM (nullRotation d)
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d)
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)) = _
  congr 1
  exact quaternionHessian_nullImaginary hU hf _ hx

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Periodicity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Translation periodicity of derivatives and quaternionic Green fluxes. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore

theorem fderiv_periodic_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (w : E) (h : ∀ x, f (x + w) = f x) (x : E) :
    fderiv ℝ f (x + w) = fderiv ℝ f x := by
  rw [← fderiv_comp_add_right w]
  congr 1
  exact funext h

theorem second_fderiv_periodic_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (w : E) (h : ∀ x, f (x + w) = f x) (x : E) :
    fderiv ℝ (fderiv ℝ f) (x + w) = fderiv ℝ (fderiv ℝ f) x :=
  fderiv_periodic_add (fderiv ℝ f) w (fderiv_periodic_add f w h) x

theorem quaternionHessian_periodic_add {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (h : ∀ x, f (x + w) = f x) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (x + w) = OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  rw [second_fderiv_periodic_add f w h]

theorem insertNth_eq_add_single {m : ℕ} (i : Fin (m + 1)) (a b : ℝ) (y : Fin m → ℝ) :
    i.insertNth b y = i.insertNth a y + (Pi.single i (b - a) : Fin (m + 1) → ℝ) := by
  ext j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    simp

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Coordinates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Real spatial coordinates: one ignored periodic real coordinate and two
imaginary fiber coordinates per complex fiber dimension. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem complexSpatialProjection_update_real (c : (ι × Fin 3) ≃ Fin N)
    (x : Fin N → ℝ) (j : Fin N) (t : ℝ) (hj : (c.symm j).2 = 0) :
    complexSpatialProjection c (Function.update x j t) = complexSpatialProjection c x := by
  ext i
  have hn (k : Fin 3) (hk : k ≠ 0) : c (i, k) ≠ j := by
    intro he
    have h := congrArg (fun z => (c.symm z).2) he
    exact hk (by simpa [hj] using h)
  simp [complexSpatialProjection_apply, Function.update_of_ne (hn 1 (by decide)),
    Function.update_of_ne (hn 2 (by decide))]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_CellGeometry
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual physical fiber as a regular sublevel in a rectangular periodic
cell. The rational defining function is replaced only outside its closed
sublevel; no boundary chart or defining-function regularity is assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

theorem physicalOptionCoordinates_slot {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) :
    ((physicalOptionCoordinates c).symm j).2 = (c.symm j).2 := rfl

theorem physicalSpatialFiber_eq_cell {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (a : ℝ) (τ : ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    {R : (Option (Fin d) → ℂ) → ℝ}
    (hneg : ∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) :
    physicalSpatialFiber d a τ =
      (euclideanCoordinates c ⁻¹'
        Icc (physicalBoxLower (physicalOptionCoordinates c))
          (physicalBoxUpper (physicalOptionCoordinates c))) ∩
        {y | R (physicalSpatialProjection d y) < 0} := by
  ext y
  change ((physicalSpatialEquiv d y).1 ∈ Icc 0 1 ∧
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (physicalSpatialEquiv d y).2 < 0) ↔ _
  rw [← physicalSpatialProjection_eq]
  constructor
  · rintro ⟨hX, hq⟩
    refine ⟨?_, (hneg _).mpr hq⟩
    have hb : ‖physicalSpatialProjection d y‖ ≤ 28 := by
      have hh := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a τ (physicalSpatialProjection d y)
        ha ht (hq.le.trans (by norm_num))
      linarith
    constructor
    · intro j
      by_cases hj : (c.symm j).2 = 0
      · have hci : c.symm j = ((c.symm j).1, 0) := Prod.ext rfl hj
        simp only [physicalBoxLower, physicalOptionCoordinates_slot, hj, ite_true, if_true,
          physical_euclideanCoordinates_apply]
        rw [hci]
        simpa only [physicalSpatialEquiv_fst, Pi.zero_apply] using hX.1 (c.symm j).1
      · have hh := abs_coordinate_le_complexProjection_norm
          (physicalOptionCoordinates c) (euclideanCoordinates c y) j hj
        rw [complexSpatialProjection_euclidean] at hh
        have hl := (abs_le.mp ((Real.norm_eq_abs _ ▸ hh).trans hb)).1
        simpa [physicalBoxLower, physicalOptionCoordinates_slot, hj] using
          (show (-29 : ℝ) ≤ euclideanCoordinates c y j by linarith)
    · intro j
      by_cases hj : (c.symm j).2 = 0
      · have hci : c.symm j = ((c.symm j).1, 0) := Prod.ext rfl hj
        simp only [physicalBoxUpper, physicalOptionCoordinates_slot, hj, ite_true, if_true,
          physical_euclideanCoordinates_apply]
        rw [hci]
        simpa only [physicalSpatialEquiv_fst, Pi.one_apply] using hX.2 (c.symm j).1
      · have hh := abs_coordinate_le_complexProjection_norm
          (physicalOptionCoordinates c) (euclideanCoordinates c y) j hj
        rw [complexSpatialProjection_euclidean] at hh
        have hl := (abs_le.mp ((Real.norm_eq_abs _ ▸ hh).trans hb)).2
        simpa [physicalBoxUpper, physicalOptionCoordinates_slot, hj] using
          (show euclideanCoordinates c y j ≤ (29 : ℝ) by linarith)
  · rintro ⟨hbox, hr⟩
    refine ⟨⟨?_, ?_⟩, (hneg _).mp hr⟩
    · intro i
      have h := hbox.1 (c (i, 0))
      simpa [physicalBoxLower, physicalOptionCoordinates_slot, physicalSpatialEquiv_fst,
        physical_euclideanCoordinates_apply] using h
    · intro i
      have h := hbox.2 (c (i, 0))
      simpa [physicalBoxUpper, physicalOptionCoordinates_slot, physicalSpatialEquiv_fst,
        physical_euclideanCoordinates_apply] using h

/-- A smooth defining function for the actual fiber with regular zero level.
It agrees with the rational defining function near the entire closed fiber. -/
theorem exists_physical_spatial_defining (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4) :
    ∃ R : (Option (Fin d) → ℂ) → ℝ,
      ContDiff ℝ 3 R ∧
      (∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, R q = 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q = 0) ∧
      (∀ q, R q ≤ 0 → ‖q‖ ≤ 28) ∧
      (∀ y, R (physicalSpatialProjection d y) = 0 →
        fderiv ℝ (fun v => R (physicalSpatialProjection d v)) y ≠ 0) := by
  obtain ⟨C, hC, hgeom⟩ := exists_physical_bounded_extensions d
  obtain ⟨R, V, hR, hV, heq, hneg, hnonpos, hbound⟩ := hgeom a τ ha ht ht'
  refine ⟨R, hR, hneg, ?_, fun q hq => (hbound q hq).2.2.2, ?_⟩
  · intro q
    constructor
    · intro hq
      have hq' := (hnonpos q).mp hq.le
      exact (heq q hq').1.eq_of_nhds.symm.trans hq
    · intro hq
      exact (heq q hq.le).1.eq_of_nhds.trans hq
  · intro y hy hz
    let q := physicalSpatialProjection d y
    have htrans := (hbound q hy.le).1
    have hd : fderiv ℝ (fun v => R (physicalSpatialProjection d v)) y =
        (fderiv ℝ R q).comp (physicalSpatialProjection d) :=
      (((hR.differentiable (by norm_num) q).hasFDerivAt).comp y
        (physicalSpatialProjection d).hasFDerivAt).fderiv
    have h := congrArg
      (fun L : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 →L[ℝ] ℝ =>
        L (physicalSpatialEmbedding d 0 (V q))) (hd.symm.trans hz)
    simp only [ContinuousLinearMap.comp_apply, physicalSpatialProjection_embedding,
      zero_apply] at h
    change 1 ≤ fderiv ℝ R q (V q) + (R q) ^ 2 at htrans
    change R q = 0 at hy
    rw [h, hy] at htrans
    norm_num at htrans

/-- Real periodicity supplies the artificial faces; the imaginary faces lie
outside the actual fiber. -/
theorem physical_cell_compatible_faces {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (R : (Option (Fin d) → ℂ) → ℝ)
    (hbounded : ∀ q, R q ≤ 0 → ‖q‖ ≤ 28)
    (F : (Fin (d + 1) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ)
    (hperiod : ∀ p j x, F p (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)) = F p x) :
    CompatibleCellFaces c (physicalBoxLower (physicalOptionCoordinates c))
      (physicalBoxUpper (physicalOptionCoordinates c))
      (fun x => R (physicalSpatialProjection d x)) F := by
  intro i y hy
  let e := euclideanCoordinates c
  let cp := physicalOptionCoordinates c
  by_cases hi : (c.symm i).2 = 0
  · apply Or.inl
    constructor
    · simp only [← complexSpatialProjection_euclidean c, ContinuousLinearEquiv.apply_symm_apply]
      apply congrArg R
      simpa only [Fin.update_insertNth] using
        complexSpatialProjection_update_real cp
          (i.insertNth (physicalBoxLower cp i) y) i (physicalBoxUpper cp i) hi
    · have hdiff : physicalBoxUpper cp i - physicalBoxLower cp i = 1 := by
        simp [cp, physicalBoxUpper, physicalBoxLower, physicalOptionCoordinates_slot, hi]
      have hci : c.symm i = ((c.symm i).1, 0) := Prod.ext rfl hi
      rw [insertNth_eq_add_single, hdiff, map_add, euclideanCoordinates_symm_single, hci]
      exact hperiod _ _ _
  · apply Or.inr ∘ Or.inl
    constructor
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm cp
        (i.insertNth (physicalBoxUpper cp i) y) i hi
      have hp := complexSpatialProjection_euclidean c
        (e.symm (i.insertNth (physicalBoxUpper cp i) y))
      simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hp
      rw [hp] at hc
      simp only [Fin.insertNth_apply_same, cp, physicalBoxUpper,
        physicalOptionCoordinates_slot, hi, ite_false, if_false, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxUpper, physicalOptionCoordinates_slot, hi, ite_false, if_false] at hb
      linarith
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm cp
        (i.insertNth (physicalBoxLower cp i) y) i hi
      have hp := complexSpatialProjection_euclidean c
        (e.symm (i.insertNth (physicalBoxLower cp i) y))
      simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hp
      rw [hp] at hc
      simp only [Fin.insertNth_apply_same, cp, physicalBoxLower,
        physicalOptionCoordinates_slot, hi, ite_false, if_false, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxLower, physicalOptionCoordinates_slot, hi, ite_false, if_false] at hb
      linarith

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Coordinates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

/-- The complex variables in the rotated packet current are exactly the
physical fiber embedding, not a separately chosen coordinate model. -/
theorem physicalToNullCurrentPoint_imaginary (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (physicalToNullCurrentPoint d x).2 =
      OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 := by
  funext i
  change (nullCoordinateProjection d
    (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)).2 i = _
  rw [nullCoordinateProjection_imaginary]
  cases i with
  | none =>
    simp only [nullIndexEquiv_symm_none, nullRotation_action_time]
    apply Complex.ext <;>
      simp [OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection,
        Complex.real_smul, div_eq_mul_inv] <;> ring
  | some i =>
    cases i with
    | none =>
      simp only [nullIndexEquiv_symm_some_none, nullRotation_action_longitudinal]
      apply Complex.ext <;>
        simp [OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection,
          Complex.real_smul, div_eq_mul_inv] <;> ring
    | some i =>
      simp [nullIndexEquiv_symm_some_some, nullRotation_action_transverse,
        OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection]

theorem imaginaryTime_physicalToNullCurrentPoint (d : ℕ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.Calculus.Current.imaginaryTime (physicalToNullCurrentPoint d x).2 = (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 := by
  rw [physicalToNullCurrentPoint_imaginary, OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Background
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ContDiff

theorem physicalBackground_hessian (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x =
      physicalMatrix (OAI.Analysis.Calculus.Current.backgroundHessian (physicalToNullCurrentPoint d x).2) := by
  have hU : IsOpen {z : OAI.Analysis.Calculus.Current.Index d → ℂ | z none ≠ 0} :=
    isOpen_ne.preimage (continuous_apply none)
  have hf : ContDiffOn ℝ 2 (fun z : OAI.Analysis.Calculus.Current.Index d → ℂ => ‖OAI.Analysis.Calculus.Current.phi z‖ ^ 2) {z | z none ≠ 0} := by
    intro z hz
    exact (((OAI.Analysis.Calculus.Current.contDiffAt_phi_real z hz).norm_sq ℂ).of_le (by norm_num)).contDiffWithinAt
  exact quaternionHessian_physical_null hU hf x hx

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_RankOne
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix

theorem physicalMatrix_smul {d : ℕ} (c : ℝ) (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    physicalMatrix (c • M) = c • physicalMatrix M := by
  simp [physicalMatrix, Matrix.submatrix_smul]

theorem physicalMatrix_outer {d : ℕ} (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    physicalMatrix (OAI.Analysis.Calculus.Quaternion.outer v) = OAI.Analysis.Calculus.Quaternion.outer (physicalVector v) := by
  change (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * OAI.Analysis.Calculus.Quaternion.outer (v ∘ nullIndexEquiv d) *
    OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) = _
  simpa only [Matrix.conjTranspose_conjTranspose, physicalVector] using!
    OAI.LinearAlgebra.Moore.outer_congruence (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ (v ∘ nullIndexEquiv d)

theorem physicalBackground_hessian_rank_one (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x = (4 : ℝ) •
      OAI.Analysis.Calculus.Quaternion.outer (physicalVector (fun b =>
        OAI.Analysis.Calculus.Current.complexK (star (OAI.Analysis.Calculus.Current.phaseRow (OAI.Analysis.Calculus.Current.ratio (physicalToNullCurrentPoint d x).2) b)))) := by
  rw [physicalBackground_hessian d x hx, OAI.Analysis.Calculus.Current.backgroundHessian_formula _ hx,
    physicalMatrix_smul, physicalMatrix_outer]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Geometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
open scoped Matrix

theorem physicalFullDefining_eq_null (d : ℕ) (a : ℝ) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a =
      fun x => OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 := by
  funext x
  rw [physicalToNullCurrentPoint_imaginary]
  rfl

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Time
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix

theorem nullRotation_time_entry {d : ℕ} (M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    (matrixConjugationCLM (nullRotation d) (nullMatrixReindex d M) 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent M := by
  have hs : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let N : Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) := nullMatrixReindex d M
  change (((OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * N * OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d)) 0 0).re = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp [
    nullRotation, Fin.sum_univ_succ, OAI.Analysis.PDE.Dirichlet.realLift_apply,
    N, nullMatrixReindex_apply, OAI.Analysis.Calculus.Current.timeComponent]
  simp only [← mul_assoc, ← pow_two, hs]
  ring

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_LatticeCurrent
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

attribute [local instance] OAI.Analysis.PDE.Concentration.instNormedAddCommGroupMatrixQuaternionRealOfFintype_solutions_1
attribute [local instance] OAI.Analysis.PDE.Concentration.instNormedSpaceRealMatrixQuaternion_solutions_1
theorem contDiffAt_physicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalToNullCurrentPoint d x ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (physicalLatticeCurrent R h a κ cR cI v) x := by
  apply contDiffAt_rotatedCurrent
  apply contDiffAt_nullIndexedCurrent
  exact latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v _ hx

theorem physicalLatticeCurrent_time_entry {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (physicalLatticeCurrent R h a κ cR cI v x 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2) :=
  nullRotation_time_entry _

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Phase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

theorem phaseComplex_eq_exp {d : ℕ} (cR cI : ℝ) (L x : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    OAI.Analysis.Calculus.Current.phaseComplex cR cI L x = (cR + cI * Complex.I) *
      Complex.exp ((OAI.Analysis.Calculus.Current.phaseArgument L x : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [OAI.Analysis.Calculus.Current.phaseComplex, OAI.Analysis.Calculus.Current.phaseF, OAI.Analysis.Calculus.Current.phaseG, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Gaussian
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialFramePi_apply _root_.OAI.Analysis.PDE.Concentration.spatialPiCoordinates_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

theorem norm_packetSpatialFrequency {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (v : Fin d → ℝ) :
    ‖packetSpatialFrequency κ v‖ = κ * (1 + (∑ j, v j * v j) / 2) / Real.sqrt 2 := by
  have hs : 0 ≤ ∑ j, v j * v j := Finset.sum_nonneg (fun j _ => mul_self_nonneg _)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum : (∑ j, (κ * v j) ^ 2) = κ ^ 2 * (∑ j, v j * v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  change ‖κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2‖ ^ 2 +
    (∑ j, ‖κ * v j‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hsum, div_pow, div_pow, hsq]
  ring

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Input_Integrability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff Matrix Matrix.Norms.Elementwise

theorem isCompact_closedPhysicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    IsCompact (closedPhysicalSpatialCell R) :=
  isCompact_Icc.image ((spatialCellMap R).continuous.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm.continuous)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CellBoundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialFramePi_apply _root_.OAI.Analysis.PDE.Concentration.spatialPiCoordinates_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current

/-- The closed physical cell used by Green's formula and the half-open
Fourier cell differ only on a null set, for every rotated full lattice. -/
theorem physicalSpatialCell_ae_eq_closed {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    physicalSpatialCell R =ᵐ[volume] closedPhysicalSpatialCell R := by
  let e : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d :=
    R.trans ((LinearEquiv.smulOfNeZero ℝ (OAI.Analysis.Calculus.Current.SpatialSpace d) 100 (by norm_num)).toContinuousLinearEquiv)
  have he (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : e x = spatialCellMap R x := rfl
  have hq := (PiLp.volume_preserving_ofLp (Option (Fin d))).quasiMeasurePreserving.comp
    (Measure.ContinuousLinearMap.quasiMeasurePreserving volume e.symm.toContinuousLinearMap
      e.symm.toLinearEquiv.isUnit_det'.ne_zero)
  have hraw : {q : Option (Fin d) → ℝ | ∀ i, q i ∈ Ioc 0 1} =ᵐ[volume]
      Icc (0 : Option (Fin d) → ℝ) 1 := by
    simpa [MeasureTheory.volume_pi, Set.pi, Pi.zero_apply, Pi.one_apply] using
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Option (Fin d) => (volume : Measure ℝ))
        (f := 0) (g := 1))
  filter_upwards [hq.ae hraw] with x hx
  apply propext
  have hleft : x ∈ physicalSpatialCell R ↔ ∀ i, (e.symm x) i ∈ Ioc 0 1 := by
    change x ∈ e '' spatialUnitCell d ↔ _
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [e.symm_apply_apply, spatialUnitCell, Set.mem_ofPred_eq] using hy
    · intro hy
      exact ⟨e.symm x, hy, e.apply_symm_apply x⟩
  have hright : x ∈ closedPhysicalSpatialCell R ↔ (e.symm x).ofLp ∈ Icc 0 1 := by
    constructor
    · rintro ⟨q, hq, hqx⟩
      have hh : e.symm x = spatialFromCoordinates q := by
        rw [← hqx]
        exact e.symm_apply_apply _
      rw [hh]
      exact hq
    · intro hx
      refine ⟨(e.symm x).ofLp, hx, ?_⟩
      exact e.apply_symm_apply x
  exact hleft.trans ((iff_of_eq hx).trans hright.symm)

theorem integral_closedPhysicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ) :
    (∫ x in closedPhysicalSpatialCell R, f x) = ∫ x in physicalSpatialCell R, f x :=
  setIntegral_congr_set (physicalSpatialCell_ae_eq_closed R).symm

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CompactMixing
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem compact_integral_le_ball_sum {A : Set E} (hA : IsCompact A)
    {f : E → ℝ} (hf : Continuous f) {s : ℝ} (S : Finset E)
    (hcover : A ⊆ ⋃ z ∈ S, closedBall z s)
    (hn : ∀ z ∈ S, ∀ y ∈ closedBall z s, 0 ≤ f y) :
    (∫ y in A, f y) ≤ ∑ z ∈ S, ∫ y in closedBall z s, f y := by
  classical
  have hi (z : E) : Integrable ((closedBall z s).indicator f) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall z s))
  have hnonneg (z : E) (hz : z ∈ S) (y : E) : 0 ≤ (closedBall z s).indicator f y := by
    by_cases hy : y ∈ closedBall z s
    · simpa only [indicator_of_mem hy] using hn z hz y hy
    · simp only [indicator_of_notMem hy, le_refl]
  have hpoint (y : E) : A.indicator f y ≤ ∑ z ∈ S, (closedBall z s).indicator f y := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
      calc
        f y = (closedBall z s).indicator f y := (indicator_of_mem hyz f).symm
        _ ≤ ∑ w ∈ S, (closedBall w s).indicator f y :=
          Finset.single_le_sum (fun w hw => hnonneg w hw y) hz
    · rw [indicator_of_notMem hy]
      exact Finset.sum_nonneg (fun z hz => hnonneg z hz y)
  have hh := integral_mono
    ((integrable_indicator_iff hA.measurableSet).mpr (hf.continuousOn.integrableOn_compact hA))
    (MeasureTheory.integrable_finsetSum S (fun z _ => hi z)) hpoint
  rw [integral_indicator hA.measurableSet, MeasureTheory.integral_finsetSum S (fun z _ => hi z)] at hh
  simpa only [integral_indicator measurableSet_closedBall] using hh

/-- A nonnegative superharmonic function controls its whole compact connected
region in L¹ from any point of that region. The constant is constructed from
positive local means, finite chains, and a finite ball cover. -/
theorem exists_uniform_compact_volume_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiff ℝ 2 f →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, (∫ y in φ '' K, f y) ≤ M * f x := by
  classical
  have hA : IsCompact (φ '' K) := hK.image_of_continuousOn hφ
  obtain ⟨S, hSA, hS, hcover⟩ := hA.elim_finite_subcover_image
    (b := φ '' K) (c := fun z => ball z s) (fun _ _ => isOpen_ball)
    (fun z hz => mem_iUnion₂.mpr ⟨z, hz, mem_ball_self hs⟩)
  obtain ⟨M, hM, hmix⟩ := exists_uniform_compact_ball_mixing hK hc hφ hs
  refine ⟨(hS.toFinset.card : ℝ) * M + 1, by positivity, ?_⟩
  intro f hf hn hΔ x hx
  have hfx : 0 ≤ f x := hn x hx x (mem_closedBall_self (by positivity))
  have hh := compact_integral_le_ball_sum hA hf.continuous hS.toFinset
    (fun y hy => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
      exact mem_iUnion₂.mpr ⟨z, hS.mem_toFinset.mpr hz, ball_subset_closedBall hyz⟩)
    (fun z hz y hy => hn z (hSA (hS.mem_toFinset.mp hz)) y
      (closedBall_subset_closedBall (by linarith) hy))
  have hb : (∑ z ∈ hS.toFinset, ∫ y in closedBall z s, f y) ≤
      (hS.toFinset.card : ℝ) * (M * f x) := by
    calc
      _ ≤ ∑ _z ∈ hS.toFinset, M * f x := Finset.sum_le_sum (fun z hz =>
        hmix f hf hn hΔ x hx z (hSA (hS.mem_toFinset.mp hz)))
      _ = _ := by simp
  nlinarith [hh.trans hb]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_TimeWeight
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set
open scoped ContDiff

theorem contDiff_cylinderTimeWeight : ContDiff ℝ ∞ cylinderTimeWeight :=
  Real.contDiff_cos.comp (contDiff_id.div_const 10)

theorem contDiff_cylinderTimeWeightDeriv : ContDiff ℝ ∞ cylinderTimeWeightDeriv :=
  ((Real.contDiff_sin.comp (contDiff_id.div_const 10)).neg).div_const 10

theorem hasDerivAt_cylinderTimeWeight (t : ℝ) :
    HasDerivAt cylinderTimeWeight (cylinderTimeWeightDeriv t) t := by
  refine ((Real.hasDerivAt_cos (t / 10)).comp t ((hasDerivAt_id t).div_const 10)).congr_deriv (Eq.symm ?_)
  · dsimp [cylinderTimeWeightDeriv] <;> ring

theorem hasDerivAt_cylinderTimeWeightDeriv (t : ℝ) :
    HasDerivAt cylinderTimeWeightDeriv (-cylinderTimeWeight t / 100) t := by
  refine ((((Real.hasDerivAt_sin (t / 10)).comp t ((hasDerivAt_id t).div_const 10)).neg).div_const 10).congr_deriv (Eq.symm ?_)
  · dsimp [cylinderTimeWeight] <;> ring

theorem cylinderTimeWeight_end :
    cylinderTimeWeight cylinderTimeEnd = 0 ∧ cylinderTimeWeight (-cylinderTimeEnd) = 0 := by
  have h : cylinderTimeEnd / 10 = Real.pi / 2 := by dsimp [cylinderTimeEnd] <;> ring
  simp [cylinderTimeWeight, neg_div, h]

theorem cylinderTimeWeightDeriv_end :
    cylinderTimeWeightDeriv cylinderTimeEnd = -(1 / 10 : ℝ) ∧
      cylinderTimeWeightDeriv (-cylinderTimeEnd) = (1 / 10 : ℝ) := by
  have h : cylinderTimeEnd / 10 = Real.pi / 2 := by dsimp [cylinderTimeEnd] <;> ring
  simp [cylinderTimeWeightDeriv, neg_div, h]

theorem cylinderTimeWeight_nonneg {t : ℝ}
    (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) : 0 ≤ cylinderTimeWeight t := by
  apply Real.cos_nonneg_of_mem_Icc
  dsimp [cylinderTimeEnd] at ht
  constructor <;> linarith [ht.1, ht.2]

/-- Exact integration by parts. Nonnegativity at the two time faces leaves
the desired favorable sign in the radial differential inequality. -/
theorem cylinderTimeWeight_second_deriv_integral {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    (∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
      cylinderTimeWeight t * deriv (deriv g) t) =
      (g cylinderTimeEnd + g (-cylinderTimeEnd)) / 10 -
        (∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t) / 100 := by
  have hgd : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1) |>.mp hg).2.2
  have hgdd : Continuous (deriv (deriv g)) :=
    (contDiff_succ_iff_deriv (n := 0) |>.mp hgd).2.2.continuous
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -cylinderTimeEnd) (b := cylinderTimeEnd)
    contDiff_cylinderTimeWeight.continuous.continuousOn hgd.continuous.continuousOn
    (fun t _ => hasDerivAt_cylinderTimeWeight t)
    (fun t _ => (hgd.differentiable (by norm_num) t).hasDerivAt)
    (contDiff_cylinderTimeWeightDeriv.continuous.intervalIntegrable _ _)
    (hgdd.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -cylinderTimeEnd) (b := cylinderTimeEnd)
    contDiff_cylinderTimeWeightDeriv.continuous.continuousOn hg.continuous.continuousOn
    (fun t _ => hasDerivAt_cylinderTimeWeightDeriv t)
    (fun t _ => (hg.differentiable (by norm_num) t).hasDerivAt)
    (((contDiff_cylinderTimeWeight.continuous.neg).div_const 100).intervalIntegrable _ _)
    (hgd.continuous.intervalIntegrable _ _)
  rw [h1, h2, cylinderTimeWeight_end.1, cylinderTimeWeight_end.2,
    cylinderTimeWeightDeriv_end.1, cylinderTimeWeightDeriv_end.2]
  have he : (fun t => -cylinderTimeWeight t / 100 * g t) =
      (fun t => (-1 / 100 : ℝ) * (cylinderTimeWeight t * g t)) := by funext t; ring
  rw [he, intervalIntegral.integral_const_mul]
  ring

theorem cylinderTimeWeight_second_deriv_lower {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hleft : 0 ≤ g (-cylinderTimeEnd)) (hright : 0 ≤ g cylinderTimeEnd) :
    -(∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t) / 100 ≤
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (deriv g) t := by
  rw [cylinderTimeWeight_second_deriv_integral hg]
  linarith

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Average
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff

theorem cylinderTimeEnd_pos : 0 < cylinderTimeEnd := by
  dsimp [cylinderTimeEnd]
  positivity

theorem contDiff_cylinderAverage {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cylinderAverage f) := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      cylinderTimeWeight p.2 * cylinderAngularAverage f p.2 p.1) :=
    (contDiff_cylinderTimeWeight.comp contDiff_snd).mul
      ((contDiff_cylinderAngularAverage hf).comp (contDiff_snd.prodMk contDiff_fst))
  exact contDiff_intervalAverage hA (by linarith [cylinderTimeEnd_pos])

theorem cylinderAngularAverage_nonneg {f : CylinderSpace → ℝ} {t r : ℝ}
    (hf : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ)) :
    0 ≤ cylinderAngularAverage f t r :=
  intervalIntegral.integral_nonneg (by positivity) hf

theorem cylinderAverage_nonneg {f : CylinderSpace → ℝ} {r : ℝ}
    (hf : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ)) :
    0 ≤ cylinderAverage f r := by
  apply intervalIntegral.integral_nonneg (by linarith [cylinderTimeEnd_pos])
  intro t ht
  exact mul_nonneg (cylinderTimeWeight_nonneg ht) (cylinderAngularAverage_nonneg (hf t ht))

theorem cylinderAverage_first_deriv {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (cylinderAverage f) r =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) :=
    (contDiff_cylinderAngularAverage hf).comp (contDiff_snd.prodMk contDiff_fst)
  exact deriv_weighted_intervalAverage hA contDiff_cylinderTimeWeight
    (by linarith [cylinderTimeEnd_pos]) r

theorem cylinderAverage_second_deriv {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (deriv (cylinderAverage f)) r =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) :=
    (contDiff_cylinderAngularAverage hf).comp (contDiff_snd.prodMk contDiff_fst)
  exact second_deriv_weighted_intervalAverage hA contDiff_cylinderTimeWeight
    (by linarith [cylinderTimeEnd_pos]) r

/-- The radial inequality is derived from the genuine three-dimensional
Laplacian and from nonnegative values on the two time faces. -/
theorem cylinderAverage_radialHelmholtz_nonpos {f : CylinderSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : r ≠ 0)
    (hΔ : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0)
    (hleft : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint (-cylinderTimeEnd) r θ))
    (hright : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint cylinderTimeEnd r θ)) :
    radialHelmholtz (cylinderAverage f) r ≤ 0 := by
  have hA := contDiff_cylinderAngularAverage hf
  have hswap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) :=
    hA.comp (contDiff_snd.prodMk contDiff_fst)
  have hA1 : Continuous (fun t => deriv (fun s => cylinderAngularAverage f t s) r) :=
    continuous_firstPartial_slice hswap r
  have hA2 : Continuous (fun t => deriv (deriv (fun s => cylinderAngularAverage f t s)) r) :=
    continuous_secondPartial_slice hswap r
  have hAt : ContDiff ℝ ∞ (fun t => cylinderAngularAverage f t r) :=
    hA.comp (contDiff_id.prodMk contDiff_const)
  have hAt2 : Continuous (deriv (deriv (fun t => cylinderAngularAverage f t r))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hAt).2).2.continuous
  have hpoint : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        deriv (fun s => cylinderAngularAverage f t s) r / r ≤
          -deriv (deriv (fun s => cylinderAngularAverage f s r)) t := by
    intro t ht
    have hn := intervalIntegral.integral_nonneg (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun θ hθ => neg_nonneg.mpr (hΔ t ht θ hθ))
    rw [intervalIntegral.integral_neg] at hn
    have he := cylinderAngularAverage_laplacian hf t r hr
    linarith
  have hweight := contDiff_cylinderTimeWeight.continuous
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith [cylinderTimeEnd_pos] : -cylinderTimeEnd ≤ cylinderTimeEnd)
    ((hweight.mul (hA2.add (hA1.div_const r))).intervalIntegrable _ _)
    ((hweight.mul hAt2.neg).intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_left (hpoint t ht) (cylinderTimeWeight_nonneg ht))
  have heleft : (fun t => cylinderTimeWeight t *
      (deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        deriv (fun s => cylinderAngularAverage f t s) r / r)) =
      (fun t => cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        (cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r) / r) := by
    funext t; ring
  have heright : (fun t => cylinderTimeWeight t *
      -deriv (deriv (fun s => cylinderAngularAverage f s r)) t) =
      (fun t => -(cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f s r)) t)) := by
    funext t; ring
  simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply] at hmono
  rw [heleft, heright, intervalIntegral.integral_add
    (f := fun t => cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r)
    (g := fun t => (cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r) / r)
    ((hweight.mul hA2).intervalIntegrable _ _)
    (((hweight.mul hA1).div_const r).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_neg,
    ← cylinderAverage_second_deriv hf, ← cylinderAverage_first_deriv hf] at hmono
  have htime := cylinderTimeWeight_second_deriv_lower (hAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (cylinderAngularAverage_nonneg hleft) (cylinderAngularAverage_nonneg hright)
  change -(cylinderAverage f r) / 100 ≤ _ at htime
  dsimp [radialHelmholtz]
  linarith

theorem cylinderAverage_logarithmic_lower {f : CylinderSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hnonneg : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ))
    (hΔ : ∀ r ∈ Ioo a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0) :
    cylinderAverage f a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤
      cylinderAverage f 1 := by
  have ha3 : a ≤ 3 := by linarith
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  apply radialHelmholtz_unit_lower ha ha1 (contDiff_cylinderAverage hf).continuous.continuousOn
    ((contDiff_cylinderAverage hf).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffOn
  · intro r hr
    exact cylinderAverage_radialHelmholtz_nonpos hf (ha.trans hr.1).ne' (hΔ r hr)
      (hnonneg r (Ioo_subset_Icc_self hr) _ ⟨le_rfl, htime⟩)
      (hnonneg r (Ioo_subset_Icc_self hr) _ ⟨htime, le_rfl⟩)
  · exact cylinderAverage_nonneg (hnonneg a ⟨le_rfl, ha3⟩)
  · exact cylinderAverage_nonneg (hnonneg 3 ⟨ha3, le_rfl⟩)

theorem cylinderAverage_congr {f g : CylinderSpace → ℝ} {r : ℝ}
    (he : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), f (cylinderPoint t r θ) = g (cylinderPoint t r θ)) :
    cylinderAverage f r = cylinderAverage g r := by
  unfold cylinderAverage cylinderAngularAverage
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith [cylinderTimeEnd_pos] : -cylinderTimeEnd ≤ cylinderTimeEnd)] at ht
  dsimp only
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
  exact he t ht θ hθ

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Coordinates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set

theorem cylinderCartesianEquiv_apply (x : CylinderSpace) :
    cylinderCartesianEquiv x = (x 0, x 1, x 2) := by
  rfl

theorem cylinderCartesianEquiv_point (t r θ : ℝ) :
    cylinderCartesianEquiv (cylinderPoint t r θ) = (t, r * Real.cos θ, r * Real.sin θ) := by
  rw [cylinderCartesianEquiv_apply]
  simp [cylinderPoint, cylinderRadial, cylinderAxis, EuclideanSpace.basisFun_apply]

theorem cylinderCartesianEquiv_measurePreserving : MeasurePreserving cylinderCartesianEquiv := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  exact h3.comp (h2.comp h1)

theorem cylinderAngularAverage_eq_centered (f : CylinderSpace → ℝ) (t r : ℝ) :
    cylinderAngularAverage f t r = ∫ θ in (-Real.pi)..Real.pi, f (cylinderPoint t r θ) := by
  have hp : Function.Periodic (fun θ => f (cylinderPoint t r θ)) (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [cylinderPoint_add_two_pi]
  have he := hp.intervalIntegral_add_eq 0 (-Real.pi)
  have he' : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [zero_add, he', cylinderAngularAverage] using he

theorem cylinderCartesianEquiv_symm_apply (p : ℝ × ℝ × ℝ) :
    cylinderCartesianEquiv.symm p = p.1 • cylinderAxis 0 +
      p.2.1 • cylinderAxis 1 + p.2.2 • cylinderAxis 2 := by
  apply cylinderCartesianEquiv.injective
  simp [cylinderCartesianEquiv_apply, cylinderAxis, EuclideanSpace.basisFun_apply]

theorem continuous_cylinderCartesianEquiv_symm : Continuous cylinderCartesianEquiv.symm := by
  simp_rw [show (fun p => cylinderCartesianEquiv.symm p) =
      (fun p : ℝ × ℝ × ℝ => p.1 • cylinderAxis 0 + p.2.1 • cylinderAxis 1 + p.2.2 • cylinderAxis 2) by
    funext p; exact cylinderCartesianEquiv_symm_apply p]
  fun_prop

theorem cylinderComplexEquiv_apply (x : CylinderSpace) :
    cylinderComplexEquiv x = (x 0, (x 1 : ℂ) + (x 2 : ℂ) * Complex.I) := by
  apply Prod.ext
  · rfl
  · apply Complex.ext
    · change x 1 = ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I).re
      simp
    · change x 2 = ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I).im
      simp

theorem cylinderComplexEquiv_measurePreserving : MeasurePreserving cylinderComplexEquiv :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_real_prod.symm).comp
    cylinderCartesianEquiv_measurePreserving

theorem cylinderComplexEquiv_symm_apply (t : ℝ) (z : ℂ) :
    cylinderComplexEquiv.symm (t, z) = cylinderCartesianEquiv.symm (t, z.re, z.im) := rfl

theorem continuous_cylinderComplexEquiv_symm : Continuous cylinderComplexEquiv.symm :=
  continuous_cylinderCartesianEquiv_symm.comp
    (continuous_fst.prodMk ((Complex.continuous_re.comp continuous_snd).prodMk
      (Complex.continuous_im.comp continuous_snd)))

theorem cylinderComplexEquiv_symm_polar (t r θ : ℝ) :
    cylinderComplexEquiv.symm (t, Complex.polarCoord.symm (r, θ)) = cylinderPoint t r θ := by
  rw [cylinderComplexEquiv_symm_apply]
  apply cylinderCartesianEquiv.injective
  simp [cylinderCartesianEquiv_point, Complex.polarCoord_symm_apply,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem cylinderComplexEquiv_point (t r θ : ℝ) :
    cylinderComplexEquiv (cylinderPoint t r θ) = (t, Complex.polarCoord.symm (r, θ)) := by
  rw [← cylinderComplexEquiv_symm_polar t r θ, MeasurableEquiv.apply_symm_apply]

theorem cylinderComplexCoordinate_dist_le (x y : CylinderSpace) :
    dist (cylinderComplexEquiv x).2 (cylinderComplexEquiv y).2 ≤ 2 * dist x y := by
  have h := Complex.norm_le_abs_re_add_abs_im ((cylinderComplexEquiv x).2 - (cylinderComplexEquiv y).2)
  have h1 := PiLp.norm_apply_le (x - y) (1 : Fin 3)
  have h2 := PiLp.norm_apply_le (x - y) (2 : Fin 3)
  simp only [cylinderComplexEquiv_apply, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero,
    add_zero, zero_add, mul_one, PiLp.sub_apply, Real.norm_eq_abs] at h h1 h2
  rw [dist_eq_norm, dist_eq_norm, cylinderComplexEquiv_apply, cylinderComplexEquiv_apply]
  linarith

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_PolarIntegral
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter

theorem complex_annulus_integral {f : ℂ → ℝ} (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, f z) =
      ∫ r in a..b, r * ∫ θ in (-Real.pi)..Real.pi, f (Complex.polarCoord.symm (r, θ)) := by
  classical
  let A : Set ℂ := {z | ‖z‖ ∈ Icc a b}
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b}
  let g : ℝ × ℝ → ℝ := fun p => p.1 * f (Complex.polarCoord.symm p)
  have hAm : MeasurableSet A := measurableSet_Icc.preimage continuous_norm.measurable
  have hTm : MeasurableSet T := measurableSet_Icc.preimage measurable_fst
  have hg : Continuous g := by
    apply continuous_fst.mul
    apply hf.comp
    change Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hpull : (fun p : ℝ × ℝ => p.1 • A.indicator f (Complex.polarCoord.symm p)) =ᵐ[
      volume.restrict polarCoord.target] T.indicator g := by
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    have hpos : 0 < p.1 := hp.1
    have he : Complex.polarCoord.symm p ∈ A ↔ p ∈ T := by
      simp only [A, T, Set.mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hpos]
    by_cases hpt : p ∈ T
    · simp only [indicator_of_mem hpt, indicator_of_mem (he.mpr hpt), smul_eq_mul, g]
    · simp only [indicator_of_notMem hpt, indicator_of_notMem (mt he.mp hpt), smul_zero]
  have hset : polarCoord.target ∩ T = Icc a b ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    change ((0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi) ∧ p.1 ∈ Icc a b) ↔
      p.1 ∈ Icc a b ∧ p.2 ∈ Ioo (-Real.pi) Real.pi
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨ha.trans_le h.1.1, h.2⟩, h.1⟩
  have hgi : IntegrableOn g (Icc a b ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono_right Ioo_subset_Icc_self)
  calc
    _ = ∫ z, A.indicator f z := (integral_indicator hAm).symm
    _ = ∫ p in polarCoord.target, p.1 • A.indicator f (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in polarCoord.target, T.indicator g p := integral_congr_ae hpull
    _ = ∫ p in Icc a b ×ˢ Ioo (-Real.pi) Real.pi, g p := by
      rw [setIntegral_indicator hTm, hset]
    _ = ∫ r in Icc a b, ∫ θ in Ioo (-Real.pi) Real.pi, g (r, θ) := setIntegral_prod g hgi
    _ = ∫ r in a..b, r * ∫ θ in (-Real.pi)..Real.pi, f (Complex.polarCoord.symm (r, θ)) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      apply intervalIntegral.integral_congr
      intro r _
      change (∫ θ in Ioo (-Real.pi) Real.pi, r * f (Complex.polarCoord.symm (r, θ))) = _
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Volume
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set

theorem cylinderPoint_mem_shell {t₀ t₁ a b t r θ : ℝ}
    (ht : t ∈ Icc t₀ t₁) (hr : r ∈ Icc a b) (hr0 : 0 ≤ r) :
    cylinderPoint t r θ ∈ cylinderShell t₀ t₁ a b := by
  change cylinderComplexEquiv (cylinderPoint t r θ) ∈ Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}
  rw [cylinderComplexEquiv_point]
  exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_nonneg hr0] using hr⟩

theorem isCompact_complexAnnulus (a b : ℝ) : IsCompact {z : ℂ | ‖z‖ ∈ Icc a b} := by
  apply (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm)
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2

theorem isCompact_cylinderShell (t₀ t₁ a b : ℝ) : IsCompact (cylinderShell t₀ t₁ a b) := by
  have he : cylinderShell t₀ t₁ a b = cylinderComplexEquiv.symm ''
      (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}) := by
    exact (cylinderComplexEquiv.toEquiv.image_symm_eq_preimage _).symm
  rw [he]
  exact (isCompact_Icc.prod (isCompact_complexAnnulus a b)).image continuous_cylinderComplexEquiv_symm

theorem cylinderShell_integral {f : CylinderSpace → ℝ} (hf : Continuous f)
    {t₀ t₁ a b : ℝ} (ht : t₀ ≤ t₁) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in cylinderShell t₀ t₁ a b, f x) =
      ∫ t in t₀..t₁, ∫ r in a..b, r * cylinderAngularAverage f t r := by
  let F : ℝ × ℂ → ℝ := fun p => f (cylinderComplexEquiv.symm p)
  have hF : Continuous F := hf.comp continuous_cylinderComplexEquiv_symm
  have hi : IntegrableOn F (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_complexAnnulus a b))
  have he := cylinderComplexEquiv_measurePreserving.setIntegral_preimage_emb
    cylinderComplexEquiv.measurableEmbedding F (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b})
  have he' : (∫ x in cylinderShell t₀ t₁ a b, f x) =
      ∫ p in Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}, F p := by
    simpa only [F, cylinderShell, MeasurableEquiv.symm_apply_apply] using he
  have hp : (∫ p in Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}, F p) =
      ∫ t in Icc t₀ t₁, ∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, F (t, z) := setIntegral_prod F hi
  rw [he', hp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hFt : Continuous (fun z : ℂ => F (t, z)) := hF.comp (continuous_const.prodMk continuous_id)
  rw [complex_annulus_integral hFt ha hab]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  congr 1
  rw [cylinderAngularAverage_eq_centered]
  apply intervalIntegral.integral_congr
  intro θ _
  exact congrArg f (cylinderComplexEquiv_symm_polar t r θ)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LocalMixing
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Local version of compact-region mixing. The extension away from the
region is constructed and plays no role in the superharmonic assumptions. -/
theorem exists_uniform_local_compact_volume_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s)
    {U : Set E} (hU : IsOpen U)
    (hdom : ∀ x ∈ φ '' K, closedBall x (7 * s) ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiffOn ℝ ∞ f U →
      (∀ y ∈ U, 0 ≤ f y) → (∀ y ∈ U, Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, (∫ y in φ '' K, f y) ≤ M * f x := by
  obtain ⟨M, hM, hmix⟩ := exists_uniform_compact_volume_mixing hK hc hφ hs
  refine ⟨M, hM, ?_⟩
  intro f hf hn hΔ
  let A := φ '' K
  let B := (fun p : E × E => p.1 + p.2) '' (A ×ˢ closedBall (0 : E) (7 * s))
  have hA : IsCompact A := hK.image_of_continuousOn hφ
  have hB : IsCompact B := (hA.prod (isCompact_closedBall 0 (7 * s))).image
    (continuous_fst.add continuous_snd)
  have hBU : B ⊆ U := by
    rintro y ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    apply hdom x hx
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hB.isClosed hU hBU hf
  have hball {x y : E} (hx : x ∈ A) (hy : y ∈ closedBall x (7 * s)) : y ∈ B := by
    refine ⟨(x, y - x), ⟨hx, ?_⟩, ?_⟩
    · simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hy
    · simp
  have hAB : A ⊆ B := fun x hx => hball hx (mem_closedBall_self (by positivity))
  have hbound := hmix F (hF.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (fun x hx y hy => by rw [(he y (hball hx hy)).self_of_nhds]; exact hn y (hdom x hx hy))
    (fun x hx y hy => by
      rw [(laplacian_congr_nhds (he y (hball hx hy))).self_of_nhds]
      exact hΔ y (hdom x hx hy))
  have hint : (∫ y in A, F y) = ∫ y in A, f y :=
    setIntegral_congr_fun hA.measurableSet (fun y hy => (he y (hAB hy)).self_of_nhds)
  intro x hx
  have hh := hbound x hx
  change (∫ y in A, F y) ≤ M * F x at hh
  rw [hint, (he x (hAB hx)).self_of_nhds] at hh
  exact hh

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_OuterRegion
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff

theorem cylinderShell_eq_image {t₀ t₁ a b : ℝ} (ha : 0 ≤ a) :
    cylinderShell t₀ t₁ a b =
      (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) ''
        (Icc t₀ t₁ ×ˢ (Icc a b ×ˢ Icc (-Real.pi) Real.pi)) := by
  ext x
  constructor
  · intro hx
    let z := (cylinderComplexEquiv x).2
    refine ⟨((cylinderComplexEquiv x).1, ‖z‖, Complex.arg z), ?_, ?_⟩
    · exact ⟨hx.1, hx.2, (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
    · apply cylinderComplexEquiv.injective
      rw [cylinderComplexEquiv_point]
      apply Prod.ext
      · rfl
      · change Complex.polarCoord.symm (‖z‖, Complex.arg z) = z
        simpa only [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
          using Complex.norm_mul_cos_add_sin_mul_I z
  · rintro ⟨⟨t, r, θ⟩, ⟨ht, hr, hθ⟩, rfl⟩
    change cylinderComplexEquiv (cylinderPoint t r θ) ∈
      Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}
    rw [cylinderComplexEquiv_point]
    exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm,
      abs_of_nonneg (ha.trans hr.1)] using hr⟩

theorem continuous_cylinderComplexCoordinate : Continuous (fun x => (cylinderComplexEquiv x).2) := by
  simp only [cylinderComplexEquiv_apply]
  fun_prop

theorem isOpen_outerAnnulus : IsOpen outerAnnulus :=
  isOpen_Ioo.preimage continuous_cylinderComplexCoordinate.norm

theorem outerShell_ball_subset {t₀ t₁ : ℝ} {x : CylinderSpace}
    (hx : x ∈ cylinderShell t₀ t₁ 1 2) : closedBall x (7 * (1 / 64)) ⊆ outerAnnulus := by
  intro y hy
  have hxy := cylinderComplexCoordinate_dist_le y x
  have hnorm := abs_norm_sub_norm_le ((cylinderComplexEquiv y).2) ((cylinderComplexEquiv x).2)
  have hd : dist y x ≤ 7 * (1 / 64) := hy
  rw [← dist_eq_norm] at hnorm
  have hlo : (1 : ℝ) ≤ ‖(cylinderComplexEquiv x).2‖ := hx.2.1
  have hhi : ‖(cylinderComplexEquiv x).2‖ ≤ (2 : ℝ) := hx.2.2
  change 1 / 2 < ‖(cylinderComplexEquiv y).2‖ ∧ ‖(cylinderComplexEquiv y).2‖ < 4
  constructor <;> linarith [(abs_le.mp hnorm).1, (abs_le.mp hnorm).2]

/-- Uniform outer-annulus mixing, with no probabilistic or Harnack premise.
The constant depends only on the fixed time interval. -/
theorem exists_outerShell_mixing_constant (t₀ t₁ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : CylinderSpace → ℝ, ContDiffOn ℝ ∞ f outerAnnulus →
      (∀ y ∈ outerAnnulus, 0 ≤ f y) → (∀ y ∈ outerAnnulus, Δ f y ≤ 0) →
      ∀ x ∈ cylinderShell t₀ t₁ 1 2,
        (∫ y in cylinderShell t₀ t₁ 1 2, f y) ≤ M * f x := by
  let K : Set (ℝ × ℝ × ℝ) := Icc t₀ t₁ ×ˢ (Icc 1 2 ×ˢ Icc (-Real.pi) Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hconv : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have he := cylinderShell_eq_image (t₀ := t₀) (t₁ := t₁) (a := 1) (b := 2) (by norm_num)
  obtain ⟨M, hM, hm⟩ := exists_uniform_local_compact_volume_mixing hK hconv
    contDiff_cylinderPoint.continuous.continuousOn (show (0 : ℝ) < 1 / 64 by norm_num)
    isOpen_outerAnnulus (fun x hx => outerShell_ball_subset (by rw [he]; exact hx))
  refine ⟨M, hM, ?_⟩
  intro f hf hn hΔ x hx
  rw [he] at hx ⊢
  exact hm f hf hn hΔ x hx

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Boundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped Topology

theorem cylinderShell_mem_interior {t₀ t₁ a b : ℝ} {x : CylinderSpace}
    (ht : (cylinderComplexEquiv x).1 ∈ Ioo t₀ t₁)
    (hr : ‖(cylinderComplexEquiv x).2‖ ∈ Ioo a b) :
    x ∈ interior (cylinderShell t₀ t₁ a b) := by
  let S : Set CylinderSpace := {y | (cylinderComplexEquiv y).1 ∈ Ioo t₀ t₁ ∧
    ‖(cylinderComplexEquiv y).2‖ ∈ Ioo a b}
  have htime : Continuous (fun y : CylinderSpace => (cylinderComplexEquiv y).1) := by
    simp only [cylinderComplexEquiv_apply]
    fun_prop
  have hS : IsOpen S := (isOpen_Ioo.preimage htime).inter
    (isOpen_Ioo.preimage continuous_cylinderComplexCoordinate.norm)
  have hsub : S ⊆ cylinderShell t₀ t₁ a b := fun y hy =>
    ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hS.mem_nhds ⟨ht, hr⟩) hsub)

theorem cylinderShell_boundary {t₀ t₁ a b : ℝ} {x : CylinderSpace}
    (hx : x ∈ cylinderShell t₀ t₁ a b) (hi : x ∉ interior (cylinderShell t₀ t₁ a b)) :
    (cylinderComplexEquiv x).1 = t₀ ∨ (cylinderComplexEquiv x).1 = t₁ ∨
      ‖(cylinderComplexEquiv x).2‖ = a ∨ ‖(cylinderComplexEquiv x).2‖ = b := by
  by_cases h0 : (cylinderComplexEquiv x).1 = t₀
  · exact Or.inl h0
  by_cases h1 : (cylinderComplexEquiv x).1 = t₁
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ‖(cylinderComplexEquiv x).2‖ = a
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : ‖(cylinderComplexEquiv x).2‖ = b
  · exact Or.inr (Or.inr (Or.inr h3))
  exact False.elim (hi (cylinderShell_mem_interior
    ⟨lt_of_le_of_ne hx.1.1 (fun h => h0 h.symm), lt_of_le_of_ne hx.1.2 h1⟩
    ⟨lt_of_le_of_ne hx.2.1 (fun h => h2 h.symm), lt_of_le_of_ne hx.2.2 h3⟩))

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_EscapeBarrier
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set
open scoped ContDiff

theorem contDiffOn_cylinderEscapeBarrier (ρ : ℝ) :
    ContDiffOn ℝ ∞ (cylinderEscapeBarrier ρ) (Ioi 0) := by
  have hl : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
    fun r hr => (Real.contDiffAt_log.mpr hr.ne').contDiffWithinAt
  exact (hl.sub contDiffOn_const).add
    (contDiffOn_const.mul ((contDiffOn_id.pow 2).sub contDiffOn_const))

theorem hasDerivAt_cylinderEscapeBarrier (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylinderEscapeBarrier ρ) (cylinderEscapeBarrierDeriv ρ r) r := by
  refine (((Real.hasDerivAt_log hr.ne').sub_const (Real.log ρ)).add
    ((((hasDerivAt_id r).pow 2).sub_const (ρ ^ 2)).const_mul (-Real.log ρ))).congr_deriv (Eq.symm ?_)
  · dsimp [cylinderEscapeBarrierDeriv]
    ring

theorem hasDerivAt_cylinderEscapeBarrierDeriv (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylinderEscapeBarrierDeriv ρ) (-1 / r ^ 2 + 2 * (-Real.log ρ)) r := by
  refine ((((hasDerivAt_id r).inv hr.ne').add
    ((hasDerivAt_id r).const_mul (2 * (-Real.log ρ)))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp [cylinderEscapeBarrierDeriv, one_div]
  · simp

theorem cylinderEscapeBarrier_radial_laplacian (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (cylinderEscapeBarrier ρ)) r + deriv (cylinderEscapeBarrier ρ) r / r =
      4 * (-Real.log ρ) := by
  have he : deriv (cylinderEscapeBarrier ρ) =ᶠ[nhds r] cylinderEscapeBarrierDeriv ρ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    exact (hasDerivAt_cylinderEscapeBarrier ρ hx).deriv
  rw [he.deriv_eq, (hasDerivAt_cylinderEscapeBarrierDeriv ρ hr).deriv,
    (hasDerivAt_cylinderEscapeBarrier ρ hr).deriv]
  dsimp [cylinderEscapeBarrierDeriv]
  field_simp
  ring

theorem cylinderEscapeBarrier_bounds {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr1 : r ≤ 1) :
    0 ≤ cylinderEscapeBarrier ρ r ∧ cylinderEscapeBarrier ρ r ≤ 2 * (-Real.log ρ) := by
  have hr := hρ.trans_le hρr
  have hρ1 := hρr.trans hr1
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1)
  have hloglo := Real.log_le_log hρ hρr
  have hloghi := Real.log_nonpos hr.le hr1
  have hsq : 0 ≤ r ^ 2 - ρ ^ 2 := by nlinarith
  have hsq1 : r ^ 2 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hlo := mul_nonneg hL hsq
  have hhi := mul_le_mul_of_nonneg_left hsq1 hL
  dsimp [cylinderEscapeBarrier]
  constructor <;> nlinarith

theorem cylinderEscapeBarrier_subsolution {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr1 : r ≤ 1) :
    cylinderEscapeBarrier ρ r / 100 ≤
      deriv (deriv (cylinderEscapeBarrier ρ)) r + deriv (cylinderEscapeBarrier ρ) r / r := by
  rw [cylinderEscapeBarrier_radial_laplacian ρ (hρ.trans_le hρr)]
  have hb := (cylinderEscapeBarrier_bounds hρ hρr hr1).2
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le (hρr.trans hr1))
  linarith

theorem cylinderEscapeBarrier_outer_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < cylinderEscapeBarrier ρ 1 := by
  have hL : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hsq : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  simp only [cylinderEscapeBarrier, Real.log_one, zero_sub, one_pow]
  exact add_pos_of_pos_of_nonneg hL (mul_nonneg hL.le hsq)

theorem cylinderEscapeBarrier_double_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Real.log 2 ≤ cylinderEscapeBarrier ρ (2 * ρ) := by
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1.le)
  have hsq : 0 ≤ (2 * ρ) ^ 2 - ρ ^ 2 := by nlinarith [sq_nonneg ρ]
  rw [cylinderEscapeBarrier, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hρ.ne']
  nlinarith [mul_nonneg hL hsq]

theorem cylinderEscapeBarrier_ratio_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Real.log 2 / (2 * (-Real.log ρ)) ≤ cylinderEscapeBarrier ρ (2 * ρ) / cylinderEscapeBarrier ρ 1 := by
  exact div_le_div₀ ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans
    (cylinderEscapeBarrier_double_lower hρ hρ1)) (cylinderEscapeBarrier_double_lower hρ hρ1)
    (cylinderEscapeBarrier_outer_pos hρ hρ1) (cylinderEscapeBarrier_bounds hρ hρ1.le le_rfl).2

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Maximum
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

theorem laplacian_maximum {f : CylinderSpace → ℝ} {K : Set CylinderSpace} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hΔ : ∀ x ∈ interior K, 0 ≤ Δ f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  apply OAI.Analysis.PDE.Dirichlet.maximum_principle (a := fun _ (_ : Fin 3) => (1 : ℝ))
    (v := fun _ => EuclideanSpace.basisFun (Fin 3) ℝ) hK hf
  · intro x hx i
    norm_num
  · intro x hx
    simp only [OrthonormalBasis.norm_eq_one, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  · intro x hx
    have h := hΔ x hx
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)] at h
    simpa only [OAI.Analysis.PDE.Dirichlet.ellipticValue, one_mul, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
  · exact hbd

theorem laplacian_maximum_on {f : CylinderSpace → ℝ} {K U : Set CylinderSpace} {M : ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hΔ : ∀ x ∈ interior K, 0 ≤ Δ f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed hU hKU hf
  have hbound := laplacian_maximum hK (hF.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (fun x hx => by
    rw [(laplacian_congr_nhds (he x (interior_subset hx))).self_of_nhds]
    exact hΔ x hx) (fun x hx hxi => by rw [(he x hx).self_of_nhds]; exact hbd x hx hxi)
  intro x hx
  have h := hbound x hx
  rwa [(he x hx).self_of_nhds] at h

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_LocalCalculus
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

theorem cylinder_laplacian_identity_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (t r θ : ℝ) (hr : r ≠ 0)
    (hp : cylinderPoint t r θ ∈ U) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
      deriv (fun s => f (cylinderPoint t s θ)) r / r +
      deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
      deriv (deriv (fun s => f (cylinderPoint s r θ))) t = Δ f (cylinderPoint t r θ) := by
  obtain ⟨F, V, hF, hV, hpV, _, hEq⟩ := exists_global_contDiff_two_eq_near hU hf hp
  have he : F =ᶠ[nhds (cylinderPoint t r θ)] f := eventuallyEq_of_mem (hV.mem_nhds hpV) hEq
  have her := he.comp_tendsto (hasDerivAt_cylinderPoint_radius t r θ).continuousAt
  have hea := he.comp_tendsto (hasDerivAt_cylinderPoint_angle t r θ).continuousAt
  have het := he.comp_tendsto (hasDerivAt_cylinderPoint_time t r θ).continuousAt
  simp only [Function.comp_def] at her hea het
  have h := cylinder_laplacian_identity hF t r θ hr
  rw [her.deriv.deriv_eq, her.deriv_eq, hea.deriv.deriv_eq, het.deriv.deriv_eq,
    (laplacian_congr_nhds he).self_of_nhds] at h
  exact h

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Separable
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

theorem contDiff_cylinderComplexCoordinate : ContDiff ℝ ∞ (fun x => (cylinderComplexEquiv x).2) := by
  simp only [cylinderComplexEquiv_apply]
  have h₁ : ContDiff ℝ ∞ (fun x : CylinderSpace => x 1) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun x : CylinderSpace => x 2) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const)

theorem isOpen_cylinderAxisComplement : IsOpen cylinderAxisComplement :=
  isOpen_ne_fun contDiff_cylinderComplexCoordinate.continuous continuous_const

theorem contDiffOn_cylinderSeparable {w S : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hS : ContDiffOn ℝ ∞ S (Ioi 0)) :
    ContDiffOn ℝ ∞ (cylinderSeparable w S) cylinderAxisComplement := by
  intro x hx
  have hz : (cylinderComplexEquiv x).2 ≠ 0 := hx
  have hn : ContDiffAt ℝ ∞ (fun y => ‖(cylinderComplexEquiv y).2‖) x :=
    ContDiffAt.norm (𝕜 := ℝ) contDiff_cylinderComplexCoordinate.contDiffAt hz
  have hSc : ContDiffAt ℝ ∞ S ‖(cylinderComplexEquiv x).2‖ :=
    (hS _ (norm_pos_iff.mpr hz)).contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hz))
  have ht : ContDiff ℝ ∞ (fun y : CylinderSpace => y 0) := by fun_prop
  exact ((hw.contDiffAt.comp x ht.contDiffAt).mul (hSc.comp x hn)).contDiffWithinAt

theorem cylinderSeparable_apply (w S : ℝ → ℝ) (t r θ : ℝ) (hr : 0 ≤ r) :
    cylinderSeparable w S (cylinderPoint t r θ) = w t * S r := by
  have ht : (cylinderPoint t r θ) 0 = t := by
    simp [cylinderPoint, cylinderRadial, cylinderAxis, EuclideanSpace.basisFun_apply]
  simp only [cylinderSeparable, ht, cylinderComplexEquiv_point, Complex.norm_polarCoord_symm,
    abs_of_nonneg hr]

theorem laplacian_cylinderSeparable {w S : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hS : ContDiffOn ℝ ∞ S (Ioi 0)) (t r θ : ℝ) (hr : 0 < r) :
    Δ (cylinderSeparable w S) (cylinderPoint t r θ) =
      w t * (deriv (deriv S) r + deriv S r / r) + deriv (deriv w) t * S r := by
  have hp : cylinderPoint t r θ ∈ cylinderAxisComplement := by
    change (cylinderComplexEquiv (cylinderPoint t r θ)).2 ≠ 0
    apply norm_pos_iff.mp
    simpa only [cylinderComplexEquiv_point, Complex.norm_polarCoord_symm, abs_of_pos hr] using hr
  have h := cylinder_laplacian_identity_on isOpen_cylinderAxisComplement
    ((contDiffOn_cylinderSeparable hw hS).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) t r θ hr.ne' hp
  have her : (fun s => cylinderSeparable w S (cylinderPoint t s θ)) =ᶠ[nhds r]
      (fun s => w t * S s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact cylinderSeparable_apply w S t s θ hs.le
  have hea : (fun s => cylinderSeparable w S (cylinderPoint t r s)) = (fun _ => w t * S r) :=
    funext (fun s => cylinderSeparable_apply w S t r s hr.le)
  have het : (fun s => cylinderSeparable w S (cylinderPoint s r θ)) = (fun s => w s * S r) :=
    funext (fun s => cylinderSeparable_apply w S s r θ hr.le)
  rw [her.deriv.deriv_eq, her.deriv_eq, hea, het] at h
  simp only [deriv_const_mul_field', deriv_const_mul_field, deriv_mul_const_field',
    deriv_mul_const_field, deriv_const] at h
  rw [← h]
  ring

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_EscapeFunction
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

theorem cylinderTimeWeight_second_deriv (t : ℝ) :
    deriv (deriv cylinderTimeWeight) t = -cylinderTimeWeight t / 100 := by
  have he : deriv cylinderTimeWeight = cylinderTimeWeightDeriv :=
    funext (fun s => (hasDerivAt_cylinderTimeWeight s).deriv)
  rw [he, (hasDerivAt_cylinderTimeWeightDeriv t).deriv]

theorem contDiffOn_cylinderEscapeFunction (ρ : ℝ) :
    ContDiffOn ℝ ∞ (cylinderEscapeFunction ρ) cylinderAxisComplement :=
  contDiffOn_cylinderSeparable contDiff_cylinderTimeWeight (contDiffOn_cylinderEscapeBarrier ρ)

theorem laplacian_cylinderEscapeFunction_nonneg {ρ : ℝ} (hρ : 0 < ρ)
    {x : CylinderSpace} (hx : x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1) :
    0 ≤ Δ (cylinderEscapeFunction ρ) x := by
  rw [cylinderShell_eq_image hρ.le] at hx
  obtain ⟨⟨t, r, θ⟩, hp, rfl⟩ := hx
  have ht := hp.1
  have hr := hp.2.1
  change 0 ≤ Δ (cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ))
    (cylinderPoint t r θ)
  rw [laplacian_cylinderSeparable contDiff_cylinderTimeWeight
    (contDiffOn_cylinderEscapeBarrier ρ) t r θ (hρ.trans_le hr.1),
    cylinderTimeWeight_second_deriv]
  have h := mul_nonneg (cylinderTimeWeight_nonneg ht)
    (sub_nonneg.mpr (cylinderEscapeBarrier_subsolution hρ hr.1 hr.2))
  nlinarith

/-- The genuine finite-cylinder escape estimate. Its outer-boundary input is
pointwise data, and its conclusion is obtained by the Laplacian maximum principle. -/
theorem cylinder_escape_lower {ρ m : ℝ} {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hρ : 0 < ρ) (hρ2 : 2 * ρ ≤ 1) (hm : 0 ≤ m)
    (hU : IsOpen U)
    (hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1 ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1, 0 ≤ f x)
    (hΔ : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1, Δ f x ≤ 0)
    (houter : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1,
      ‖(cylinderComplexEquiv x).2‖ = 1 → m ≤ f x) (θ : ℝ) :
    m * (Real.log 2 / (2 * (-Real.log ρ))) ≤ f (cylinderPoint 0 (2 * ρ) θ) := by
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1
  let b := cylinderEscapeFunction ρ
  let c := m / cylinderEscapeBarrier ρ 1
  let v : CylinderSpace → ℝ := c • b - f
  have hρ1 : ρ < 1 := by linarith
  have hS := cylinderEscapeBarrier_outer_pos hρ hρ1
  have hc : 0 ≤ c := div_nonneg hm hS.le
  have hKA : K ⊆ cylinderAxisComplement := by
    intro x hx
    apply norm_pos_iff.mp
    exact hρ.trans_le hx.2.1
  have hKV : K ⊆ U ∩ cylinderAxisComplement := fun x hx => ⟨hKU hx, hKA hx⟩
  have hb : ContDiffOn ℝ ∞ b cylinderAxisComplement := contDiffOn_cylinderEscapeFunction ρ
  have hv : ContDiffOn ℝ ∞ v (U ∩ cylinderAxisComplement) :=
    ((contDiffOn_const.smul (hb.mono inter_subset_right)).sub (hf.mono inter_subset_left))
  have hbound : ∀ x ∈ K, v x ≤ 0 := by
    apply laplacian_maximum_on (isCompact_cylinderShell _ _ _ _)
      (hU.inter isOpen_cylinderAxisComplement) hKV hv
    · intro x hx
      have hxK : x ∈ K := interior_subset hx
      have hbx : ContDiffAt ℝ 2 b x :=
        ((hb x (hKA hxK)).contDiffAt
          (isOpen_cylinderAxisComplement.mem_nhds (hKA hxK))).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
      have hfx : ContDiffAt ℝ 2 f x :=
        ((hf x (hKU hxK)).contDiffAt (hU.mem_nhds (hKU hxK))).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
      have hcb : ContDiffAt ℝ 2 (c • b) x := contDiffAt_const.smul hbx
      change 0 ≤ Δ (c • b - f) x
      rw [hcb.laplacian_sub hfx, laplacian_smul c hbx]
      exact sub_nonneg.mpr (le_trans (hΔ x hxK)
        (mul_nonneg hc (laplacian_cylinderEscapeFunction_nonneg hρ hxK)))
    · intro x hx hi
      have hnonneg := hn x hx
      have hxTime : (cylinderComplexEquiv x).1 = x 0 := by
        simp only [cylinderComplexEquiv_apply]
      change c * cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ) x - f x ≤ 0
      rcases cylinderShell_boundary hx hi with ht | ht | hr | hr
      · rw [hxTime] at ht
        simp only [cylinderSeparable, ht, cylinderTimeWeight_end.2, zero_mul, mul_zero]
        linarith
      · rw [hxTime] at ht
        simp only [cylinderSeparable, ht, cylinderTimeWeight_end.1, zero_mul, mul_zero]
        linarith
      · simp only [cylinderSeparable, hr, cylinderEscapeBarrier_inner, mul_zero]
        linarith
      · have hmf := houter x hx hr
        have hw : cylinderTimeWeight (x 0) ≤ 1 := Real.cos_le_one _
        have he : c * (cylinderTimeWeight (x 0) * cylinderEscapeBarrier ρ 1) =
            m * cylinderTimeWeight (x 0) := by
          dsimp [c]
          field_simp
        simp only [cylinderSeparable, hr, he]
        nlinarith [mul_le_mul_of_nonneg_left hw hm]
  have ht : (0 : ℝ) ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd := by
    dsimp [cylinderTimeEnd]
    constructor <;> nlinarith [Real.pi_pos]
  have hp : cylinderPoint 0 (2 * ρ) θ ∈ K :=
    cylinderPoint_mem_shell ht ⟨by linarith, hρ2⟩ (by positivity)
  have hpoint := hbound _ hp
  change c * cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ)
    (cylinderPoint 0 (2 * ρ) θ) - f (cylinderPoint 0 (2 * ρ) θ) ≤ 0 at hpoint
  rw [cylinderSeparable_apply _ _ _ _ _ (by positivity)] at hpoint
  have hw0 : cylinderTimeWeight 0 = 1 := by simp [cylinderTimeWeight]
  rw [hw0, one_mul] at hpoint
  have hlo := mul_le_mul_of_nonneg_left (cylinderEscapeBarrier_ratio_lower hρ hρ1) hm
  dsimp [c] at hpoint
  nlinarith [show m * (cylinderEscapeBarrier ρ (2 * ρ) / cylinderEscapeBarrier ρ 1) =
    (m / cylinderEscapeBarrier ρ 1) * cylinderEscapeBarrier ρ (2 * ρ) by ring]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LocalCylinder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

/-- Logarithmic radial propagation for a genuinely local smooth
superharmonic function. The global smooth extension is constructed internally. -/
theorem cylinderAverage_logarithmic_lower_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hdom : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), cylinderPoint t r θ ∈ U)
    (hnonneg : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ))
    (hΔ : ∀ r ∈ Ioo a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0) :
    cylinderAverage f a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤
      cylinderAverage f 1 := by
  let P : Set (ℝ × ℝ × ℝ) := Icc (-cylinderTimeEnd) cylinderTimeEnd ×ˢ
    (Icc a 3 ×ˢ Icc (0 : ℝ) (2 * Real.pi))
  let K : Set CylinderSpace := (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) '' P
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
    contDiff_cylinderPoint.continuous
  have hKU : K ⊆ U := by
    rintro x ⟨p, hp, rfl⟩
    exact hdom p.2.1 hp.2.1 p.1 hp.1 p.2.2 hp.2.2
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed hU hKU hf
  have hpoint {r t θ : ℝ} (hr : r ∈ Icc a 3) (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd)
      (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) : F =ᶠ[nhds (cylinderPoint t r θ)] f :=
    he _ ⟨(t, r, θ), ⟨ht, hr, hθ⟩, rfl⟩
  have hresult := cylinderAverage_logarithmic_lower hF ha ha1
    (fun r hr t ht θ hθ => by rw [(hpoint hr ht hθ).self_of_nhds]; exact hnonneg r hr t ht θ hθ)
    (fun r hr t ht θ hθ => by
      rw [(laplacian_congr_nhds (hpoint (Ioo_subset_Icc_self hr) ht hθ)).self_of_nhds]
      exact hΔ r hr t ht θ hθ)
  have heavg (r : ℝ) (hr : r ∈ Icc a 3) : cylinderAverage F r = cylinderAverage f r :=
    cylinderAverage_congr (fun _ ht _ hθ => (hpoint hr ht hθ).self_of_nhds)
  rw [heavg a ⟨le_rfl, by linarith⟩, heavg 1 ⟨ha1.le, by norm_num⟩] at hresult
  exact hresult

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_RadialVolume
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set
open scoped ContDiff

/-- A fixed annular radial integral controls the inner trace of every
nonnegative supersolution. This removes the lower-dimensional trace from
the outer-cylinder mixing problem. -/
theorem exists_radial_trace_integral_constant : ∃ c : ℝ, 0 < c ∧
    ∀ H : ℝ → ℝ, ContinuousOn H (Icc 1 3) → ContDiffOn ℝ 2 H (Ioo 1 3) →
      (∀ r ∈ Ioo 1 3, radialHelmholtz H r ≤ 0) → 0 ≤ H 1 → 0 ≤ H 3 →
      c * H 1 ≤ ∫ r in (1 : ℝ)..2, H r := by
  have hRct : ContinuousOn cylinderRadialBarrier (Icc 1 2) :=
    contDiffOn_cylinderRadialBarrier.continuousOn.mono (fun r hr => by
      change 0 < r
      linarith [hr.1])
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, by constructor <;> norm_num⟩ hRct
  have hRz : 0 < cylinderRadialBarrier z := cylinderRadialBarrier_pos (by linarith [hz.1])
    (by linarith [hz.2])
  have hR1 : 0 < cylinderRadialBarrier 1 := cylinderRadialBarrier_pos (by norm_num) (by norm_num)
  refine ⟨cylinderRadialBarrier z / cylinderRadialBarrier 1, div_pos hRz hR1, ?_⟩
  intro H hct hH hL h1 h3
  have hbound := radialHelmholtz_logarithmic_lower (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 3) hct hH hL h1 h3
  have hle (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) :
      cylinderRadialBarrier z / cylinderRadialBarrier 1 * H 1 ≤ H r := by
    calc
      _ = H 1 / cylinderRadialBarrier 1 * cylinderRadialBarrier z := by ring
      _ ≤ H 1 / cylinderRadialBarrier 1 * cylinderRadialBarrier r :=
        mul_le_mul_of_nonneg_left (hmin hr) (div_nonneg h1 hR1.le)
      _ ≤ H r := hbound r ⟨hr.1, by linarith [hr.2]⟩
  have hi : IntervalIntegrable H volume 1 2 :=
    (hct.mono (by intro r hr; exact ⟨hr.1, by linarith [hr.2]⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
    intervalIntegrable_const hi hle
  simpa only [intervalIntegral.integral_const, sub_self, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num,
    one_smul] using hh

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Trace
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff

theorem integral_cylinderAverage_le_volume {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, 0 ≤ f x) :
    (∫ r in (1 : ℝ)..2, cylinderAverage f r) ≤
      ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x := by
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  have hA := contDiff_cylinderAngularAverage hf
  have hW : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderTimeWeight p.1 * cylinderAngularAverage f p.1 p.2) :=
    (contDiff_cylinderTimeWeight.comp contDiff_fst).mul hA
  have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 * cylinderAngularAverage f p.1 p.2) :=
    contDiff_snd.mul hA
  have hWi := (contDiff_intervalAverage hW (show (1 : ℝ) ≤ 2 by norm_num)).continuous
  have hRi := (contDiff_intervalAverage hR (show (1 : ℝ) ≤ 2 by norm_num)).continuous
  have hswap : (∫ r in (1 : ℝ)..2, cylinderAverage f r) =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        ∫ r in (1 : ℝ)..2, cylinderTimeWeight t * cylinderAngularAverage f t r := by
    apply intervalIntegral_intervalIntegral_swap
    exact ((hW.comp (contDiff_snd.prodMk contDiff_fst)).continuous.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [hswap, cylinderShell_integral hf.continuous htime (by norm_num) (by norm_num)]
  apply intervalIntegral.integral_mono_on htime
    (hWi.intervalIntegrable _ _) (hRi.intervalIntegrable _ _)
  intro t ht
  dsimp only
  have hAslice : Continuous (fun r => cylinderAngularAverage f t r) :=
    hA.continuous.comp (continuous_const.prodMk continuous_id)
  have hWslice : Continuous (fun r => cylinderTimeWeight t * cylinderAngularAverage f t r) :=
    continuous_const.mul hAslice
  have hRslice : Continuous (fun r => r * cylinderAngularAverage f t r) := continuous_id.mul hAslice
  apply intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
    (hWslice.intervalIntegrable _ _) (hRslice.intervalIntegrable _ _)
  intro r hr
  have hnonneg : 0 ≤ cylinderAngularAverage f t r := by
    apply cylinderAngularAverage_nonneg
    intro θ _
    apply hn
    change cylinderComplexEquiv (cylinderPoint t r θ) ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd ×ˢ
      {z : ℂ | ‖z‖ ∈ Icc 1 2}
    rw [cylinderComplexEquiv_point]
    exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm,
      abs_of_nonneg (by linarith [hr.1] : 0 ≤ r)] using hr⟩
  apply mul_le_mul_of_nonneg_right _ hnonneg
  exact (Real.cos_le_one (t / 10)).trans hr.1

theorem exists_cylinder_trace_volume_constant : ∃ C : ℝ, 0 < C ∧
    ∀ f : CylinderSpace → ℝ, ContDiff ℝ ∞ f →
      (∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3, 0 ≤ f x) →
      (∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3, Δ f x ≤ 0) →
      cylinderAverage f 1 ≤ C * ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x := by
  obtain ⟨c, hc, htrace⟩ := exists_radial_trace_integral_constant
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro f hf hn hΔ
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  have hH := contDiff_cylinderAverage hf
  have hnonneg (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 3) : 0 ≤ cylinderAverage f r := by
    apply cylinderAverage_nonneg
    intro t ht θ _
    exact hn _ (cylinderPoint_mem_shell ht hr (by linarith [hr.1]))
  have hradial (r : ℝ) (hr : r ∈ Ioo (1 : ℝ) 3) : radialHelmholtz (cylinderAverage f) r ≤ 0 := by
    apply cylinderAverage_radialHelmholtz_nonpos hf (by linarith [hr.1] : r ≠ 0)
    · intro t ht θ _
      exact hΔ _ (cylinderPoint_mem_shell ht (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
    · intro θ _
      exact hn _ (cylinderPoint_mem_shell ⟨le_rfl, htime⟩ (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
    · intro θ _
      exact hn _ (cylinderPoint_mem_shell ⟨htime, le_rfl⟩ (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
  have ht := htrace (cylinderAverage f) hH.continuous.continuousOn (hH.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffOn
    hradial (hnonneg 1 ⟨le_rfl, by norm_num⟩) (hnonneg 3 ⟨by norm_num, le_rfl⟩)
  have hv := integral_cylinderAverage_le_volume hf (fun x hx => hn x
    ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩)
  have hh := mul_le_mul_of_nonneg_left (ht.trans hv) (inv_nonneg.mpr hc.le)
  simpa only [inv_mul_cancel_left₀ hc.ne'] using hh

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_OuterTrace
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff Topology

/-- Every point of the fixed outer annulus controls the weighted radius-one
cylinder trace of a nonnegative superharmonic function. -/
theorem exists_outer_trace_constant : ∃ D : ℝ, 0 < D ∧
    ∀ f : CylinderSpace → ℝ, ContDiffOn ℝ ∞ f outerAnnulus →
      (∀ x ∈ outerAnnulus, 0 ≤ f x) → (∀ x ∈ outerAnnulus, Δ f x ≤ 0) →
      ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2,
        cylinderAverage f 1 ≤ D * f x := by
  obtain ⟨C, hC, htrace⟩ := exists_cylinder_trace_volume_constant
  obtain ⟨M, hM, hmix⟩ := exists_outerShell_mixing_constant (-cylinderTimeEnd) cylinderTimeEnd
  refine ⟨C * M, mul_pos hC hM, ?_⟩
  intro f hf hn hΔ
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3
  have hK : IsCompact K := isCompact_cylinderShell _ _ _ _
  have hKU : K ⊆ outerAnnulus := by
    intro x hx
    have hlo := hx.2.1
    have hhi := hx.2.2
    change 1 / 2 < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4
    constructor <;> linarith
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed isOpen_outerAnnulus hKU hf
  have hpoint {t r θ : ℝ} (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) (hr : r ∈ Icc (1 : ℝ) 3) :
      F (cylinderPoint t r θ) = f (cylinderPoint t r θ) :=
    (he _ (cylinderPoint_mem_shell ht hr (by linarith [hr.1]))).self_of_nhds
  have havg : cylinderAverage F 1 = cylinderAverage f 1 :=
    cylinderAverage_congr (fun t ht θ _ => hpoint ht ⟨le_rfl, by norm_num⟩)
  have hsmall : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2 ⊆ K := by
    intro x hx
    exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
  have hint : (∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, F x) =
      ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x :=
    setIntegral_congr_fun (isCompact_cylinderShell _ _ _ _).measurableSet
      (fun x hx => (he x (hsmall hx)).self_of_nhds)
  have hbound := htrace F hF
    (fun x hx => by rw [(he x hx).self_of_nhds]; exact hn x (hKU hx))
    (fun x hx => by
      rw [(laplacian_congr_nhds (he x hx)).self_of_nhds]
      exact hΔ x (hKU hx))
  rw [havg, hint] at hbound
  intro x hx
  exact hbound.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hmix f hf hn hΔ x hx) hC.le)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Lower
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

theorem isOpen_cylinderAnnulus (a : ℝ) : IsOpen (cylinderAnnulus a) :=
  (isOpen_Ioi.preimage continuous_cylinderComplexCoordinate.norm).inter
    (isOpen_Iio.preimage continuous_cylinderComplexCoordinate.norm)

theorem cylinderPoint_mem_annulus {a t r θ : ℝ} (hr : 0 ≤ r) (har : a < r) (hr4 : r < 4) :
    cylinderPoint t r θ ∈ cylinderAnnulus a := by
  change a < ‖(cylinderComplexEquiv (cylinderPoint t r θ)).2‖ ∧
    ‖(cylinderComplexEquiv (cylinderPoint t r θ)).2‖ < 4
  simpa only [cylinderComplexEquiv_point, Complex.norm_polarCoord_symm, abs_of_nonneg hr]
    using And.intro har hr4

/-- The two logarithmic propagation factors are derived from the PDE:
radial averaging, outer-annulus mixing, and the inner escape comparison. -/
theorem exists_cylinder_logarithmic_lower_constant : ∃ D : ℝ, 0 < D ∧
    ∀ (ρ : ℝ), 0 < ρ → 2 * ρ ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus (ρ / 2)) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), Δ f x ≤ 0) → ∀ θ : ℝ,
      cylinderAverage f ρ * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
        (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * f (cylinderPoint 0 (2 * ρ) θ) := by
  obtain ⟨D, hD, hmix⟩ := exists_outer_trace_constant
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρ2 f hf hn hΔ θ
  have hρ1 : ρ < 1 := by linarith
  have hOU : outerAnnulus ⊆ cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by dsimp [outerAnnulus] at hx <;> linarith [hx.1], hx.2⟩
  have hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1 ⊆
      cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hmean : 0 ≤ cylinderAverage f 1 := by
    apply cylinderAverage_nonneg
    intro t ht θ hθ
    exact hn _ (cylinderPoint_mem_annulus (by norm_num) (by linarith) (by norm_num))
  have hescape := cylinder_escape_lower hρ hρ2 (div_nonneg hmean hD.le)
    (isOpen_cylinderAnnulus (ρ / 2)) hKU hf
    (fun x hx => hn x (hKU hx)) (fun x hx => hΔ x (hKU hx))
    (m := cylinderAverage f 1 / D) (fun x hx hr => by
      apply (div_le_iff₀ hD).mpr
      have hx' : x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2 :=
        ⟨hx.1, by change ‖(cylinderComplexEquiv x).2‖ ∈ Icc (1 : ℝ) 2; rw [hr]; norm_num⟩
      simpa only [mul_comm] using hmix f (hf.mono hOU)
        (fun y hy => hn y (hOU hy)) (fun y hy => hΔ y (hOU hy)) x hx') θ
  have hprop := cylinderAverage_logarithmic_lower_on (isOpen_cylinderAnnulus (ρ / 2))
    hf hρ hρ1
    (fun r hr t ht θ hθ => cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2]))
    (fun r hr t ht θ hθ => hn _ (cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2])))
    (fun r hr t ht θ hθ => hΔ _ (cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2])))
  have hB : 0 ≤ Real.log 2 / (2 * (-Real.log ρ)) := by
    apply div_nonneg (Real.log_nonneg (by norm_num))
    exact mul_nonneg (by norm_num) (neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1.le))
  have h1 := mul_le_mul_of_nonneg_right hprop hB
  have h2 := mul_le_mul_of_nonneg_left hescape hD.le
  have he : D * (cylinderAverage f 1 / D * (Real.log 2 / (2 * (-Real.log ρ)))) =
      cylinderAverage f 1 * (Real.log 2 / (2 * (-Real.log ρ))) := by
    field_simp
  rw [he] at h2
  exact h1.trans h2

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LogLoss
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

/-- Clearing the two positive logarithmic propagation factors gives a
quadratic logarithmic loss, uniformly in the inner radius. -/
theorem logarithmic_factors_upper {ρ D H v : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 ≤ D) (hv : 0 ≤ v)
    (h : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * v) :
    H ≤ (8 * D / (Real.log 3 * Real.log 2)) * (Real.log 3 - Real.log ρ) ^ 2 * v := by
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hL : 0 < Real.log 3 - Real.log ρ := by linarith
  have hden : 0 < 8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ) := by positivity
  have he : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) =
      (H * (Real.log 3 * Real.log 2)) /
        (8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ)) := by
    field_simp
    ring
  rw [he] at h
  have hh := (div_le_iff₀ hden).mp h
  have hs : 8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ) ≤
      8 * (Real.log 3 - Real.log ρ) ^ 2 := by nlinarith
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hD hv))
  have hfinal := (le_div_iff₀ (mul_pos hp hr)).mpr hh'
  convert hfinal using 1 <;> first | rfl | ring

theorem logarithmic_factors_cubic_upper {ρ D H v : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 ≤ D) (hv : 0 ≤ v)
    (h : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * v) :
    H ≤ (8 * D / (Real.log 3 * Real.log 2) * (Real.log 3 + 1) ^ 2) *
      (1 + |Real.log ρ|) ^ 3 * v := by
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hL : 0 ≤ Real.log 3 - Real.log ρ := by linarith
  have habs : |Real.log ρ| = -Real.log ρ := abs_of_neg (Real.log_neg hρ hρ1)
  have hbase : Real.log 3 - Real.log ρ ≤ (Real.log 3 + 1) * (1 + |Real.log ρ|) := by
    rw [habs]
    nlinarith [mul_nonneg hp.le hq.le]
  have hs := pow_le_pow_left₀ hL hbase 2
  have hcub : (1 + |Real.log ρ|) ^ 2 ≤ (1 + |Real.log ρ|) ^ 3 := by
    nlinarith [sq_nonneg (1 + |Real.log ρ|), abs_nonneg (Real.log ρ),
      mul_nonneg (sq_nonneg (1 + |Real.log ρ|)) (abs_nonneg (Real.log ρ))]
  have hs' : (Real.log 3 - Real.log ρ) ^ 2 ≤
      (Real.log 3 + 1) ^ 2 * (1 + |Real.log ρ|) ^ 3 := by
    rw [mul_pow] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hcub (sq_nonneg _))
  have hc : 0 ≤ 8 * D / (Real.log 3 * Real.log 2) := by positivity
  exact (logarithmic_factors_upper hρ hρ1 hD hv h).trans (by
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hc) hv])

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_TimeTrace
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology

theorem cylinderTimeWeight_half_le {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    (1 / 2 : ℝ) ≤ cylinderTimeWeight t := by
  have h := Real.one_sub_sq_div_two_le_cos (x := t / 10)
  have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  dsimp [cylinderTimeWeight]
  nlinarith

theorem time_integral_le_weighted_integral {g : ℝ → ℝ} (hg : Continuous g)
    (hn : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd, 0 ≤ g t) :
    (∫ t in (1 : ℝ)..2, g t) ≤
      2 * ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t := by
  have hleft : -cylinderTimeEnd ≤ (1 : ℝ) := by
    dsimp [cylinderTimeEnd] <;> nlinarith [Real.pi_pos]
  have hright : (2 : ℝ) ≤ cylinderTimeEnd := by
    dsimp [cylinderTimeEnd] <;> nlinarith [Real.pi_gt_three]
  have hwg : Continuous (fun t => cylinderTimeWeight t * g t) :=
    contDiff_cylinderTimeWeight.continuous.mul hg
  have hsmall : (∫ t in (1 : ℝ)..2, g t) ≤
      ∫ t in (1 : ℝ)..2, 2 * (cylinderTimeWeight t * g t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hg.intervalIntegrable _ _)
      ((continuous_const.mul hwg).intervalIntegrable _ _)
    intro t ht
    change g t ≤ 2 * (cylinderTimeWeight t * g t)
    have hgt := hn t ⟨hleft.trans ht.1, ht.2.trans hright⟩
    have hw := cylinderTimeWeight_half_le ht
    nlinarith [mul_le_mul_of_nonneg_right hw hgt]
  rw [intervalIntegral.integral_const_mul] at hsmall
  have hlarge : (∫ t in (1 : ℝ)..2, cylinderTimeWeight t * g t) ≤
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t := by
    apply intervalIntegral.integral_mono_interval hleft (by norm_num) hright _
      (hwg.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (cylinderTimeWeight_nonneg ⟨ht.1.le, ht.2⟩) (hn t ⟨ht.1.le, ht.2⟩)
  linarith

theorem cylinderTimeTrace_le_average {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (ρ : ℝ)
    (hn : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t ρ θ)) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤ 2 * cylinderAverage f ρ := by
  have hg : Continuous (fun t => cylinderAngularAverage f t ρ) :=
    (contDiff_cylinderAngularAverage hf).continuous.comp (continuous_id.prodMk continuous_const)
  exact time_integral_le_weighted_integral hg
    (fun t ht => cylinderAngularAverage_nonneg (hn t ht))

theorem cylinderTimeTrace_le_average_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ ⊆ U)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ, 0 ≤ f x) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤ 2 * cylinderAverage f ρ := by
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ).isClosed hU hKU hf
  have hpoint {t θ : ℝ} (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) :
      F (cylinderPoint t ρ θ) = f (cylinderPoint t ρ θ) :=
    (he _ (cylinderPoint_mem_shell ht ⟨le_rfl, le_rfl⟩ hρ)).self_of_nhds
  have hbound := cylinderTimeTrace_le_average hF ρ (fun t ht θ hθ => by
    rw [hpoint ht]
    exact hn _ (cylinderPoint_mem_shell ht ⟨le_rfl, le_rfl⟩ hρ))
  have hmean : cylinderAverage F ρ = cylinderAverage f ρ :=
    cylinderAverage_congr (fun t ht θ hθ => hpoint ht)
  have htrace : (∫ t in (1 : ℝ)..2, cylinderAngularAverage F t ρ) =
      ∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (1 : ℝ) 2 := by simpa using ht
    have htL : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd := by
      dsimp [cylinderTimeEnd]
      constructor <;> nlinarith [Real.pi_gt_three, ht'.1, ht'.2]
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact hpoint htL
  rwa [hmean, htrace] at hbound

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Estimate
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

/-- Deterministic cylinder concentration with the cubic logarithmic loss.
Every input is a local smoothness, positivity, or Laplacian condition; the
radial propagation and the angular/time mixing are proved above. -/
theorem exists_cylinder_concentration_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (ρ : ℝ), 0 < ρ → 2 * ρ ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus (ρ / 2)) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), Δ f x ≤ 0) → ∀ θ : ℝ,
      (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤
        C * (1 + |Real.log ρ|) ^ 3 * f (cylinderPoint 0 (2 * ρ) θ) := by
  obtain ⟨D, hD, hlower⟩ := exists_cylinder_logarithmic_lower_constant
  let C := 2 * (8 * D / (Real.log 3 * Real.log 2) * (Real.log 3 + 1) ^ 2)
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by dsimp [C] <;> positivity, ?_⟩
  intro ρ hρ hρ2 f hf hn hΔ θ
  have hρ1 : ρ < 1 := by linarith
  have hv : 0 ≤ f (cylinderPoint 0 (2 * ρ) θ) := hn _
    (cylinderPoint_mem_annulus (by positivity) (by linarith) (by linarith))
  have hweighted := logarithmic_factors_cubic_upper hρ hρ1 hD.le hv
    (hlower ρ hρ hρ2 f hf hn hΔ θ)
  have hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ ⊆
      cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have htime := cylinderTimeTrace_le_average_on (isOpen_cylinderAnnulus (ρ / 2)) hf hρ.le
    hKU (fun x hx => hn x (hKU hx))
  dsimp [C]
  nlinarith

/-- Source radii: the initial point is at transverse radius `4a`, while
the full later cylinder has radius `2a`. -/
theorem exists_source_cylinder_concentration_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℝ), 0 < a → 4 * a ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus a) →
      (∀ x ∈ cylinderAnnulus a, 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus a, Δ f x ≤ 0) → ∀ θ : ℝ,
      (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        f (cylinderPoint t (2 * a) φ)) ≤
        C * (1 + |Real.log (2 * a)|) ^ 3 * f (cylinderPoint 0 (4 * a) θ) := by
  obtain ⟨C, hC, hbound⟩ := exists_cylinder_concentration_constant
  refine ⟨C, hC, ?_⟩
  intro a ha ha4 f hf hn hΔ θ
  have hrad : 2 * (2 * a) = 4 * a := by ring
  have hhalf : (2 * a) / 2 = a := by ring
  have hf' : ContDiffOn ℝ ∞ f (cylinderAnnulus ((2 * a) / 2)) := by simpa only [hhalf] using hf
  have hn' : ∀ x ∈ cylinderAnnulus ((2 * a) / 2), 0 ≤ f x := by simpa only [hhalf] using hn
  have hΔ' : ∀ x ∈ cylinderAnnulus ((2 * a) / 2), Δ f x ≤ 0 := by simpa only [hhalf] using hΔ
  simpa only [hrad, cylinderAngularAverage] using
    hbound (2 * a) (by positivity) (by linarith) f hf' hn' hΔ' θ

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Cylinder_Monotone
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology

theorem cylinderTimeTrace_mono {f g : CylinderSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (ρ : ℝ)
    (hfg : ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      f (cylinderPoint t ρ θ) ≤ g (cylinderPoint t ρ θ)) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤
      ∫ t in (1 : ℝ)..2, cylinderAngularAverage g t ρ := by
  have hF : Continuous (fun t => cylinderAngularAverage f t ρ) :=
    (contDiff_cylinderAngularAverage hf).continuous.comp (continuous_id.prodMk continuous_const)
  have hG : Continuous (fun t => cylinderAngularAverage g t ρ) :=
    (contDiff_cylinderAngularAverage hg).continuous.comp (continuous_id.prodMk continuous_const)
  apply intervalIntegral.integral_mono_on (by norm_num)
    (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
  intro t ht
  have hFt : Continuous (fun θ => f (cylinderPoint t ρ θ)) :=
    (contDiff_cylinder_time_angle hf ρ).continuous.comp (continuous_const.prodMk continuous_id)
  have hGt : Continuous (fun θ => g (cylinderPoint t ρ θ)) :=
    (contDiff_cylinder_time_angle hg ρ).continuous.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_mono_on (by positivity)
    (hFt.intervalIntegrable _ _) (hGt.intervalIntegrable _ _) (hfg t ht)

theorem cylinderTimeTrace_mono_on {f g : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hKU : cylinderShell 1 2 ρ ρ ⊆ U)
    (hfg : ∀ x ∈ cylinderShell 1 2 ρ ρ, f x ≤ g x) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤
      ∫ t in (1 : ℝ)..2, cylinderAngularAverage g t ρ := by
  obtain ⟨F, hF, heF⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell 1 2 ρ ρ).isClosed hU hKU hf
  obtain ⟨G, hG, heG⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell 1 2 ρ ρ).isClosed hU hKU hg
  have heq {p q : CylinderSpace → ℝ}
      (he : ∀ x ∈ cylinderShell 1 2 ρ ρ, p x = q x) :
      (∫ t in (1 : ℝ)..2, cylinderAngularAverage p t ρ) =
        ∫ t in (1 : ℝ)..2, cylinderAngularAverage q t ρ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (1 : ℝ) 2 := by simpa using ht
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact he _ (cylinderPoint_mem_shell ht' ⟨le_rfl, le_rfl⟩ hρ)
  have hbound := cylinderTimeTrace_mono hF hG ρ (fun t ht θ hθ => by
    have hp := cylinderPoint_mem_shell (θ := θ) ht ⟨le_rfl, le_rfl⟩ hρ
    rw [(heF _ hp).self_of_nhds, (heG _ hp).self_of_nhds]
    exact hfg _ hp)
  rwa [heq (fun x hx => (heF x hx).self_of_nhds),
    heq (fun x hx => (heG x hx).self_of_nhds)] at hbound

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_EnergyCoordinates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green InnerProductSpace Laplacian Set
open scoped ContDiff

theorem energyComplexTime_cylinderEnergyEquiv (x : CylinderSpace) :
    OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv x) = (cylinderComplexEquiv x).2 := by
  simp [OAI.Analysis.PDE.Green.energyComplexTime, cylinderComplexEquiv_apply, mul_comm]

theorem cylinderEnergyEquiv_preimage_annulus (a : ℝ) :
    cylinderEnergyEquiv ⁻¹' physicalEnergyAnnulus a = cylinderAnnulus a := by
  ext x
  simp only [mem_preimage, physicalEnergyAnnulus, cylinderAnnulus,
    energyComplexTime_cylinderEnergyEquiv, Set.mem_ofPred_eq]

theorem laplacian_comp_cylinderEnergyEquiv (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) (x : CylinderSpace) :
    Δ (f ∘ cylinderEnergyEquiv) x = Δ f (cylinderEnergyEquiv x) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map cylinderEnergyEquiv)]
  dsimp only
  have hd : iteratedFDeriv ℝ 2 (f ∘ cylinderEnergyEquiv) x =
      (iteratedFDeriv ℝ 2 f (cylinderEnergyEquiv x)).compContinuousLinearMap
        (fun _ => cylinderEnergyEquiv.toContinuousLinearEquiv.toContinuousLinearMap) := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      cylinderEnergyEquiv.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right
        f uniqueDiffOn_univ (Set.mem_univ (cylinderEnergyEquiv x)) 2
  rw [hd]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem contDiffOn_comp_cylinderEnergyEquiv {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} {a : ℝ}
    (hf : ContDiffOn ℝ ∞ f (physicalEnergyAnnulus a)) :
    ContDiffOn ℝ ∞ (f ∘ cylinderEnergyEquiv) (cylinderAnnulus a) := by
  have h := hf.comp_continuousLinearMap
    cylinderEnergyEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    cylinderEnergyEquiv_preimage_annulus a] using h

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Piola
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory

theorem coordinateDivergence_eq_trace {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) :
    coordinateDivergence F x = LinearMap.trace ℝ (Fin m → ℝ) (fderiv ℝ F x).toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin m))]
  simp [coordinateDivergence, Matrix.trace]

theorem coordinateDivergence_eq_components {m : ℕ}
    {F : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ} (hF : DifferentiableAt ℝ F x) :
    coordinateDivergence F x = ∑ i, fderiv ℝ (fun y => F y i) x (Pi.single i 1) := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := ((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x
    hF.hasFDerivAt).fderiv
  exact (congrArg (fun D : (Fin m → ℝ) →L[ℝ] ℝ => D (Pi.single i 1)) h).symm

theorem coordinateDivergence_linearPiola {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    {F : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ}
    (hF : DifferentiableAt ℝ F (L x)) :
    coordinateDivergence (linearPiola L F) x = coordinateDivergence F (L x) := by
  have hd := L.symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hF.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt)
  have he : fderiv ℝ (linearPiola L F) x =
      L.symm.toContinuousLinearMap.comp ((fderiv ℝ F (L x)).comp L.toContinuousLinearMap) :=
    hd.fderiv
  rw [coordinateDivergence_eq_trace, coordinateDivergence_eq_trace]
  rw [he]
  exact LinearMap.trace_conj' (fderiv ℝ F (L x)).toLinearMap L.symm.toLinearEquiv

theorem contDiff_linearPiola {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    {F : (Fin m → ℝ) → (Fin m → ℝ)} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (linearPiola L F) :=
  L.symm.contDiff.comp (hF.comp L.contDiff)

theorem sum_fderiv_coordinate_mul {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (x v : Fin m → ℝ) :
    (∑ i, fderiv ℝ f x (Pi.single i 1) * v i) = fderiv ℝ f x v := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = fderiv ℝ f x (∑ i, v i • Pi.single i 1) := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = _ := congrArg (fderiv ℝ f x) hv

theorem fderiv_linearPiola_normal {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) (F : (Fin m → ℝ) → (Fin m → ℝ))
    {r : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hr : DifferentiableAt ℝ r (L x)) :
    fderiv ℝ (r ∘ L) x (linearPiola L F x) = fderiv ℝ r (L x) (F (L x)) := by
  have hd : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap :=
    (hr.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hd]
  simp [linearPiola, Function.comp_def]

theorem fderiv_comp_equiv_ne_zero {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    {r : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hr : DifferentiableAt ℝ r (L x))
    (hne : fderiv ℝ r (L x) ≠ 0) : fderiv ℝ (r ∘ L) x ≠ 0 := by
  have hd : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap :=
    (hr.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt).fderiv
  intro hz
  apply hne
  ext v
  have hh := congrArg (fun D : (Fin m → ℝ) →L[ℝ] ℝ => D (L.symm v)) (hd.symm.trans hz)
  simpa using hh

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Parallelepiped
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.PDE.Green

/-- Tangential divergence integrates to zero on a genuine parallelepiped
cell cut out by a regular sublevel. Face matching is expressed in the
contravariant components normal to the cell faces. -/
theorem integral_divergence_parallelepiped_sublevel_zero {m : ℕ}
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) (hF : ContDiff ℝ 1 F)
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ L '' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → fderiv ℝ r x (F x) = 0)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (r (L (i.insertNth (b i) y)) = r (L (i.insertNth (a i) y)) ∧
        linearPiola L F (i.insertNth (b i) y) i =
          linearPiola L F (i.insertNth (a i) y) i) ∨
      (0 ≤ r (L (i.insertNth (b i) y)) ∧ 0 ≤ r (L (i.insertNth (a i) y))) ∨
      (linearPiola L F (i.insertNth (b i) y) i = 0 ∧
        linearPiola L F (i.insertNth (a i) y) i = 0)) :
    (∫ x in L '' Icc a b ∩ {x | r x < 0}, coordinateDivergence F x) = 0 := by
  let G := linearPiola L F
  have hG : ContDiff ℝ 1 G := contDiff_linearPiola L hF
  have hrL : ContDiff ℝ 2 (r ∘ L) := hr.comp L.contDiff
  have hbase := OAI.Analysis.PDE.Green.integral_divergence_cell_sublevel_zero a b hab (fun i x => G x i)
    (fun i => (ContinuousLinearMap.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp hG)
    hrL (by
      intro x hx hz
      exact fderiv_comp_equiv_ne_zero L (hr.differentiable (by norm_num) _)
        (hrne _ (mem_image_of_mem L hx) hz))
    (by
      intro x hx
      rw [sum_fderiv_coordinate_mul, fderiv_linearPiola_normal L F
        (hr.differentiable (by norm_num) _)]
      exact hzero _ hx) hface
  have hbzero : (∫ x in Icc a b ∩ {x | r (L x) < 0}, coordinateDivergence F (L x)) = 0 := by
    convert hbase using 1
    all_goals try with_reducible_and_instances rfl
    apply setIntegral_congr_fun
      (measurableSet_Icc.inter ((isOpen_lt (hr.continuous.comp L.continuous) continuous_const).measurableSet))
    intro x hx
    dsimp only
    rw [← coordinateDivergence_linearPiola L (hF.differentiable (by norm_num) _)]
    exact coordinateDivergence_eq_components (hG.differentiable (by norm_num) _)
  have hset : L '' (Icc a b ∩ {x | r (L x) < 0}) = L '' Icc a b ∩ {x | r x < 0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hrx⟩, rfl⟩
      exact ⟨mem_image_of_mem L hx, hrx⟩
    · rintro ⟨⟨x, hx, rfl⟩, hrx⟩
      exact ⟨x, ⟨hx, hrx⟩, rfl⟩
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := fun x => L x) (f' := fun _ => L.toContinuousLinearMap)
    (s := Icc a b ∩ {x | r (L x) < 0})
    (measurableSet_Icc.inter ((isOpen_lt (hr.continuous.comp L.continuous) continuous_const).measurableSet))
    (fun x hx => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    L.injective.injOn (coordinateDivergence F)
  rw [← hset, hJ]
  simp only [smul_eq_mul]
  rw [integral_const_mul, hbzero, mul_zero]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Faces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

theorem linearPiola_add_period {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (v : Fin m → ℝ)
    (hF : ∀ x, F (x + L v) = F x) (x : Fin m → ℝ) :
    linearPiola L F (x + v) = linearPiola L F x := by
  simp [linearPiola, Function.comp_def, map_add, hF]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_EuclideanLattice
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.PDE.Green

theorem measurableSet_euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : MeasurableSet (euclideanLatticeCell c L a b) :=
  ((isCompact_Icc.image L.continuous).isClosed.preimage
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).continuous).measurableSet

theorem isBounded_euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : Bornology.IsBounded (euclideanLatticeCell c L a b) := by
  apply ((isCompact_Icc.image L.continuous).image
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.continuous).isBounded.subset
  intro x hx
  exact ⟨OAI.Analysis.PDE.Green.euclideanCoordinates c x, hx, (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm_apply_apply x⟩

/-- Divergence in the original orthonormal coordinates integrates to zero on
an arbitrary lattice cell. The change of variables changes the face-normal
components, but does not change the differential operator being integrated. -/
theorem integral_divergence_euclidean_lattice_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x = 0)
    (hface : CompatibleLatticeFaces c L a b r F) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
  let e := OAI.Analysis.PDE.Green.euclideanCoordinates c
  let G := latticeCoordinateField c F
  have hG : ContDiff ℝ 1 G := contDiff_pi.mpr (fun i => (hF (c.symm i)).comp e.symm.contDiff)
  have hdr (y v : Fin (m + 1) → ℝ) :
      fderiv ℝ (r ∘ e.symm) y v = fderiv ℝ r (e.symm y) (e.symm v) := by
    exact OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hr.of_le (by norm_num)) y v
  have hdf (y : Fin (m + 1) → ℝ) : coordinateDivergence G y =
      ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1) := by
    rw [coordinateDivergence_eq_components (hG.differentiable (by norm_num) y)]
    have hi (i : Fin (m + 1)) : fderiv ℝ (fun z => G z i) y (Pi.single i 1) =
        fderiv ℝ (F (c.symm i)) (e.symm y) (EuclideanSpace.single (c.symm i) 1) := by
      change fderiv ℝ (fun z => F (c.symm i) (e.symm z)) y (Pi.single i 1) = _
      have heq : fderiv ℝ (fun z => F (c.symm i) (e.symm z)) y (Pi.single i 1) =
          fderiv ℝ (F (c.symm i)) (e.symm y) (e.symm (Pi.single i 1)) :=
        OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF (c.symm i)) y _
      rw [heq]
      exact congrArg (fderiv ℝ (F (c.symm i)) (e.symm y)) (OAI.Analysis.PDE.Green.euclideanCoordinates_symm_single c i)
    simp_rw [hi]
    exact c.symm.sum_comp (fun i => fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
  have hz := integral_divergence_parallelepiped_sublevel_zero L a b hab G hG
    (hr.comp e.symm.contDiff) (by
      intro y hy hyr heq
      apply hrne (e.symm y) (by simpa [euclideanLatticeCell, e] using hy) hyr
      ext v
      have hh := congrArg (fun D : (Fin (m + 1) → ℝ) →L[ℝ] ℝ => D (e v)) heq
      simpa only [hdr, e.symm_apply_apply, zero_apply] using hh)
    (by
      intro y hy
      change fderiv ℝ (r ∘ e.symm) y (G y) = 0
      rw [← sum_fderiv_coordinate_mul]
      simp_rw [hdr]
      have hs (i) : e.symm (Pi.single i 1) = EuclideanSpace.single (c.symm i) 1 :=
        OAI.Analysis.PDE.Green.euclideanCoordinates_symm_single c i
      simp_rw [hs]
      change (∑ i, fderiv ℝ r (e.symm y) (EuclideanSpace.single (c.symm i) 1) *
        F (c.symm i) (e.symm y)) = 0
      rw [c.symm.sum_comp (fun i => fderiv ℝ r (e.symm y) (EuclideanSpace.single i 1) *
        F i (e.symm y))]
      exact hzero _ hy) hface
  simp_rw [hdf] at hz
  have hz' : (∫ y in L '' Icc a b ∩ {y | r (e.symm y) < 0},
      ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1)) = 0 := by
    simpa only [Function.comp_def] using hz
  have hme : MeasurePreserving e := OAI.Analysis.PDE.Green.measurePreserving_euclideanCoordinates c
  have hm := hme.setIntegral_preimage_emb
    e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
    (L '' Icc a b ∩ {y | r (e.symm y) < 0})
  have hfin := hm.trans hz'
  simpa only [euclideanLatticeCell, Set.preimage_inter, Set.preimage_ofPred_eq,
    e.symm_apply_apply] using hfin

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

theorem physicalLatticeEquiv_apply {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (p : Fin (d + 2) × Fin 3) :
    physicalLatticeEquiv L x p = spatialRealChange L (fun q => x q) p := rfl

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_LatticeChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem physicalLatticeEquiv_timeProjection {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 (physicalLatticeEquiv L x) = OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x := by
  ext ⟨i, α⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change physicalLatticeEquiv L x (0, α) = x (0, α)
  rw [physicalLatticeEquiv_apply]
  by_cases hα : α = 0
  · subst α
    exact spatialRealChange_time L _
  · exact spatialRealChange_other L _ _ _ hα

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_TimeBox
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A finite time box and one spatial period, in the source's actual physical
coordinates. Its spatial fibers lie in the uniform cutoff box. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet

theorem fiberEmbedding_apply_zero {n s : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (j : Fin s) :
    fiberEmbedding n s z y (0, j) = z (0, j) := by
  simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear]

theorem fiberEmbedding_apply_succ {n s : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (i : Fin n) (j : Fin s) :
    fiberEmbedding n s z y (i.succ, j) = y (i, j) := by
  simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_EnergyCell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem fiberEmbedding_timeSpace {n s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.Analysis.PDE.Green.fiberEmbedding n s (OAI.Analysis.PDE.Green.timeProjection n s x) (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 = x := by
  rw [← OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, ← OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply]
  exact (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).symm_apply_apply x

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_FiberMap
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem spatialFiberEquiv_apply {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3) (p : Fin n × Fin 3) :
    spatialFiberEquiv L y p = spatialFiberChange L (fun q => y q) p := rfl

theorem physicalLatticeEquiv_fiberEmbedding {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalLatticeEquiv L (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (spatialFiberEquiv L y) := by
  ext ⟨i, α⟩
  rw [physicalLatticeEquiv_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · by_cases hα : α = 0 <;> simp [spatialRealChange, hα, OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero]
  · by_cases hα : α = 0 <;>
      simp [spatialRealChange, spatialFiberEquiv_apply, spatialFiberChange, hα,
        OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ]

theorem physicalLatticeEnergyCell_fiber {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a =
      spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z) := by
  let L := sideHundredLattice (spatialFramePi R)
  have hs : ∀ y, OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y ∈ OAI.Analysis.PDE.Green.physicalEnergyCell d a ↔
      y ∈ OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z) := by
    intro y
    exact Set.ext_iff.mp (OAI.Analysis.PDE.Green.physicalEnergyCell_fiber d a z) y
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    have ht : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x = z := by
      rw [← physicalLatticeEquiv_timeProjection L, hxy, OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding]
    have hx' : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2 = x := by
      rw [← ht, fiberEmbedding_timeSpace]
    have hmem : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2 ∈
        OAI.Analysis.PDE.Green.physicalEnergyCell d a := by
      rw [hx']
      exact hx
    refine ⟨(OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2, (hs _).mp hmem, ?_⟩
    have he : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (spatialFiberEquiv L (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2) =
        OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y := by
      rw [← physicalLatticeEquiv_fiberEmbedding, hx']
      exact hxy
    have hp := congrArg (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3) he
    simpa only [← OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply, Prod.mk.injEq,
      true_and] using hp
  · rintro ⟨y, hy, rfl⟩
    refine ⟨OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y, (hs y).mpr hy, ?_⟩
    exact physicalLatticeEquiv_fiberEmbedding L z y

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_EnergySmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Matrix.Norms.Elementwise

theorem integral_continuousLinearEquiv_image
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (L : E ≃L[ℝ] E) {S : Set E} (hS : MeasurableSet S) (f : E → ℝ) :
    (∫ x in L '' S, f x) = |L.toLinearEquiv.toLinearMap.det| * ∫ y in S, f (L y) := by
  have hh := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := fun x => L x) (f' := fun _ => L.toContinuousLinearMap) (s := S) hS
    (fun x hx => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    L.injective.injOn f
  rw [hh]
  simp only [smul_eq_mul, integral_const_mul]
  rfl

theorem physicalLatticeEnergy_integral {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z =
      |(spatialFiberEquiv (sideHundredLattice (spatialFramePi R))).toLinearEquiv.toLinearMap.det| *
        ∫ y in OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z),
          OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z
            (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) y)) := by
  have hs : MeasurableSet (OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z)) :=
    (measurableSet_Icc.prod (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz).measurableSet).preimage
      (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).measurable
  unfold OAI.Analysis.PDE.Green.setFiberCombinedEnergy
  rw [physicalLatticeEnergyCell_fiber]
  exact integral_continuousLinearEquiv_image _ hs _

/-- Smoothness is proved for the actual rotated-lattice energy integral;
no regularity of the energy function itself is assumed. -/
theorem contDiffOn_physicalLatticeCombinedEnergy {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u)
      {z | a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖} := by
  let L := spatialFiberEquiv (sideHundredLattice (spatialFramePi R))
  have hf : ContDiff ℝ ∞ (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 =>
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 p.1 (L p.2))) := by
    exact (OAI.Analysis.PDE.Green.contDiff_combinedEnergyDensity e lam hA hB hu).comp
      ((OAI.Analysis.PDE.Green.contDiff_fiberEmbedding (d + 1) 3 ∞).comp
        (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)))
  have hh := OAI.Analysis.PDE.Green.contDiffOn_real_physical_fiber_integral a ha OAI.Analysis.PDE.Green.energyComplexTime
    (OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞) _ hf
  apply (contDiffOn_const.mul hh).congr
  intro z hz
  exact physicalLatticeEnergy_integral R a ha e lam A B u z hz.le

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_SpatialSplit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem physicalSpatialSplit_symm (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    (physicalSpatialSplit d).symm (x, q) = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d x q := rfl

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Fiber
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem physicalToNullCurrentPoint_fiber_imaginary (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).2 =
      OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.physicalSpatialProjection d y) := by
  rw [physicalToNullCurrentPoint_imaginary, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Coordinates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialFramePi_apply _root_.OAI.Analysis.PDE.Concentration.spatialPiCoordinates_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem spatialPacketEmbedding_projection (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Green.physicalSpatialProjection d (spatialPacketEmbedding d y q) = q :=
  OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding d _ q

theorem spatialPacketEmbedding_real (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    physicalSpatialRealVector d (spatialPacketEmbedding d y q) = y := by
  ext i
  simp [physicalSpatialRealVector, spatialPacketEmbedding, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
    OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Measure
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem physicalPacketSplit_symm (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    (physicalPacketSplit d).symm (y, q) = spatialPacketEmbedding d y q := by
  change OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (spatialPiCoordinates d y) q = _
  unfold spatialPacketEmbedding
  congr 1
  ext i
  exact spatialPiCoordinates_apply y i

theorem physicalPacketSplit_apply (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalPacketSplit d y = (physicalSpatialRealVector d y, OAI.Analysis.PDE.Green.physicalSpatialProjection d y) := by
  apply (physicalPacketSplit d).symm.injective
  rw [MeasurableEquiv.symm_apply_apply, physicalPacketSplit_symm]
  apply (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).injective
  change OAI.Analysis.PDE.Green.physicalSpatialEquiv d y =
    OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _)
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · ext i
    simp [OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, physicalSpatialRealVector]
  · exact (OAI.Analysis.PDE.Green.physicalSpatialProjection_eq d y).symm

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_FluxPullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.PDE.Green

theorem compatibleLatticeFaces_iff_pullback {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) :
    CompatibleLatticeFaces c L a b r F ↔
      OAI.Analysis.PDE.Green.CompatibleCellFaces c a b
        (fun x => r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (OAI.Analysis.PDE.Green.euclideanCoordinates c x))))
        (pulledLatticeFlux c L F) := by
  simp only [CompatibleLatticeFaces, OAI.Analysis.PDE.Green.CompatibleCellFaces, pulledLatticeFlux,
    ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem pulledLatticeFlux_periodic {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : ι → EuclideanSpace ℝ ι → ℝ) (w : EuclideanSpace ℝ ι)
    (hF : ∀ p x, F p (x + (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (OAI.Analysis.PDE.Green.euclideanCoordinates c w))) = F p x)
    (p : ι) (x : EuclideanSpace ℝ ι) :
    pulledLatticeFlux c L F p (x + w) = pulledLatticeFlux c L F p x := by
  have hp (y : Fin (m + 1) → ℝ) :
      latticeCoordinateField c F (y + L (OAI.Analysis.PDE.Green.euclideanCoordinates c w)) = latticeCoordinateField c F y := by
    funext j
    simp only [latticeCoordinateField, map_add]
    exact hF _ _
  simp only [pulledLatticeFlux, map_add]
  exact congrFun (linearPiola_add_period L (latticeCoordinateField c F) _ hp _) (c p)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_SpatialLatticeCell
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem physicalSpatialProjection_fiberEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    OAI.Analysis.PDE.Green.physicalSpatialProjection d (spatialFiberEquiv L y) = OAI.Analysis.PDE.Green.physicalSpatialProjection d y := by
  ext i
  simp only [OAI.Analysis.PDE.Green.physicalSpatialProjection_apply, spatialFiberEquiv_apply, spatialFiberChange]
  rfl

theorem spatialLattice_sublevel_image {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (lo hi : Fin (m + 1) → ℝ)
    (r : (Option (Fin d) → ℂ) → ℝ) :
    euclideanLatticeCell c (spatialCellLatticeMap c L) lo hi ∩
        {x | r (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) < 0} =
      spatialFiberEquiv L ''
        ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {x | r (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) < 0}) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, heq⟩, hr⟩
    have hx : spatialFiberEquiv L ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y) = x := by
      rw [← spatialCellLatticeMap_apply, heq, ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨(OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y, ⟨?_, ?_⟩, hx⟩
    · simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hy
    · change r (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) < 0 at hr
      rw [← hx, physicalSpatialProjection_fiberEquiv] at hr
      exact hr
  · rintro ⟨y, ⟨hy, hr⟩, rfl⟩
    refine ⟨⟨OAI.Analysis.PDE.Green.euclideanCoordinates c y, hy, ?_⟩, ?_⟩
    · apply (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.injective
      rw [spatialCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    · simpa only [Set.mem_ofPred_eq, physicalSpatialProjection_fiberEquiv] using hr

theorem physical_spatial_lattice_faces {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (r : (Option (Fin d) → ℂ) → ℝ)
    (hbounded : ∀ q, r q ≤ 0 → ‖q‖ ≤ 28)
    (F : (Fin (d + 1) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ)
    (hperiod : ∀ p j y, F p (y + spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))) = F p y) :
    CompatibleLatticeFaces c (spatialCellLatticeMap c L)
      (OAI.Analysis.PDE.Green.physicalBoxLower (OAI.Analysis.PDE.Green.physicalOptionCoordinates c))
      (OAI.Analysis.PDE.Green.physicalBoxUpper (OAI.Analysis.PDE.Green.physicalOptionCoordinates c))
      (fun y => r (OAI.Analysis.PDE.Green.physicalSpatialProjection d y)) F := by
  apply (compatibleLatticeFaces_iff_pullback _ _ _ _ _ _).mpr
  have hr : (fun y => r (OAI.Analysis.PDE.Green.physicalSpatialProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm
      (spatialCellLatticeMap c L (OAI.Analysis.PDE.Green.euclideanCoordinates c y))))) =
      (fun y => r (OAI.Analysis.PDE.Green.physicalSpatialProjection d y)) := by
    funext y
    rw [spatialCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
      physicalSpatialProjection_fiberEquiv]
  rw [hr]
  apply OAI.Analysis.PDE.Green.physical_cell_compatible_faces c r hbounded
  intro p j y
  apply pulledLatticeFlux_periodic
  intro q x
  simpa only [spatialCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply] using hperiod q j x

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Cell
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem spatialPacketEmbedding_eq_coordinates (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (q : Option (Fin d) → ℂ) :
    spatialPacketEmbedding d y q = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (spatialPiCoordinates d y) q := by
  unfold spatialPacketEmbedding
  congr 1
  ext i
  exact (spatialPiCoordinates_apply y i).symm

theorem spatialFiberEquiv_physicalEmbedding {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : Fin (d + 1) → ℝ) (q : Option (Fin d) → ℂ) :
    spatialFiberEquiv L (OAI.Analysis.PDE.Green.physicalSpatialEmbedding d x q) = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (L x) q := by
  ext ⟨i, α⟩
  fin_cases α <;>
    simp [spatialFiberEquiv_apply, spatialFiberChange, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
      OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply]

theorem spatialPacketEmbedding_lattice {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (spatialPacketEmbedding d y q) =
      spatialPacketEmbedding d ((100 : ℝ) • R y) q := by
  rw [spatialPacketEmbedding_eq_coordinates, spatialFiberEquiv_physicalEmbedding,
    sideHundredLattice_apply, spatialFramePi_apply, spatialPacketEmbedding_eq_coordinates, map_smul]

theorem spatialPiCoordinates_mem_unitCube {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    spatialPiCoordinates d y ∈ Icc (0 : Fin (d + 1) → ℝ) 1 ↔
      y.ofLp ∈ Icc (0 : Option (Fin d) → ℝ) 1 := by
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · intro i
      simpa only [Pi.zero_apply, spatialPiCoordinates_apply, Equiv.apply_symm_apply] using
        hl ((finSuccEquiv d).symm i)
    · intro i
      simpa only [Pi.one_apply, spatialPiCoordinates_apply, Equiv.apply_symm_apply] using
        hu ((finSuccEquiv d).symm i)
  · rintro ⟨hl, hu⟩
    constructor
    · intro i
      simpa only [Pi.zero_apply, spatialPiCoordinates_apply] using hl (finSuccEquiv d i)
    · intro i
      simpa only [Pi.one_apply, spatialPiCoordinates_apply] using hu (finSuccEquiv d i)

/-- Exact equality of the closed physical Green cell and the product cell
in packet coordinates. The only later change is its null boundary. -/
theorem physicalPacketSplit_latticeCell {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (τ : ℂ) :
    spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) '' OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ =
      (physicalPacketSplit d) ⁻¹' (closedPhysicalSpatialCell R ×ˢ
        {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}) := by
  let L := sideHundredLattice (spatialFramePi R)
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    let x := (physicalPacketSplit d v).1
    let q := (physicalPacketSplit d v).2
    have hv' : v = spatialPacketEmbedding d x q := by
      rw [← physicalPacketSplit_symm]
      exact ((physicalPacketSplit d).symm_apply_apply v).symm
    change physicalPacketSplit d (spatialFiberEquiv L v) ∈
      closedPhysicalSpatialCell R ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}
    rw [hv', spatialPacketEmbedding_lattice, physicalPacketSplit_apply,
      spatialPacketEmbedding_real, spatialPacketEmbedding_projection]
    have hc : spatialPiCoordinates d x ∈ Icc 0 1 ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 := by
      rw [hv', spatialPacketEmbedding_eq_coordinates] at hv
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _) ∈
        Icc (0 : Fin (d + 1) → ℝ) 1 ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} at hv
      simpa only [MeasurableEquiv.apply_symm_apply, Set.mem_prod, Set.mem_ofPred_eq] using hv
    exact ⟨⟨x.ofLp, (spatialPiCoordinates_mem_unitCube x).mp hc.1, rfl⟩, hc.2⟩
  · intro hw
    change physicalPacketSplit d w ∈
      closedPhysicalSpatialCell R ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} at hw
    rw [physicalPacketSplit_apply] at hw
    obtain ⟨⟨x, hx, hxeq⟩, hq⟩ := hw
    let v := spatialPacketEmbedding d (spatialFromCoordinates x) (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)
    refine ⟨v, ?_, ?_⟩
    · change OAI.Analysis.PDE.Green.physicalSpatialEquiv d v ∈ Icc 0 1 ×ˢ _
      rw [show v = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d
        (spatialPiCoordinates d (spatialFromCoordinates x)) (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)
        from spatialPacketEmbedding_eq_coordinates _ _ _]
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _) ∈ _
      rw [MeasurableEquiv.apply_symm_apply]
      exact ⟨(spatialPiCoordinates_mem_unitCube _).mpr hx, hq⟩
    · change spatialFiberEquiv L (spatialPacketEmbedding d (spatialFromCoordinates x)
        (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)) = w
      rw [spatialPacketEmbedding_lattice, show (100 : ℝ) • R (spatialFromCoordinates x) =
        physicalSpatialRealVector d w from hxeq, ← physicalPacketSplit_symm,
        ← physicalPacketSplit_apply, MeasurableEquiv.symm_apply_apply]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Extension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

theorem contDiff_physicalNullHeight (d : ℕ) : ContDiff ℝ ∞ (physicalNullHeight d) := by
  unfold physicalNullHeight physicalToNullCurrentPoint
  fun_prop

theorem physicalNullHeight_on_closed_fiber (d : ℕ) (a : ℝ) (ha : 0 < a)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) : a ≤ ‖physicalNullHeight d x‖ := by
  apply (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (physicalToNullCurrentPoint d x).2 ha _ _).1
  · rwa [imaginaryTime_physicalToNullCurrentPoint]
  · rw [physicalFullDefining_eq_null] at hr
    exact hr.trans (by norm_num)

attribute [local instance] OAI.Analysis.PDE.Concentration.physicalExtensionMatrixNormedAddCommGroup
attribute [local instance] OAI.Analysis.PDE.Concentration.physicalExtensionMatrixNormedSpace
theorem contDiff_extendedPhysicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiff ℝ ∞ (extendedPhysicalLatticeCurrent R h a ha κ cR cI v) := by
  apply contDiff_awayZeroExtension a ha (contDiff_physicalNullHeight d)
  intro x hx
  exact contDiffAt_physicalLatticeCurrent R h a hh κ cR cI v x hx

theorem contDiffAt_physicalBackground (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalNullHeight d x ≠ 0) : ContDiffAt ℝ ∞ (physicalBackground d) x := by
  have hc : ContDiff ℝ ∞ (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 => (physicalToNullCurrentPoint d x).2) := by
    unfold physicalToNullCurrentPoint
    fun_prop
  exact (((OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hx).norm_sq ℂ).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp x hc.contDiffAt

theorem contDiff_extendedPhysicalBackground (d : ℕ) (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (extendedPhysicalBackground d a ha) :=
  contDiff_awayZeroExtension a ha (contDiff_physicalNullHeight d)
    (contDiffAt_physicalBackground d)

/-- Both extensions agree on a full neighborhood of every point in every
closed physical fiber. Thus all differential identities there are preserved. -/
theorem extendedPhysical_fields_eq_near {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v =ᶠ[𝓝 x] physicalLatticeCurrent R h a κ cR cI v ∧
    extendedPhysicalBackground d a ha =ᶠ[𝓝 x] physicalBackground d := by
  have hy := physicalNullHeight_on_closed_fiber d a ha x ht hr
  exact ⟨awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous _ hy,
    awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous _ hy⟩

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_ExtendedEnergy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology Matrix.Norms.Elementwise

theorem combinedEnergyDensity_congr_germ {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A A' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    {B B' u u' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s}
    (hA : A x = A' x) (hB : B =ᶠ[𝓝 x] B') (hu : u =ᶠ[𝓝 x] u') :
    OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x = OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A' B' u' x := by
  have hH (t : ℝ) : OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B' y + t * u' y) x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [hB, hu] with y hBy huy
    rw [hBy, huy]
  simp only [OAI.Analysis.PDE.Green.combinedEnergyDensity, OAI.Analysis.PDE.Green.spatialPencilEnergyDensity, hH, hA, hu.eq_of_nhds]

theorem physicalLatticeEnergyCell_fiber_defining_neg {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3}
    (hy : y ∈ (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) < 0 := by
  rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell] at hy
  change physicalPacketSplit d y ∈ closedPhysicalSpatialCell R ×ˢ
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0} at hy
  rw [physicalPacketSplit_apply] at hy
  simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, Set.mem_ofPred_eq] using hy.2

theorem extendedPhysical_fields_eq_near_fiber {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3}
    (hy : y ∈ (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)]
      physicalLatticeCurrent R h a κ cR cI v ∧
    extendedPhysicalBackground d a ha =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)]
      physicalBackground d := by
  apply extendedPhysical_fields_eq_near R h a ha κ cR cI v
  · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using ht
  · exact (physicalLatticeEnergyCell_fiber_defining_neg R a z hy).le

/-- The smooth extensions change neither term of the actual moving-fiber
energy. Equality holds without an integrability hypothesis. -/
theorem extendedPhysical_energy_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (extendedPhysicalLatticeCurrent R h a ha κ cR cI v)
      (fun x => lam * extendedPhysicalBackground d a ha x) u z =
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v)
      (fun x => lam * physicalBackground d x) u z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  obtain ⟨hA, hB⟩ := extendedPhysical_fields_eq_near_fiber R h a ha κ cR cI v z ht hy
  apply combinedEnergyDensity_congr_germ e lam hA.eq_of_nhds _ Filter.EventuallyEq.rfl
  filter_upwards [hB] with x hx
  rw [hx]

/-- Smoothness of the literal packet energy, proved by extending only the
explicit current and background away from their irrelevant singular set. -/
theorem contDiffOn_packetCombinedEnergy {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u)
      {z | a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖} := by
  apply (contDiffOn_physicalLatticeCombinedEnergy R a ha e lam
    (contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v)
    (contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)) hu).congr
  intro z hz
  exact (extendedPhysical_energy_eq R h a ha κ cR cI v e lam u z hz.le).symm

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_CellPeriod
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem spatialPiCoordinates_single {d : ℕ} (j : Fin (d + 1)) :
    spatialPiCoordinates d (EuclideanSpace.single (finSuccEquiv d j) 1) = Pi.single j 1 := by
  ext i
  simp [Pi.single_apply]

theorem physicalCellPeriod_eq {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    physicalCellPeriod c R j =
      -physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)) := by
  have hv : (fun i : Fin (d + 1) =>
      (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, (0 : Fin 3)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i.succ, 0)) =
      Pi.single j 1 := by
    ext i
    simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, Pi.single_apply, eq_comm]
  have hs : sideHundredLattice (spatialFramePi R) (Pi.single j 1) =
      spatialPiCoordinates d ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)) := by
    rw [← spatialPiCoordinates_single, sideHundredLattice_apply, spatialFramePi_apply, map_smul]
  ext ⟨i, α⟩
  rw [physicalCellPeriod, physicalCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
    physicalLatticeEquiv_apply]
  by_cases hα : α = 0
  · subst α
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, Fin.succ_ne_zero, eq_comm]
    · rw [spatialRealChange_spatial, hv, hs, spatialPiCoordinates_apply]
      simp
  · rw [spatialRealChange_other _ _ _ _ hα]
    simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, physicalSpatialTranslate_imaginary _ _ _ hα, hα]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Propagation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Weak propagation on the source's actual moving fibers. All artificial
boxes, cutoff masses, defining-function extensions, and face cancellations
are constructed here. The remaining inputs are the actual current/PDE and
boundary conditions, not an assumed energy or Laplacian estimate. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem physicalCutoffConstant_nonneg {d k : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) : 0 ≤ physicalCutoffConstant c :=
  (Classical.choose_spec (exists_uniform_physical_weighted_cutoff_bound c)).1

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_ExtendedCurrentFacts
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem physicalNullHeight_ne_zero_on_domain {d : ℕ} {a : ℝ} (ha : 0 < a)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
    physicalNullHeight d x ≠ 0 :=
  norm_pos_iff.mp (ha.trans_le (physicalNullHeight_on_closed_fiber d a ha x hx.1.1.le hx.2.le))

theorem extendedPhysicalBackground_scaled_hessian {d : ℕ} (a : ℝ) (ha : 0 < a)
    (lam : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * extendedPhysicalBackground d a ha y) x =
      lam • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x := by
  have hg := awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous
    (physicalBackground d) (physicalNullHeight_on_closed_fiber d a ha x ht hr)
  rw [show (fun y => lam * extendedPhysicalBackground d a ha y) =
    (fun y => lam • extendedPhysicalBackground d a ha y) from rfl,
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_smul OAI.Analysis.Calculus.Quaternion.threeSlots ((contDiff_extendedPhysicalBackground d a ha).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  change extendedPhysicalBackground d a ha =ᶠ[𝓝 x] physicalBackground d at hg
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots hg]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LocalPeriodicExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric OAI.Analysis.PDE.Variational OAI.Analysis.Calculus.SmoothExtension OAI.Analysis.PDE.Green
open scoped Topology ContDiff Manifold

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]

/-- A compact subset of a smooth open patch admits a compactly supported
cutoff equal to one on a neighborhood, with the product extending smoothly
even when the original function is not smooth outside the patch. -/
theorem exists_compact_localizing_weight {C U : Set E} (hC : IsCompact C)
    (hU : IsOpen U) (hCU : C ⊆ U) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x ∈ C, ρ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      ContDiff ℝ ∞ (fun x => ρ x * u x) := by
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact hC hU hCU (k := ⊤)
  obtain ⟨R, hR, hCR⟩ := hC.isBounded.exists_pos_norm_le
  have hsub : C ⊆ interior (closedBall (0 : E) (R + 1)) := by
    intro x hx
    apply isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall
    simp only [mem_ball, dist_zero_right]
    linarith [hCR x hx]
  obtain ⟨β, hβone, hβzero, hβrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E)) hC.isClosed hsub
      (n := (⊤ : ℕ∞))
  have hβ : ContDiff ℝ ∞ β := contMDiff_iff_contDiff.mp β.contMDiff
  have hβc : HasCompactSupport β :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) hβzero
  refine ⟨fun x => χ x * β x, hχ.mul hβ, hβc.mul_left,
    fun x => mul_nonneg (hχrange x).1 (hβrange x).1, ?_, ?_⟩
  · intro x hx
    filter_upwards [hχone x hx, hβone.filter_mono (nhds_le_nhdsSet hx)] with y hy hz
    rw [hy, hz, one_mul]
  · have hf := OAI.Analysis.PDE.Green.contDiff_cutoff_smul hU hχ hχzero hu
    simpa only [smul_eq_mul, mul_right_comm] using hf.mul hβ

/-- Local smoothness near a compact set of representatives gives a genuine
global periodic extension near all its lattice translates. This constructs
an extension only near the selected compact set; no behavior across a
degenerating parameter boundary is assumed. -/
theorem exists_periodic_extension_near_compact
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {C U : Set E} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U)
    (huper : ∀ x z, u (x + L z) = u x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x z, g (x + L z) = g x) ∧
      ∀ x, (∃ z, x + L z ∈ C) → g =ᶠ[𝓝 x] u := by
  obtain ⟨ρ, hρ, hρc, hρ0, hρone, hρu⟩ := exists_compact_localizing_weight hC hU hCU hu
  let D := OAI.Analysis.PDE.Variational.discretePeriodization L ρ
  let B := OAI.Analysis.PDE.Variational.discretePeriodization L (fun x => ρ x * u x)
  have hDc : ContDiff ℝ ∞ D := OAI.Analysis.PDE.Variational.contDiff_discretePeriodization L hL hρ hρc
  have hBc : ContDiff ℝ ∞ B := OAI.Analysis.PDE.Variational.contDiff_discretePeriodization L hL hρu hρc.mul_right
  have hB (x : E) : B x = D x * u x := by
    calc
      B x = ∑' z, ρ (x + L z) * u x := by
        apply tsum_congr
        intro z
        exact congrArg (fun t : ℝ => ρ (x + L z) * t) (huper x z)
      _ = D x * u x := by rw [tsum_mul_right]; rfl
  refine ⟨fun x => OAI.Analysis.Calculus.SmoothExtension.smoothReciprocal (D x) * B x,
    (OAI.Analysis.Calculus.SmoothExtension.contDiff_smoothReciprocal.comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D, B, OAI.Analysis.PDE.Variational.discretePeriodization_add]
  · rintro x ⟨z, hz⟩
    have he : (fun y => ρ (y + L z)) =ᶠ[𝓝 x] (fun _ => 1) :=
      (hρone _ hz).comp_tendsto (continuous_id.add continuous_const).continuousAt
    filter_upwards [he] with y hy
    have hD1 : 1 ≤ D y := by
      rw [← hy]
      exact (OAI.Analysis.Calculus.SmoothExtension.summable_discrete_translates L hL hρc y).le_tsum z (fun j _ => hρ0 _)
    rw [hB, ← mul_assoc, OAI.Analysis.Calculus.SmoothExtension.smoothReciprocal_mul hD1, one_mul]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LocalLatticeExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem finite_splitLatticeShift_norm (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (R : ℝ) : {z : Submodule.span ℤ (Set.range b) | ‖splitLatticeShift e b z‖ ≤ R}.Finite := by
  let A : E →L[ℝ] P := (ContinuousLinearMap.fst ℝ P V).comp e.toContinuousLinearMap
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : P))
    (r := ‖A‖ * R))
  apply (hf.preimage Subtype.val_injective.injOn).subset
  intro z hz
  refine ⟨?_, z.property⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hAz : A (splitLatticeShift e b z) = z := by simp [A, splitLatticeShift]
  rw [← hAz]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg A))

/-- Smooth local data on a full periodic cylinder can be extended near any
compact transverse part, preserving the exact lattice and every derivative
there. The extension is constructed separately for each compact part. -/
theorem exists_smooth_lattice_extension_near
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {U : Set E} (hU : IsOpen U)
    (hCU : ∀ x, (e x).2 ∈ C → x ∈ U)
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀ x, (e x).2 ∈ C → g =ᶠ[𝓝 x] u := by
  let K := e.symm '' (parallelepiped b ×ˢ C)
  have hK : IsCompact K := (b.parallelepiped.isCompact.prod hC).image e.symm.continuous
  have hKU : K ⊆ U := by
    rintro x ⟨⟨p, v⟩, hp, rfl⟩
    exact hCU _ (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp.2)
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + splitLatticeShift e b z = e.symm ((e x).1 + (z : P), (e x).2) := by
    apply e.injective
    simp only [splitLatticeShift, map_add, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp
  obtain ⟨g, hg, hgp, hgu⟩ := exists_periodic_extension_near_compact
    (splitLatticeShift e b) (finite_splitLatticeShift_norm e b) hK hU hKU u hu
    (fun x z => by rw [hshift]; exact huper x z)
  refine ⟨g, hg, ?_, ?_⟩
  · intro x z
    rw [← hshift]
    exact hgp x z
  · intro x hx
    apply hgu
    refine ⟨-ZSpan.floor b (e x).1, ?_⟩
    rw [hshift]
    apply mem_image_of_mem
    refine ⟨?_, hx⟩
    simpa only [ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg] using
      ZSpan.fundamentalDomain_subset_parallelepiped b (ZSpan.fract_mem_fundamentalDomain b (e x).1)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Green
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

/-- First Green identity for the original real differential operator on a
rotated lattice cell. The chart is used only to cancel artificial faces. -/
theorem real_operator_first_green_lattice
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r
      (fun i x => u x * OAI.Analysis.PDE.Green.realFlux (fun j => EuclideanSpace.single j 1) K v i x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    -(∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, ∑ j, K i j x * fderiv ℝ u x (EuclideanSpace.single i 1) *
        fderiv ℝ v x (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : (euclideanLatticeCell c L a b ∩ {x | r x < 0}) ⊆ _)
  have hF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hv
  have hQ : IntegrableOn (fun x => ∑ i, fderiv ℝ u x (d i) * OAI.Analysis.PDE.Green.realFlux d K v i x)
      (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (continuous_finsetSum _
      (fun i _ => (OAI.Analysis.PDE.Green.continuous_directional hu (d i)).mul (hF i).continuous))
  have hO : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i))
      (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (hF i) (d i))))
  have he := integral_divergence_euclidean_lattice_zero c L a b hab
    (fun i x => u x * OAI.Analysis.PDE.Green.realFlux d K v i x) (fun i => hu.mul (hF i)) hr hrne
    (fun x hx => by simp only [huz x hx, zero_mul, mul_zero, Finset.sum_const_zero]) hface
  change (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (fun y => u y * OAI.Analysis.PDE.Green.realFlux d K v i y) x (d i)) = 0 at he
  simp_rw [OAI.Analysis.PDE.Green.weightedFlux_divergence d _ hF hu] at he
  rw [integral_add hQ hO] at he
  have hquad (x : EuclideanSpace ℝ ι) :
      (∑ i, fderiv ℝ u x (d i) * OAI.Analysis.PDE.Green.realFlux d K v i x) =
        ∑ i, ∑ j, K i j x * fderiv ℝ u x (d i) * fderiv ℝ v x (d j) := by
    simp only [OAI.Analysis.PDE.Green.realFlux, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hquad, OAI.Analysis.PDE.Green.realFlux_divergence d K hK hv hdiv] at he
  exact eq_neg_of_add_eq_zero_right he

theorem quaternion_current_first_green_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) v p x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    -(∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (OAI.Analysis.PDE.Green.realCoefficientCLM e p q).contDiff.comp hA
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_first_green_lattice c L a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hd hrne huz hface
  have hform (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian v x p q :=
    OAI.Analysis.PDE.Green.realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian v x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hv.contDiffAt)
  simpa only [hform, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.realGradient, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Quaternion
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem moore_cofactor_first_green_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) v p x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    -(∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_first_green_lattice e c L a b hab hA
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hrne huz hface
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt)] using h

theorem moore_cofactor_energy_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u p x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, (-u x) *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) =
    ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
  have h := moore_cofactor_first_green_lattice e c L a b hab hψ (hu.of_le (by norm_num))
    hu hr hrne huz hface
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient u x q) =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
    simp_rw [mul_assoc]
    exact OAI.Analysis.PDE.Green.realCoefficients_quadratic _ e (OAI.Analysis.PDE.Dirichlet.realGradient u x)
  simp_rw [he] at h
  simp_rw [neg_mul]
  rw [integral_neg, h, neg_neg]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Energy_CellComparison
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The determinant-energy comparison on periodic spatial cells. -/

noncomputable section
namespace OAI.Analysis.PDE.Energy

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
  OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem determinant_energy_comparison_of_background_bound {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s)}
    (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hu0 : ∀ x ∈ S, u x ≤ 0)
    (hpos : ∀ x ∈ S, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ S, ∃ w : Fin (n + 2) → Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w)
    (hbound : cofactorBackgroundMass e S B u ≤ ((n : ℝ) + 2) *
      determinantMass e S (fun y => B y + u y) u) :
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * determinantMass e S (fun y => B y + u y) u ≤
      determinantMass e S (fun y => B y + u y) u + determinantSegmentEnergy e S B u ∧
    determinantMass e S (fun y => B y + u y) u + determinantSegmentEnergy e S B u ≤
      determinantMass e S (fun y => B y + u y) u := by
  let X := determinantMass e S (fun y => B y + u y) u
  let Y := cofactorBackgroundMass e S B u
  have hX : 0 ≤ X := by
    apply setIntegral_nonneg hS
    intro x hx
    exact mul_nonneg (neg_nonneg.mpr (hu0 x hx))
      (OAI.LinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos x hx))
  have hY : 0 ≤ Y := by
    apply setIntegral_nonneg hS
    intro x hx
    obtain ⟨w, hw⟩ := hrank x hx
    rw [hw]
    exact mul_nonneg (neg_nonneg.mpr (hu0 x hx))
      (OAI.LinearAlgebra.Moore.mooreDifferential_outer_nonneg _ w (hpos x hx))
  have hdim : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast <;> ring
  have hc := segment_energy_comparison (n + 1) hX hY (by rw [hdim]; exact hbound)
  dsimp only at hc
  rw [integral_segment] at hc
  have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hn] at hc
  change _ ≤ X + determinantSegmentEnergy e S B u ∧ determinantMass e S (fun y => B y + u y) u +
    determinantSegmentEnergy e S B u ≤ X
  rw [determinant_segment_energy_formula e hS hb hB hu hrank]
  have hn3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
  have hn2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [hn3, hn2] at hc
  simpa only [X, Y] using hc

end OAI.Analysis.PDE.Energy
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Comparison
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem moore_cofactor_energy_lattice_nonneg {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u p x))
    (hpos : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)).PosSemidef) :
    0 ≤ ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, (-u x) *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  rw [moore_cofactor_energy_lattice e c L a b hab hψ hu hr hrne huz hface]
  apply setIntegral_nonneg ((measurableSet_euclideanLatticeCell c L a b).inter
    (isOpen_lt hr.continuous continuous_const).measurableSet)
  intro x hx
  exact (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)).mp
    (OAI.LinearAlgebra.Moore.mooreCofactor_posSemidef _ (hpos x hx)) _

theorem cofactor_background_bound_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {B r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) p q) u p x))
    (hpos : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef) :
    OAI.Analysis.PDE.Energy.cofactorBackgroundMass e (euclideanLatticeCell c L a b ∩ {x | r x < 0}) B u ≤
      (n : ℝ) * OAI.Analysis.PDE.Energy.determinantMass e (euclideanLatticeCell c L a b ∩ {x | r x < 0})
        (fun y => B y + u y) u := by
  let A := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y)
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : (euclideanLatticeCell c L a b ∩ {x | r x < 0}) ⊆ _)
  have hXi := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (OAI.Analysis.PDE.Energy.continuous_mass_integrand e (hB.add hu) hu.continuous)
  have hYi := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (OAI.Analysis.PDE.Energy.continuous_background_integrand e hB hu)
  have hp (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) =
        (n : ℝ) * ((-u x) * OAI.LinearAlgebra.Moore.mooreDet n (A x)) -
          (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) := by
    have he : OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) +
        OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) = (n : ℝ) * OAI.LinearAlgebra.Moore.mooreDet n (A x) := by
      rw [← OAI.LinearAlgebra.Moore.mooreDifferential_add,
        ← OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) x]
      exact OAI.LinearAlgebra.Moore.mooreDifferential_self n (A x)
    linear_combination (-u x) * he
  have hg := moore_cofactor_energy_lattice_nonneg e c L a b hab (hB.add hu)
    (hu.of_le (by norm_num)) hr hrne huz hface hpos
  change 0 ≤ ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
    (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) at hg
  simp_rw [hp] at hg
  rw [integral_sub (hXi.const_mul _) hYi, integral_const_mul] at hg
  exact sub_nonneg.mp hg

/-- The normalized determinant-energy comparison, with the manuscript's
constants, on an arbitrary spatial lattice cell. -/
theorem normalized_determinant_energy_comparison_lattice {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {B r u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) p q) u p x))
    (hu0 : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x ≤ 0)
    (hpos : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w)
    {lam : ℝ} (hlam : 0 < lam)
    (heq : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) = lam * μ x) :
    let S := euclideanLatticeCell c L a b ∩ {x | r x < 0}
    let X₀ := ∫ x in S, (-u x) * μ x
    let E := OAI.Analysis.PDE.Energy.determinantSegmentEnergy e S B u / lam
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ X₀ + E ∧ X₀ + E ≤ X₀ := by
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : (euclideanLatticeCell c L a b ∩ {x | r x < 0}) ⊆ _)
  have hS : MeasurableSet (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    (measurableSet_euclideanLatticeCell c L a b).inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hbound := cofactor_background_bound_lattice e c L a b hab hB hu hr hrne huz hface hpos
  have h := OAI.Analysis.PDE.Energy.determinant_energy_comparison_of_background_bound e hS hb hB hu hu0 hpos hrank
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hbound)
  rw [OAI.Analysis.PDE.Energy.determinantMass_of_equation e hS _ _ _ lam heq] at h
  exact OAI.Analysis.PDE.Energy.scaled_energy_comparison hlam h

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_FiberHessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Spatial restrictions of the actual quaternionic Hessian. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore

theorem second_fderiv_comp_affine
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (c : F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (x a b : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (c + L y))) x a b =
      fderiv ℝ (fderiv ℝ f) (c + L x) (L a) (L b) := by
  have hg : ContDiff ℝ 2 (fun z => f (c + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [second_fderiv_comp_linear L hg]
  have hfirst : fderiv ℝ (fun z => f (c + z)) = fun z => fderiv ℝ f (c + z) :=
    funext (fun z => fderiv_comp_add_left c)
  rw [hfirst, fderiv_comp_add_left]

theorem spatialInjection_coordinate (n s : ℕ) (i : Fin n) (α : Fin s) :
    spatialInjection n s (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) = OAI.Analysis.PDE.Dirichlet.coordinateVector (i.succ, α) := by
  ext ⟨j, β⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [spatialInjection, spatialInjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]
  · simp [spatialInjection, spatialInjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]

/-- Restriction to a fixed extended time gives exactly the spatial Hessian block. -/
theorem quaternionHessian_fiberEmbedding {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hf : ContDiff ℝ 2 f)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => f (fiberEmbedding n s z x)) y =
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (fiberEmbedding n s z y)).submatrix Fin.succ Fin.succ := by
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian, fiberEmbedding,
    second_fderiv_comp_affine (spatialInjection n s) (timeInjection n s z) hf,
    spatialInjection_coordinate, Matrix.submatrix_apply]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_FiberEnergy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Identification of the full-coordinate combined energy with the spatial
determinant-segment energy to which periodic-cell Green's identity applies. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_fiberSection {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    {k : ℕ∞ω} (hf : ContDiff ℝ k f) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) :
    ContDiff ℝ k (fun y => f (fiberEmbedding n s z y)) :=
  hf.comp ((contDiff_fiberEmbedding n s k).comp (contDiff_const.prodMk contDiff_id))

theorem determinantSegmentEnergy_fiber_eq {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (V : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) :
    OAI.Analysis.PDE.Energy.determinantSegmentEnergy e V
      (fun y => B (fiberEmbedding n s z y)) (fun y => u (fiberEmbedding n s z y)) =
    ∫ y in V, spatialPencilEnergyDensity e B u (fiberEmbedding n s z y) := by
  rw [OAI.Analysis.PDE.Energy.determinantSegmentEnergy_eq_potential_integral e V
    (contDiff_fiberSection hB z) (contDiff_fiberSection hu z)]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold spatialPencilEnergyDensity
  apply congrArg (fun v : ℝ => u (fiberEmbedding n s z y) * v)
  apply intervalIntegral.integral_congr
  intro t ht
  have hseg : ContDiff ℝ 2 (fun x => B x + t * u x) :=
    hB.add (contDiff_const.mul hu)
  have h := quaternionHessian_fiberEmbedding e hseg z y
  simpa only [smul_eq_mul] using congrArg (OAI.LinearAlgebra.Moore.mooreDet n) h

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Comparison
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The determinant-energy comparison on the source's actual moving physical
fibers. The periodic box and regular defining function are constructed, not
hypotheses of the comparison. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem cofactor_firstFlux_periodic_add {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hψ : ∀ x, ψ (x + w) = ψ x) (hu : ∀ x, u (x + w) = u x)
    (p : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    u (x + w) * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q)
        u p (x + w) =
      u x * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q)
        u p x := by
  simp only [realFlux, hu, quaternionHessian_periodic_add e ψ w hψ,
    fderiv_periodic_add u w hu]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_IntegrableEnergy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore OAI.Analysis.Calculus.Current
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder

/-- Only integrability on the fiber, not global continuity of the current,
is needed to identify the actual combined energy. This applies to currents
which are smooth near the physical fibers but singular elsewhere. -/
theorem setFiberCombinedEnergy_eq_spatial_integrable {n s : ℕ}
    (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)} {V : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (hV : Bornology.IsBounded V)
    (hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' S = V)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hm : IntegrableOn (fun y => (-u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) *
      (A (OAI.Analysis.PDE.Green.fiberEmbedding n s z y) 0 0).re) V) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z =
      (∫ y in V, (-u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) * (A (OAI.Analysis.PDE.Green.fiberEmbedding n s z y) 0 0).re) +
      OAI.Analysis.PDE.Energy.determinantSegmentEnergy e V
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) / lam := by
  have hf : Continuous (OAI.Analysis.PDE.Green.fiberEmbedding n s z) :=
    (OAI.Analysis.PDE.Green.continuous_fiberEmbedding n s).comp (continuous_const.prodMk continuous_id)
  have he : IntegrableOn (fun y =>
      OAI.Analysis.PDE.Green.spatialPencilEnergyDensity e B u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) V :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hV
      ((OAI.Analysis.PDE.Green.continuous_spatialPencilEnergyDensity e hB hu).comp hf)
  unfold OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.PDE.Green.combinedEnergyDensity
  rw [hfiber, integral_add hm (he.const_mul _), integral_const_mul,
    OAI.Analysis.PDE.Green.determinantSegmentEnergy_fiber_eq e V (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) z]
  ring

theorem setFiberCombinedEnergy_comparison_lattice_integrable {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s)}
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hr : ContDiff ℝ 2 r)
    (hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z) ⁻¹' S =
      (euclideanLatticeCell c L a b) ∩ {y | r y < 0})
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ))
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hm : IntegrableOn (fun y => (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) *
      (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re) ((euclideanLatticeCell c L a b) ∩ {y | r y < 0}))
    (hrne : ∀ y ∈ euclideanLatticeCell c L a b, r y = 0 → fderiv ℝ r y ≠ 0)
    (huz : ∀ y, r y = 0 → u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y)) p q)
        (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) p y))
    (hu0 : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) ≤ 0)
    (hpos : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y) =
          lam * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re) :
    let X₀ := ∫ y in (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z) ⁻¹' S,
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z ∧
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z ≤ X₀ := by
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {y | r y < 0}) ⊆ _)
  have h := normalized_determinant_energy_comparison_lattice e c L a b hab
    (OAI.Analysis.PDE.Green.contDiff_fiberSection hB z) (OAI.Analysis.PDE.Green.contDiff_fiberSection hu z) hr hrne huz hface hu0 hpos hrank
    hlam heq
  dsimp only at h ⊢
  rw [hfiber, setFiberCombinedEnergy_eq_spatial_integrable e lam z hb hfiber A hB hu hm]
  exact h

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Compact
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Matrix Matrix.Norms.Elementwise

theorem continuous_spatialPacketEmbedding (d : ℕ) :
    Continuous (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) =>
      spatialPacketEmbedding d p.1 p.2) := by
  simp only [spatialPacketEmbedding_eq_coordinates]
  change Continuous (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) =>
    (physicalSpatialSplit d).symm (spatialPiCoordinates d p.1, p.2))
  exact (physicalSpatialSplit d).symm.continuous.comp
    (((spatialPiCoordinates d).continuous.comp continuous_fst).prodMk continuous_snd)

/-- Compact closed physical cell, in the exact coordinates of the Green integral. -/
theorem isCompact_packetClosedCell {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    IsCompact ((physicalPacketSplit d) ⁻¹' (closedPhysicalSpatialCell R ×ˢ
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0})) := by
  have h := ((isCompact_closedPhysicalSpatialCell R).prod
    (OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a τ ha ht 0 (by norm_num))).image
      (continuous_spatialPacketEmbedding d)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext y
  constructor
  · intro hy
    refine ⟨physicalPacketSplit d y, hy, ?_⟩
    dsimp only
    rw [← physicalPacketSplit_symm, MeasurableEquiv.symm_apply_apply]
  · rintro ⟨p, hp, rfl⟩
    change physicalPacketSplit d (spatialPacketEmbedding d p.1 p.2) ∈
      closedPhysicalSpatialCell R ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0}
    rw [← physicalPacketSplit_symm, MeasurableEquiv.apply_symm_apply]
    exact hp

local instance instNormedAddCommGroupMatrixQuaternionRealOfFintype_solutions_4_r7b0089_1 {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
theorem integrable_packet_weighted_physicalCell {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hu : ContinuousOn u {y | spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0}) :
    IntegrableOn (fun y => (-u y) *
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) 0 0).re)
      (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z)) := by
  let S := (physicalPacketSplit d) ⁻¹' (closedPhysicalSpatialCell R ×ˢ
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q ≤ 0})
  have hS := isCompact_packetClosedCell R a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht
  have hp (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hy : y ∈ S) :
      spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 := by
    change physicalPacketSplit d y ∈ closedPhysicalSpatialCell R ×ˢ
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q ≤ 0} at hy
    rw [physicalPacketSplit_apply] at hy
    exact hy.2
  have huc : ContinuousOn u S := hu.mono (fun y hy => hp y hy)
  have hAc : ContinuousOn (fun y =>
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) 0 0).re) S := by
    intro y hy
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht
      ((hp y hy).trans (show (0 : ℝ) ≤ 1 by norm_num))
    have hn : physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ∈
        OAI.Analysis.Calculus.Current.currentNonzeroDomain d := by
      change (physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).2 none ≠ 0
      rw [physicalToNullCurrentPoint_fiber_imaginary]
      exact hreg.1
    have hc := (latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v _ hn).continuousAt
    have hf : Continuous (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) :=
      (OAI.Analysis.PDE.Green.continuous_fiberEmbedding (d + 1) 3).comp (continuous_const.prodMk continuous_id)
    have htc : Continuous (OAI.Analysis.Calculus.Current.timeComponent (d := d)) := by
      unfold OAI.Analysis.Calculus.Current.timeComponent
      apply Continuous.div_const
      apply Quaternion.continuous_re.comp
      fun_prop
    have hpnull : Continuous (physicalToNullCurrentPoint d) := by
      unfold physicalToNullCurrentPoint
      fun_prop
    simp only [physicalLatticeCurrent_time_entry]
    exact (htc.continuousAt.comp (hc.comp (x := y)
      (f := fun y => physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))
      (hpnull.comp hf).continuousAt)).continuousWithinAt
  apply ((huc.neg.mul hAc).integrableOn_compact (μ := volume) hS).mono_set
  rw [physicalPacketSplit_latticeCell]
  exact preimage_mono (Set.prod_mono subset_rfl (fun q hq =>
    show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q ≤ 0 from
      (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0 from hq).le))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_IntegrableEnergy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder

/-- Physical energy comparison for the literal packet current. Its fiber
integrability is proved; no global extension of the current is required. -/
theorem packet_combined_energy_comparison {n : ℕ} {ι : Type*} [Fintype ι]
    (R₀ : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hBperiod : ∀ j y, B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huperiod : ∀ j y, u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huz : ∀ y, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z)
        (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) y) = 0 → u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y) =
          lam * (physicalLatticeCurrent R₀ h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
        (physicalLatticeCurrent R₀ h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R₀ a)
      (physicalLatticeCurrent R₀ h a κ cR cI v) B u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by
  let c : (Fin (n + 2) × Fin 3) ≃ Fin ((n * 3 + 5) + 1) :=
    finProdFinEquiv.trans (finCongr (by omega))
  obtain ⟨R, hR, hneg, hzero, hbound, hreg⟩ :=
    OAI.Analysis.PDE.Green.exists_physical_spatial_defining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht'
  let L := sideHundredLattice (spatialFramePi R₀)
  let M := spatialCellLatticeMap c L
  let r := fun y => R (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) y)
  let cp := OAI.Analysis.PDE.Green.physicalOptionCoordinates c
  let lo := OAI.Analysis.PDE.Green.physicalBoxLower cp
  let hi := OAI.Analysis.PDE.Green.physicalBoxUpper cp
  have hcell : (spatialFiberEquiv L '' OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) =
      euclideanLatticeCell c M lo hi ∩ {y | r y < 0} := by
    rw [OAI.Analysis.PDE.Green.physicalSpatialFiber_eq_cell c a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht' hneg]
    exact (spatialLattice_sublevel_image c L lo hi R).symm
  have hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z) ⁻¹' physicalLatticeEnergyCell R₀ a =
      euclideanLatticeCell c M lo hi ∩ {y | r y < 0} :=
    (physicalLatticeEnergyCell_fiber R₀ a z).trans hcell
  have hface : CompatibleLatticeFaces c M lo hi r (fun p y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)) p q)
        (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) p y) := by
    apply physical_spatial_lattice_faces c L R hbound
    intro p j y
    exact OAI.Analysis.PDE.Green.cofactor_firstFlux_periodic_add e
      (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
      (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) (spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))
      (fun x => by rw [hBperiod j x, huperiod j x]) (huperiod j) p y
  have hm := integrable_packet_weighted_physicalCell R₀ h a hh ha κ cR cI v z ht
    (OAI.Analysis.PDE.Green.contDiff_fiberSection hu z).continuous.continuousOn
  rw [hcell] at hm
  have hc := setFiberCombinedEnergy_comparison_lattice_integrable e lam hlam c M lo hi
    (OAI.Analysis.PDE.Green.physicalBoxLower_le_upper cp) z
    ((hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1)).contDiff) hfiber
    (physicalLatticeCurrent R₀ h a κ cR cI v) hB hu hm (fun y _ => hreg y)
    (fun y hy => huz y ((hzero _).mp hy)) hface
    (fun y hy => hu0 y (hcell.symm ▸ hy))
    (fun y hy => hpos y (hcell.symm ▸ hy))
    (fun y hy => hrank y (hcell.symm ▸ hy))
    (fun y hy => heq y (hcell.symm ▸ hy))
  dsimp only at hc ⊢
  rw [physicalLatticeEnergyCell_fiber] at hc
  refine ⟨?_, hc⟩
  apply le_trans (mul_nonneg (by positivity) ?_) hc.1
  have hS : MeasurableSet (spatialFiberEquiv L ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) := by
    rw [hcell]
    exact (measurableSet_euclideanLatticeCell c M lo hi).inter
      (isOpen_lt ((hR.of_le (by norm_num : (0 : ℕ∞ω) ≤ 3)).continuous.comp
        (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1)).continuous) continuous_const).measurableSet
  apply setIntegral_nonneg hS
  intro y hy
  have hd := OAI.LinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos y hy)
  rw [heq y hy] at hd
  exact mul_nonneg (neg_nonneg.mpr (hu0 y hy)) ((mul_nonneg_iff_of_pos_left hlam).mp hd)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Comparison
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem physicalBackground_fiber (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalBackground d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) =
      spatialBackgroundFunction d (OAI.Analysis.PDE.Green.energyComplexTime z) y := by
  simp only [physicalBackground, physicalToNullCurrentPoint_imaginary,
    OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialBackgroundFunction, Function.comp_apply]

theorem extendedPhysicalBackground_spatialPeriod {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (a : ℝ) (ha : 0 < a) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (j : Fin (d + 1)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    extendedPhysicalBackground d a ha
        (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (y + spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      extendedPhysicalBackground d a ha (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) := by
  have hp : OAI.Analysis.PDE.Green.physicalSpatialProjection d (y + spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))) =
      OAI.Analysis.PDE.Green.physicalSpatialProjection d y := by
    ext i
    simp [OAI.Analysis.PDE.Green.physicalSpatialProjection_apply, spatialFiberEquiv_apply, spatialFiberChange,
      OAI.Analysis.PDE.Dirichlet.coordinateVector]
  simp only [extendedPhysicalBackground, awayZeroExtension, physicalNullHeight,
    physicalBackground, physicalToNullCurrentPoint_imaginary, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, hp]

theorem scaled_outer_exists {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin n → Quaternion ℝ) :
    ∃ w : Fin n → Quaternion ℝ, c • OAI.Analysis.Calculus.Quaternion.outer v = OAI.Analysis.Calculus.Quaternion.outer w := by
  refine ⟨Real.sqrt c • v, ?_⟩
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.Calculus.Quaternion.outer, Matrix.smul_apply, Pi.smul_apply, Quaternion.star_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, Real.sq_sqrt hc]

theorem extendedPhysicalBackground_fiber_rank_one {d : ℕ}
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (hlam : 0 ≤ lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (hr : spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    ∃ w : Fin (d + 1) → Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * extendedPhysicalBackground d a ha
        (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)) y = OAI.Analysis.Calculus.Quaternion.outer w := by
  have ht' : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).1‖ := by
    simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using ht
  have hr' : OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≤ 0 := by
    simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using hr
  have hy : physicalNullHeight d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≠ 0 := norm_pos_iff.mp
    (ha.trans_le (physicalNullHeight_on_closed_fiber d a ha _ ht' hr'))
  rw [OAI.Analysis.PDE.Green.quaternionHessian_fiberEmbedding OAI.Analysis.Calculus.Quaternion.threeSlots
    ((contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
    extendedPhysicalBackground_scaled_hessian a ha lam _ ht' hr',
    physicalBackground_hessian_rank_one d _ hy, smul_smul]
  exact scaled_outer_exists (mul_nonneg hlam (by norm_num)) _

theorem extendedPhysical_background_energy_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (lam : ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v)
      (fun x => lam * extendedPhysicalBackground d a ha x) u z =
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v)
      (fun x => lam * physicalBackground d x) u z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  have hg := (extendedPhysical_fields_eq_near_fiber R h a ha κ cR cI v z ht hy).2
  apply combinedEnergyDensity_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots lam rfl _ Filter.EventuallyEq.rfl
  filter_upwards [hg] with x hx
  rw [hx]

/-- Positivity and two-sided comparison for the literal packet energy and
the literal rational background. No rank-one or energy-positivity hypothesis
is needed: both are consequences of the displayed formulas and equation. -/
theorem actual_packet_energy_comparison {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ} (hu : ContDiff ℝ 3 u)
    (huperiod : ∀ j y, u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z
      (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
        u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huz : ∀ y, spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 →
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)), u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (heq : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y) =
            lam * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
        (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground (n + 1) x) u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by
  let B := fun x => lam * extendedPhysicalBackground (n + 1) a ha x
  have hB : ContDiff ℝ 3 B :=
    (contDiff_const.mul (contDiff_extendedPhysicalBackground (n + 1) a ha)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hmem (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      y ∈ (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z) ⁻¹' physicalLatticeEnergyCell R a := by
    rwa [physicalLatticeEnergyCell_fiber]
  have hH (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    have hg := (extendedPhysical_fields_eq_near_fiber R h a ha κ cR cI v z ht (hmem y hy)).2
    have hc : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 => OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) := by
      unfold OAI.Analysis.PDE.Green.fiberEmbedding
      fun_prop
    filter_upwards [hg.comp_tendsto hc.continuousAt] with w hw
    change extendedPhysicalBackground (n + 1) a ha (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) =
      physicalBackground (n + 1) (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) at hw
    dsimp only [B]
    rw [hw, physicalBackground_fiber]
  have hb := packet_combined_energy_comparison R h a hh ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam hlam z ht ht'
    hB hu (fun j y => congrArg (fun q : ℝ => lam * q)
      (extendedPhysicalBackground_spatialPeriod _ a ha z j y)) huperiod huz hu0
    (fun y hy => by rw [hH y hy]; exact hpos y hy)
    (fun y hy => extendedPhysicalBackground_fiber_rank_one a ha lam hlam.le z ht y (by
      have hr := (physicalLatticeEnergyCell_fiber_defining_neg R a z (hmem y hy)).le
      simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
        Function.comp_apply] using hr))
    (fun y hy => by rw [hH y hy]; exact heq y hy)
  dsimp only at hb ⊢
  dsimp only [B] at hb
  rw [extendedPhysical_background_energy_eq R h a ha κ cR cI v lam u z ht] at hb
  exact hb

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Hessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise

theorem quaternionHessian_fiberEmbedding_at {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hf : ContDiffAt ℝ 2 f (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => f (OAI.Analysis.PDE.Green.fiberEmbedding n s z x)) y =
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)).submatrix Fin.succ Fin.succ := by
  obtain ⟨g, hg, heq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  have hc : Continuous (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s => OAI.Analysis.PDE.Green.fiberEmbedding n s z x) := by
    unfold OAI.Analysis.PDE.Green.fiberEmbedding
    fun_prop
  have hgeq : (fun x => g (OAI.Analysis.PDE.Green.fiberEmbedding n s z x)) =ᶠ[𝓝 y]
      (fun x => f (OAI.Analysis.PDE.Green.fiberEmbedding n s z x)) := heq.comp_tendsto hc.continuousAt
  rw [← OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e hgeq,
    OAI.Analysis.PDE.Green.quaternionHessian_fiberEmbedding e hg, OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e heq]

/-- The PDE written in physical spatial variables is exactly the spatial
block of the full three-slot quaternionic Hessian used by energy propagation. -/
theorem packetPotential_spatial_hessian_at {d : ℕ} (lam : ℝ)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (hu : ContDiffAt ℝ 2 u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))
    (hy : physicalNullHeight d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
        lam * spatialBackgroundFunction d (OAI.Analysis.PDE.Green.energyComplexTime z) w +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z w)) y =
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun x => lam * physicalBackground d x + u x)
        (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).submatrix Fin.succ Fin.succ := by
  have hf : ContDiffAt ℝ 2 (fun x => lam * physicalBackground d x + u x)
      (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) :=
    (contDiffAt_const.mul ((contDiffAt_physicalBackground d _ hy).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).add hu
  simpa only [physicalBackground_fiber] using quaternionHessian_fiberEmbedding_at OAI.Analysis.Calculus.Quaternion.threeSlots z y hf

theorem spatial_coordinateVector_eq_packetEmbedding {d : ℕ} (j : Fin (d + 1)) :
    (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, (0 : Fin 3)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) =
      spatialPacketEmbedding d (EuclideanSpace.single (finSuccEquiv d j) 1) 0 := by
  rw [spatialPacketEmbedding_eq_coordinates, spatialPiCoordinates_single]
  ext ⟨i, α⟩
  fin_cases α <;> simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
    OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply, Pi.single_apply, eq_comm]

theorem fiberEmbedding_add_packetEmbedding_real {d : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (v : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (y + spatialPacketEmbedding d v 0) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y - physicalSpatialTranslate v := by
  rw [spatialPacketEmbedding_eq_coordinates]
  ext ⟨i, α⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · fin_cases α <;> simp [OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero, physicalSpatialTranslate_time,
      physicalSpatialTranslate_imaginary]
  · fin_cases α <;> simp [OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
      OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply, physicalSpatialTranslate_spatial,
      physicalSpatialTranslate_imaginary, spatialPiCoordinates_apply]

theorem physicalCellPeriod_to_fiberPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (j : Fin (d + 1)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z
      (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
        u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) := by
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_lattice,
    fiberEmbedding_add_packetEmbedding_real]
  simpa only [physicalCellPeriod_eq, sub_eq_add_neg] using hp j (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_PeriodBasis
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module Function OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem packetSpatialBasis_period {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (j : Fin (d + 1)) :
    (physicalSpatialSplit d).symm (packetSpatialBasis R j, 0) =
      spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)) := by
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_eq_coordinates,
    spatialPiCoordinates_single, spatialFiberEquiv_physicalEmbedding,
    physicalSpatialSplit_symm]
  congr 1
  simp [packetSpatialBasis]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_FullSplit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff

theorem fullPhysicalSplit_snd_fst (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (fullPhysicalSplit d x).2.1 = OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x := OAI.Analysis.PDE.Green.timeSpaceEquiv_fst _ _ _

theorem fullPhysicalSplit_symm (d : ℕ) (p : Fin (d + 1) → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (q : Option (Fin d) → ℂ) :
    (fullPhysicalSplit d).symm (p, z, q) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.physicalSpatialEmbedding d p q) := OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply _ _ _ _

theorem fullPhysicalSplit_fullProjection (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.fullPhysicalProjection d x =
      (OAI.Analysis.PDE.Green.energyComplexTime (fullPhysicalSplit d x).2.1, (fullPhysicalSplit d x).2.2) := by
  obtain ⟨⟨p, z, q⟩, rfl⟩ := (fullPhysicalSplit d).symm.surjective x
  rw [ContinuousLinearEquiv.apply_symm_apply, fullPhysicalSplit_symm,
    OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding]

theorem fullPhysicalSplit_period {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    (fullPhysicalSplit d).symm (packetSpatialBasis R j, 0) = physicalCellPeriod c R j := by
  rw [show (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) = (0, 0) from rfl,
    fullPhysicalSplit_symm, ← physicalSpatialSplit_symm, packetSpatialBasis_period]
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_lattice]
  have he := fiberEmbedding_add_packetEmbedding_real (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1))
  have hz : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 0 0 = 0 := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero, OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ, PiLp.zero_apply]
  simpa only [zero_add, hz, zero_sub, physicalCellPeriod_eq] using he

theorem latticePeriodic_full_of_cell_period {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) u := by
  apply latticePeriodic_of_basis_periods
  intro j
  rw [fullPhysicalSplit_period c R j]
  exact hp j

theorem cell_period_of_latticePeriodic_full {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) u)
    (j : Fin (d + 1)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    u (x + physicalCellPeriod c R j) = u x := by
  let z : Submodule.span ℤ (range (packetSpatialBasis R)) :=
    ⟨packetSpatialBasis R j, Submodule.subset_span (mem_range_self j)⟩
  have he : x + physicalCellPeriod c R j = (fullPhysicalSplit d).symm
      (((fullPhysicalSplit d) x).1 + (z : Fin (d + 1) → ℝ), ((fullPhysicalSplit d) x).2) := by
    rw [← fullPhysicalSplit_period c R j]
    apply (fullPhysicalSplit d).injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp [z]
  rw [he]
  exact hp x z

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LargeBackground
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem largeBackground_pos (d : ℕ) {h : ℝ} (hh : 0 < h) : 0 < largeBackground d h :=
  inv_pos.mpr (pow_pos hh _)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_LocalRegularity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

theorem PacketLocalSmooth.contDiffAt {d : ℕ} {a : ℝ}
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : PacketLocalSmooth d a u)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) : ContDiffAt ℝ ∞ u x := by
  obtain ⟨U, hU, hu, hcontains⟩ := hu
  exact (hu x (hcontains x ht hr)).contDiffAt (hU.mem_nhds (hcontains x ht hr))

theorem isCompact_packetCompactTransverse (d : ℕ) (a : ℝ) (ha : 0 < a)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (ht : ∀ z ∈ T, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    IsCompact (packetCompactTransverse d a T) := by
  let f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) →
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
    fun p => (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)
  have hf : ContinuousOn f (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
    intro p hp
    have hc : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
        (OAI.Analysis.PDE.Green.energyComplexTime p.1, p.2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).continuous.comp continuous_fst).prodMk continuous_snd
    have hi : ContinuousAt (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
        OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2) p :=
      ((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2
        (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hp.2)).continuousAt).comp
          (f := fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
            (OAI.Analysis.PDE.Green.energyComplexTime p.1, p.2)) hc.continuousAt
    exact (continuousAt_fst.prodMk hi).continuousWithinAt
  have heq : f '' (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) = packetCompactTransverse d a T := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨hq.1, ?_⟩
      have hm : OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 ∈
          OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime q.1) '' OAI.Analysis.Calculus.Current.fiberParameterBall d := ⟨q.2, hq.2, rfl⟩
      rw [OAI.Analysis.PDE.Green.physicalFiberInverse_image_closed_ball a (OAI.Analysis.PDE.Green.energyComplexTime q.1) ha (ht q.1 hq.1)] at hm
      exact hm
    · rintro ⟨hp, hq⟩
      have hm : p.2 ∈ OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) '' OAI.Analysis.Calculus.Current.fiberParameterBall d := by
        rw [OAI.Analysis.PDE.Green.physicalFiberInverse_image_closed_ball a (OAI.Analysis.PDE.Green.energyComplexTime p.1) ha (ht p.1 hp)]
        exact hq
      obtain ⟨v, hv, he⟩ := hm
      exact ⟨(p.1, v), ⟨hp, hv⟩, Prod.ext rfl he⟩
  rw [← heq]
  exact (hT.prod (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d)).image_of_continuousOn hf

/-- A locally smooth periodic packet admits a genuine smooth periodic
extension near each compact set of admissible closed fibers. The extension
is chosen after the compact time set, never across its degenerate boundary. -/
theorem exists_packet_local_extension {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {a : ℝ} (ha : 0 < a)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : PacketLocalSmooth d a u)
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (ht : ∀ z ∈ T, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    ∃ g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ, ContDiff ℝ ∞ g ∧
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) g ∧
      ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ T → OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 →
        g =ᶠ[𝓝 x] u := by
  obtain ⟨U, hU, hu, hcontains⟩ := hu
  have hCU (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hx : (fullPhysicalSplit d x).2 ∈ packetCompactTransverse d a T) : x ∈ U := by
    apply hcontains x
    · rw [fullPhysicalSplit_fullProjection]
      exact ht _ hx.1
    · change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
        (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ≤ 0
      rw [fullPhysicalSplit_fullProjection]
      exact hx.2
  obtain ⟨g, hg, hgp, hgu⟩ := exists_smooth_lattice_extension_near
    (fullPhysicalSplit d) (packetSpatialBasis R)
    (isCompact_packetCompactTransverse d a ha hT (fun z hz => (ht z hz).1.le)) hU hCU u hu
    (latticePeriodic_full_of_cell_period c R hp)
  refine ⟨g, hg, hgp, ?_⟩
  intro x hx hr
  apply hgu
  refine ⟨?_, ?_⟩
  · simpa only [fullPhysicalSplit_snd_fst] using hx
  · change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
      (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ≤ 0 at hr
    rwa [fullPhysicalSplit_fullProjection] at hr

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_LocalEnergy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem packetCombinedEnergy_congr_germs {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {u g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    (heq : ∀ y, OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≤ 0 →
      u =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)] g) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u z =
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) g z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  exact combinedEnergyDensity_congr_germ e lam rfl Filter.EventuallyEq.rfl
    (heq y (physicalLatticeEnergyCell_fiber_defining_neg R a z hy).le)

/-- The literal moving energy is smooth on the open annulus under local
solution regularity near its closed fibers. Smooth extensions are constructed
on compact time neighborhoods within the proof. -/
theorem contDiffOn_packetCombinedEnergy_local {d m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : PacketLocalSmooth d a u)
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x) :
    ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u)
      (physicalEnergyAnnulus a) := by
  intro z hz
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_physicalEnergyAnnulus a).mem_nhds hz)
  have hrhalf : 0 < r / 2 := by positivity
  have hTsub : Metric.closedBall z (r / 2) ⊆ physicalEnergyAnnulus a := by
    intro w hw
    apply hrsub
    exact (Metric.mem_closedBall.mp hw).trans_lt (by linarith)
  obtain ⟨g, hg, hgp, hgu⟩ := exists_packet_local_extension c R ha hu hp
    (isCompact_closedBall z (r / 2)) (fun w hw => hTsub hw)
  have hgf : ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) g)
      (physicalEnergyAnnulus a) :=
    (contDiffOn_packetCombinedEnergy R h a hh ha κ cR cI v e lam hg).mono (fun w hw => hw.1)
  apply ((hgf z hz).contDiffAt ((isOpen_physicalEnergyAnnulus a).mem_nhds hz)).congr_of_eventuallyEq
      ?_ |>.contDiffWithinAt
  filter_upwards [Metric.ball_mem_nhds z hrhalf] with w hw
  have hwT : w ∈ Metric.closedBall z (r / 2) := Metric.ball_subset_closedBall hw
  apply packetCombinedEnergy_congr_germs R h a ha κ cR cI v e lam w (hTsub hwT).1.le
  intro y hy
  exact (hgu _ (by rwa [OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding]) hy).symm

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LocalEnergyCylinder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian InnerProductSpace Set
open scoped ContDiff Matrix.Norms.Elementwise

theorem corrected_local_energy_superharmonic {a : ℝ} {F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ}
    (hF : ContDiffOn ℝ ∞ F (physicalEnergyAnnulus a)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hweak : ∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * F z) ≤ δ * ∫ z, η z)
    (hn : ∀ z ∈ physicalEnergyAnnulus a, 0 ≤ F z)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    0 ≤ F z + (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2) ∧
    Δ ((fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => F y + (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2)) :
      OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) z ≤ 0 := by
  have he (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
      16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2 = coordinateCylinderCorrection (0, 1) (0, 2) y := by
    rw [energyComplexTime_norm_sq]
    unfold coordinateCylinderCorrection
    ring
  simp_rw [he]
  apply corrected_energy_of_weak_bound (0, 1) (0, 2) (isOpen_physicalEnergyAnnulus a)
    (hF.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hδ hweak hz (hn z hz)
  rw [← energyComplexTime_norm_sq]
  have hnorm := norm_nonneg (OAI.Analysis.PDE.Green.energyComplexTime z)
  have hbound := hz.2
  nlinarith

/-- The cylinder bound uses only local smoothness of the actual energy on
the open annulus, with no smooth extension through either time boundary. -/
theorem exists_local_energy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, 0 < a → 4 * a ≤ 1 →
    ∀ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiffOn ℝ ∞ F (physicalEnergyAnnulus a) →
    ∀ δ : ℝ, 0 ≤ δ →
    (∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * F z) ≤ δ * ∫ z, η z) →
    (∀ z ∈ physicalEnergyAnnulus a, 0 ≤ F z) → ∀ θ : ℝ,
    (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
      C * (1 + |Real.log (2 * a)|) ^ 3 *
        (F (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ) := by
  obtain ⟨C, hC, hcylinder⟩ := exists_source_cylinder_concentration_constant
  refine ⟨C, hC, ?_⟩
  intro a ha ha4 F hF δ hδ hweak hn θ
  let G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ := fun z => F z + (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2)
  have hQ : ContDiff ℝ ∞ (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 =>
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2)) := by
    simp_rw [energyComplexTime_norm_sq]
    fun_prop
  have hG : ContDiffOn ℝ ∞ G (physicalEnergyAnnulus a) := hF.add hQ.contDiffOn
  have hmem {x : CylinderSpace} (hx : x ∈ cylinderAnnulus a) :
      cylinderEnergyEquiv x ∈ physicalEnergyAnnulus a := by
    change x ∈ cylinderEnergyEquiv ⁻¹' physicalEnergyAnnulus a
    rwa [cylinderEnergyEquiv_preimage_annulus]
  have hGF {x : CylinderSpace} (hx : x ∈ cylinderAnnulus a) :
      F (cylinderEnergyEquiv x) ≤ G (cylinderEnergyEquiv x) := by
    have hz := hmem hx
    have hnorm := norm_nonneg (OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv x))
    have hbound := hz.2
    have hnonneg : 0 ≤ (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv x)‖ ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    dsimp [G]
    linarith
  have hnonneg : ∀ x ∈ cylinderAnnulus a, 0 ≤ (G ∘ cylinderEnergyEquiv) x := by
    intro x hx
    exact (hn _ (hmem hx)).trans (hGF hx)
  have hsuper : ∀ x ∈ cylinderAnnulus a, Δ (G ∘ cylinderEnergyEquiv) x ≤ 0 := by
    intro x hx
    rw [laplacian_comp_cylinderEnergyEquiv]
    exact (corrected_local_energy_superharmonic hF hδ hweak hn _ (hmem hx)).2
  have hbound := hcylinder a ha ha4 (G ∘ cylinderEnergyEquiv)
    (contDiffOn_comp_cylinderEnergyEquiv hG) hnonneg hsuper θ
  have hKU : cylinderShell 1 2 (2 * a) (2 * a) ⊆ cylinderAnnulus a := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hmono := cylinderTimeTrace_mono_on (isOpen_cylinderAnnulus a)
    (contDiffOn_comp_cylinderEnergyEquiv hF) (contDiffOn_comp_cylinderEnergyEquiv hG)
    (by positivity : 0 ≤ 2 * a) hKU (fun x hx => hGF (hKU hx))
  have hinitial : G (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) ≤
      F (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ := by
    have hq := mul_nonneg (div_nonneg hδ (by norm_num : (0 : ℝ) ≤ 4))
      (sq_nonneg ‖OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ))‖)
    dsimp [G]
    nlinarith
  have hlast := mul_le_mul_of_nonneg_left hinitial
    (show 0 ≤ C * (1 + |Real.log (2 * a)|) ^ 3 by positivity)
  simp only [cylinderAngularAverage, Function.comp_apply] at hmono hbound
  exact hmono.trans (hbound.trans hlast)


end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_EnergyCylinder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem packetPropagationError_nonneg {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G) :
    0 ≤ packetPropagationError c b R ε G := by
  unfold packetPropagationError
  exact mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) hG)
    (OAI.Analysis.PDE.Green.physicalCutoffConstant_nonneg b))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_HalfWave
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialFramePi_apply _root_.OAI.Analysis.PDE.Concentration.spatialPiCoordinates_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current
open scoped ContDiff

theorem phaseArgument_physicalNullTime {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (v : Fin d → ℝ) (t : ℝ) :
    OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) (physicalNullTime d t) =
      -t * ‖packetSpatialFrequency κ v‖ := by
  rw [norm_packetSpatialFrequency hκ]
  simp only [OAI.Analysis.Calculus.Current.phaseArgument, OAI.Analysis.Calculus.Current.modeCovector, Fintype.sum_option, OAI.Analysis.Calculus.Current.realPhaseRow, physicalNullTime,
    mul_zero, Finset.sum_const_zero, add_zero]
  ring

theorem planeWave_packetCycleFrequency {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    planeWave (packetCycleFrequency κ v) y =
      Complex.exp ((inner ℝ y (packetSpatialFrequency κ v) : ℝ) * Complex.I) := by
  unfold planeWave packetCycleFrequency
  rw [inner_smul_right]
  congr 2
  field_simp

/-- The sign and normalization are exactly the half-wave convention used by
the transfer theorem: `exp(-I*t*|ξ|) exp(I*x·ξ)`, with angular frequencies. -/
theorem packetBaseWave_eq_halfWave_sum {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 ≤ κ i) (t : ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    packetBaseWave κ cR cI v (physicalNullTime d t) y =
      ∑ i, (cR i + cI i * Complex.I) *
        Complex.exp (-Complex.I * ((t * ‖packetSpatialFrequency (κ i) (v i)‖ : ℝ) : ℂ)) *
        Complex.exp ((inner ℝ y (packetSpatialFrequency (κ i) (v i)) : ℝ) * Complex.I) := by
  unfold packetBaseWave finiteWave
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [phaseComplex_eq_exp, phaseArgument_physicalNullTime (hκ i), planeWave_packetCycleFrequency]
  congr 2
  congr 1
  push_cast
  ring

theorem contDiff_packetBaseWave_time_space {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 ≤ κ i) :
    ContDiff ℝ ∞ (fun p : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      packetBaseWave κ cR cI v (physicalNullTime d p.1) p.2) := by
  simp_rw [packetBaseWave_eq_halfWave_sum κ cR cI v hκ]
  apply ContDiff.sum
  intro i hi
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      ((p.1 * ‖packetSpatialFrequency (κ i) (v i)‖ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      ((inner ℝ p.2 (packetSpatialFrequency (κ i) (v i)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_const)
  exact (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul h1))).mul
    (Complex.contDiff_exp.comp (h2.mul contDiff_const))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_LocalComparison
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem actual_packet_energy_comparison_local {n m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ} (hu : PacketLocalSmooth (n + 1) a u)
    (huperiod : ∀ (j : Fin (n + 2)) x, u (x + physicalCellPeriod c R j) = u x)
    (huz : ∀ y, spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 →
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)), u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (heq : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y) =
            lam * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
        (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground (n + 1) x) u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by

  obtain ⟨g, hg, hgp, hgu⟩ := exists_packet_local_extension c R ha hu huperiod
    (isCompact_singleton (x := z)) (fun w hw => by
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact ⟨ht, ht'⟩)
  have hraw (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) :
      OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) =
        spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y := by
    simp only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply]
  have hsame (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      g =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)] u :=
    hgu _ (by simp only [OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding, Set.mem_singleton_iff]) (by rwa [hraw])
  have hinside (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) :
      spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 := by
    rw [← hraw]
    apply (physicalLatticeEnergyCell_fiber_defining_neg R a z _).le
    rwa [physicalLatticeEnergyCell_fiber]
  have hH (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w +
          g (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w)) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    have hc : Continuous (fun w => OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) :=
      (OAI.Analysis.PDE.Green.continuous_fiberEmbedding _ _).comp (continuous_const.prodMk continuous_id)
    filter_upwards [(hsame y hy).comp_tendsto hc.continuousAt] with w hw
    exact congrArg (fun t : ℝ => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + t) hw
  have hb := actual_packet_energy_comparison R h a hh ha κ cR cI v lam hlam z ht.le ht'.le
    (hg.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (physicalCellPeriod_to_fiberPeriod c R (cell_period_of_latticePeriodic_full c R hgp) z)
    (fun y hy => (hsame y hy.le).eq_of_nhds.trans (huz y hy))
    (fun y hy => by rw [(hsame y (hinside y hy)).eq_of_nhds]; exact hu0 y hy)
    (fun y hy => by rw [hH y (hinside y hy)]; exact hpos y hy)
    (fun y hy => by rw [hH y (hinside y hy)]; exact heq y hy)
  dsimp only at hb ⊢
  have hF := packetCombinedEnergy_congr_germs R h a ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam z ht.le
    (fun y hy => hsame y (by rwa [← hraw]))
  rw [hF] at hb
  have hX :
      (∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z),
        (-g (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
          (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) =
      (∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z),
        (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
          (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
    apply setIntegral_congr_fun (by
      rw [physicalPacketSplit_latticeCell]
      exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
        (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht.le).measurableSet).preimage
          (physicalPacketSplit (n + 1)).measurable)
    intro y hy
    exact congrArg (fun t : ℝ => -t *
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re)
      (hsame y (hinside y hy)).eq_of_nhds
  rw [hX] at hb
  exact hb

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_LocalCylinder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem packet_energy_nonneg_of_equation_local {n m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hu : PacketLocalSmooth (n + 1) a u)
    (hup : ∀ (j : Fin (n + 2)) x, u (x + physicalCellPeriod c R j) = u x)
    (hu0 : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0)
    (huz : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
      ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 → u x = 0)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    0 ≤ packetEnergy R h a κ cR cI v lam u z := by
  have hd (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a := by
    refine ⟨?_, ?_⟩
    · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
    · apply physicalLatticeEnergyCell_fiber_defining_neg R a z
      rwa [physicalLatticeEnergyCell_fiber]
  apply (actual_packet_energy_comparison_local c R h a hh ha κ cR cI v lam hlam z hz.1 hz.2 hu hup ?_
    (fun y hy => hu0 _ (hd y hy)) ?_ ?_).1
  · intro y hy
    apply huz
    · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
    · simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
        Function.comp_apply] using hy
  · intro y hy
    rw [packetPotential_spatial_hessian_at lam z y
      ((hu.contDiffAt (hd y hy).1 (hd y hy).2.le).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      (physicalNullHeight_ne_zero_on_domain ha (hd y hy))]
    exact (hDpos _ (hd y hy)).posSemidef
  · intro y hy
    rw [packetPotential_spatial_hessian_at lam z y
      ((hu.contDiffAt (hd y hy).1 (hd y hy).2.le).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      (physicalNullHeight_ne_zero_on_domain ha (hd y hy))]
    exact hequation _ (hd y hy)


/-- Actual packet-energy concentration from a locally smooth solution,
with no extension through either annular boundary in the hypotheses. -/
theorem exists_actual_packet_local_energy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (n m k : ℕ) (ι : Type) [Fintype ι]
      (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
      (b : (Fin (n + 2) × Fin 3) ≃ Fin (k + 1))
      (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (h a : ℝ),
    0 < h → 0 < a → 4 * a ≤ 1 →
    ∀ (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ),
    (∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100) →
    ∀ (lam : ℝ), 0 < lam → ∀ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ, PacketLocalSmooth (n + 1) a u →
    (∀ (j : Fin (n + 2)) x, u (x + physicalCellPeriod c R j) = u x) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re) →
    ∀ ε G : ℝ, 0 ≤ ε → 0 ≤ G →
    (∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 →
      u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a) x) ᵥ*
          physicalLatticeCurrent R h a κ cR cI v x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ G) → ∀ θ : ℝ,
    (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      packetEnergy R h a κ cR cI v lam u (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
      C * (1 + |Real.log (2 * a)|) ^ 3 *
        (packetEnergy R h a κ cR cI v lam u (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) +
          4 * packetPropagationError c b R ε G) := by
  obtain ⟨C, hC, hc⟩ := exists_local_energy_cylinder_constant
  refine ⟨C, hC, ?_⟩
  intro n m k ι inst c b R h a hh ha ha4 κ cR cI v hfreq lam hlam u hu hup hu0 hD hPDE
    ε G hε hG hboundary θ
  apply hc a ha ha4 (packetEnergy R h a κ cR cI v lam u)
    (contDiffOn_packetCombinedEnergy_local c R h a hh ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam hu hup)
    (packetPropagationError c b R ε G) (packetPropagationError_nonneg c b R hε hG) ?_ ?_ θ
  · intro η hη hηs hs hp
    have hw := packet_combined_energy_local_weak_bound c b R h a hh ha κ cR cI v hfreq hlam
      hu hup hD hPDE hε hG hboundary (hη.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hηs hp hs
    simpa only [packetEnergy, packetPropagationError, mul_assoc] using hw
  · intro z hz
    exact packet_energy_nonneg_of_equation_local c R h a hh ha κ cR cI v hlam
      hu hup hu0 (fun x ht hr => (hboundary x ht hr).1) hD hPDE z hz


end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_WaveIntegral
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff

theorem norm_packetBaseWave_le {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖packetBaseWave κ cR cI v x y‖ ≤ ∑ i, ‖(⟨cR i, cI i⟩ : ℂ)‖ := by
  have h := norm_finiteWave_le (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) y
  simpa only [packetBaseWave, OAI.Analysis.Calculus.Current.phaseComplex_norm] using h

theorem continuous_packet_power {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 ≤ κ i) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun z : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      ‖packetBaseWave κ cR cI v (physicalNullTime d z.1) z.2‖ ^ p) :=
  (contDiff_packetBaseWave_time_space κ cR cI v hκ).continuous.norm.rpow_const
    (fun _ => Or.inr hp)

theorem packet_power_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (t : ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖‖packetBaseWave κ cR cI v (physicalNullTime d t) y‖ ^ p‖ ≤
      (∑ i, ‖(⟨cR i, cI i⟩ : ℂ)‖) ^ p := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_packetBaseWave_le κ cR cI v _ _) hp

theorem continuous_setIntegral_of_uniform_bound {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    {S : Set E} (hS : μ S ≠ ⊤) {f : ℝ × E → ℝ} (hf : Continuous f)
    (B : ℝ) (hB : ∀ t y, ‖f (t, y)‖ ≤ B) :
    Continuous (fun t => ∫ y in S, f (t, y) ∂μ) := by
  apply continuous_of_dominated (bound := fun _ => B)
  · intro t
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro t
    exact Filter.Eventually.of_forall (hB t)
  · exact integrableOn_const hS
  · exact Filter.Eventually.of_forall (fun y => hf.comp (continuous_id.prodMk continuous_const))

theorem continuous_packet_spatial_integral {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ i, 0 ≤ κ i) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun t => ∫ y in physicalSpatialCell R,
      ‖packetBaseWave κ cR cI v (physicalNullTime d t) y‖ ^ p) := by
  have hc := continuous_setIntegral_of_uniform_bound
    (μ := (volume : Measure (OAI.Analysis.Calculus.Current.SpatialSpace d)))
    (isCompact_closedPhysicalSpatialCell R).measure_lt_top.ne
    (continuous_packet_power κ cR cI v hκ hp)
    ((∑ i, ‖(⟨cR i, cI i⟩ : ℂ)‖) ^ p) (packet_power_bound κ cR cI v hp)
  simpa only [integral_closedPhysicalSpatialCell] using hc

/-- Integrate a pointwise output lower bound along the whole cylindrical
observation surface, retaining its exact angular length. -/
theorem cylinder_integral_lower_of_time_bound {F : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hKU : cylinderShell 1 2 ρ ρ ⊆ U) {W : ℝ → ℝ} (hW : Continuous W) (d : ℝ)
    (hbound : ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ, d * W t ≤ F (cylinderPoint t ρ θ)) :
    (2 * Real.pi) * d * (∫ t in (1 : ℝ)..2, W t) ≤
      ∫ t in (1 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi), F (cylinderPoint t ρ θ) := by
  obtain ⟨G, hG, heG⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell 1 2 ρ ρ).isClosed hU hKU hF
  have he (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) (θ : ℝ) :
      G (cylinderPoint t ρ θ) = F (cylinderPoint t ρ θ) :=
    (heG _ (cylinderPoint_mem_shell ht ⟨le_rfl, le_rfl⟩ hρ)).eq_of_nhds
  have hGc : Continuous (fun t => cylinderAngularAverage G t ρ) :=
    (contDiff_cylinderAngularAverage hG).continuous.comp (continuous_id.prodMk continuous_const)
  have hWc : Continuous (fun t => (2 * Real.pi) * (d * W t)) :=
    continuous_const.mul (continuous_const.mul hW)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
    (hWc.intervalIntegrable 1 2)
    (hGc.intervalIntegrable 1 2) (fun t ht => by
      have hc : Continuous (fun θ => G (cylinderPoint t ρ θ)) :=
        (contDiff_cylinder_time_angle hG ρ).continuous.comp (continuous_const.prodMk continuous_id)
      have hi := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun _ : ℝ => d * W t) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (continuous_const.intervalIntegrable 0 (2 * Real.pi))
        (hc.intervalIntegrable 0 (2 * Real.pi)) (fun θ hθ => by rw [he t ht θ]; exact hbound t ht θ)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, cylinderAngularAverage]
        using hi)
  have heint : (∫ t in (1 : ℝ)..2, cylinderAngularAverage G t ρ) =
      ∫ t in (1 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi), F (cylinderPoint t ρ θ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact he t (by simpa using ht) θ
  rw [heint] at hh
  simpa only [intervalIntegral.integral_const_mul, mul_assoc] using hh

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Restricted
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem cylinderEnergyPoint_time (t r θ : ℝ) :
    cylinderEnergyEquiv (cylinderPoint t r θ) (0, 0) = t := by
  simp [cylinderPoint, cylinderRadial, cylinderAxis, EuclideanSpace.basisFun_apply]

theorem cylinderEnergyPoint_radius (t r θ : ℝ) (hr : 0 ≤ r) :
    ‖OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv (cylinderPoint t r θ))‖ = r := by
  simp only [energyComplexTime_cylinderEnergyEquiv, cylinderComplexEquiv_point,
    Complex.norm_polarCoord_symm, abs_of_nonneg hr]

/-- The complete input/propagation/output concentration argument for a
normalized sector packet, conditional only on a genuine physical Dirichlet
solution and its quantitative boundary bounds. No intermediate energy or
recovery estimate is assumed. -/
theorem packet_restricted_bound_from_solution_oai {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ c C h₀ L₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L → 4 * (h * L) ≤ 1 →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ S : PhysicalPacketSolution R h (h * L) κ cR cI v (largeBackground (n + 1) h),
      ∀ ε G : ℝ, 0 ≤ ε → 0 ≤ G →
      (∀ x, (h * L < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
          ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L) x = 0 →
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L)) x) ᵥ*
          physicalLatticeCurrent R h (h * L) κ cR cI v x‖ ≤ ε) →
      (∀ x, (h * L < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
          ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L) x = 0 →
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots S.u x‖ ≤ G) →
      c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) *
        (∫ t in (1 : ℝ)..2, ∫ y in physicalSpatialCell R,
          ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
            (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      C * (1 + |Real.log (2 * (h * L))|) ^ 3 *
        (h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) +
          packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n) R ε G) := by
  obtain ⟨Ci, hCi, hin⟩ := packet_input_energy_bound hK hpos A hA
  obtain ⟨co, h₀, L₀, hco, hh₀, hh₀1, hL₀, hout⟩ := packet_output_energy_bound hK hpos hcap A hA
  obtain ⟨Cc, hCc, hcyl⟩ := exists_actual_packet_local_energy_cylinder_constant
  refine ⟨(2 * Real.pi) * co, Cc * max Ci 4, h₀, L₀,
    by positivity, mul_pos hCc (lt_of_lt_of_le (by norm_num) (le_max_right Ci 4)),
    hh₀, hh₀1, hL₀, ?_⟩
  intro R hR h L hh hsmall hL ha4 ι inst κ cR cI v m hm hκ hfreq hKmem hsector hnorm hnorm'
    S ε G hε hG hflux hgrad
  have hL1 : 1 ≤ L := by linarith
  have ha : 0 < h * L := mul_pos hh (lt_of_lt_of_le zero_lt_one hL1)
  let F := packetEnergy R h (h * L) κ cR cI v (largeBackground (n + 1) h) S.u
  let W : ℝ → ℝ := fun t => ∫ y in physicalSpatialCell R,
    ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
      (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))
  let δ := packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n) R ε G
  let H := h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
    (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2)
  have hδ : 0 ≤ δ := packetPropagationError_nonneg _ _ R hε hG
  have hH : 0 ≤ H := mul_nonneg (by positivity)
    (integral_nonneg (fun _ => sq_nonneg _))
  have hmem (t r φ : ℝ) (hlo : h * L < r) (hhi : r < 4) :
      cylinderEnergyEquiv (cylinderPoint t r φ) ∈ physicalEnergyAnnulus (h * L) := by
    change h * L < ‖OAI.Analysis.PDE.Green.energyComplexTime _‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime _‖ < 4
    rw [cylinderEnergyPoint_radius t r φ (ha.le.trans hlo.le)]
    exact ⟨hlo, hhi⟩
  have hi := hin R hR h L hh (hsmall.trans hh₀1) hL1 κ cR cI v m hm hκ hfreq hKmem
    hsector hnorm hnorm' (largeBackground (n + 1) h) (largeBackground_pos (n + 1) hh) S
    (cylinderEnergyEquiv (cylinderPoint 0 (4 * (h * L)) 0))
    (hmem _ _ _ (by linarith) (by linarith))
    (cylinderEnergyPoint_time _ _ _) (by rw [cylinderEnergyPoint_radius _ _ _ (by positivity)])
  have hi' : F (cylinderEnergyEquiv (cylinderPoint 0 (4 * (h * L)) 0)) ≤ Ci * H := by
    simpa only [F, H, mul_assoc] using hi
  have hFc : ContDiffOn ℝ ∞ F (physicalEnergyAnnulus (h * L)) :=
    contDiffOn_packetCombinedEnergy_local (packetFullCoordinates n) R h (h * L) hh ha κ cR cI v
      OAI.Analysis.Calculus.Quaternion.threeSlots (largeBackground (n + 1) h) S.smooth S.periodic
  have hKU : cylinderShell 1 2 (2 * (h * L)) (2 * (h * L)) ⊆ cylinderAnnulus (h * L) := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hpoint (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) (φ : ℝ) :
      (co * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ))) * W t ≤
      (F ∘ cylinderEnergyEquiv) (cylinderPoint t (2 * (h * L)) φ) := by
    have hb := hout R hR h L hh hsmall hL κ cR cI v m hm hκ hfreq hKmem hsector hnorm S
      (cylinderEnergyEquiv (cylinderPoint t (2 * (h * L)) φ))
      (hmem _ _ _ (by linarith) (by linarith))
      (by rw [cylinderEnergyPoint_radius _ _ _ (by positivity)]; linarith)
    simpa only [cylinderEnergyPoint_time, F, W, Function.comp_apply] using hb
  have hlo := cylinder_integral_lower_of_time_bound (isOpen_cylinderAnnulus (h * L))
    (contDiffOn_comp_cylinderEnergyEquiv hFc) (by positivity : 0 ≤ 2 * (h * L)) hKU
    (continuous_packet_spatial_integral R κ cR cI v (fun i => (hκ i).le) (by positivity))
    _ hpoint
  have hcy := hcyl n (3 * n + 8) (3 * n + 5) ι (packetFullCoordinates n) (packetSpatialCoordinates n)
    R h (h * L) hh ha ha4 κ cR cI v
    (fun i j => ⟨m i (finSuccEquiv (n + 1) j), hfreq i (finSuccEquiv (n + 1) j)⟩)
    (largeBackground (n + 1) h) (largeBackground_pos (n + 1) hh) S.u S.smooth S.periodic
    S.nonpositive S.admissible S.equation ε G hε hG
    (fun x ht hr => ⟨S.boundary x ht hr, hflux x ht hr, hgrad x ht hr⟩) 0
  have hlog : 0 ≤ Cc * (1 + |Real.log (2 * (h * L))|) ^ 3 := by positivity
  have hupper : (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F (cylinderEnergyEquiv (cylinderPoint t (2 * (h * L)) φ))) ≤
      (Cc * max Ci 4) * (1 + |Real.log (2 * (h * L))|) ^ 3 * (H + δ) := by
    have hinit : F (cylinderEnergyEquiv (cylinderPoint 0 (4 * (h * L)) 0)) + 4 * δ ≤
        Ci * H + 4 * δ := by linarith [hi']
    refine hcy.trans ((mul_le_mul_of_nonneg_left hinit hlog).trans ?_)
    have hb1 := mul_le_mul_of_nonneg_right (le_max_left Ci 4) hH
    have hb2 := mul_le_mul_of_nonneg_right (le_max_right Ci 4) hδ
    calc
      _ ≤ Cc * (1 + |Real.log (2 * (h * L))|) ^ 3 * (max Ci 4 * (H + δ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hlog
      _ = _ := by ring
  have hall := hlo.trans hupper
  simpa only [W, H, δ, Function.comp_apply, mul_assoc] using hall

end OAI.Analysis.PDE.Concentration
end
end

theorem solution : type_of% @OAI.Analysis.PDE.Concentration.packet_restricted_bound_from_solution_oai := @OAI.Analysis.PDE.Concentration.packet_restricted_bound_from_solution_oai
