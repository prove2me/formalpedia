-- Prove2me | solution 1 for OAI.LinearAlgebra.FiniteFourier.fourierComplexity_upper
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:30:43.121624+00:00
-- url     : https://prove2.me/submissions/67296a20-72db-4eb2-a7a4-83a5870e0d1b

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Basic
import Definitions.hex_5e.hex_70.Def_FiniteFourierExponent
import Definitions.hex_71.hex_53.Def_OAIQ556U000
import Theorems.hex_d4.hex_9d.Thm_OAI_LinearAlgebra_FiniteFourier_integralCircuitInputs

section
-- module Solutions.OAIQ556U.FiniteFourier_Circuit
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unrestricted binary linear circuits

Inputs and earlier registers may be reused. Each gate computes one linear combination
of two available scalars. Output wires have free scaling, and zero outputs are free.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Circuit

variable {K I O : Type*} [Semiring K] {s : ℕ}

theorem matrix_apply [DecidableEq I] (p : Circuit K I O s) (o : O) (i : I) :
    p.matrix o i = p.eval (Pi.single i 1) o := by
  simp only [matrix]
  exact congrArg (fun x => p.eval x o) (by ext j; by_cases h : j = i <;> simp [h])

end Circuit

section Existence

variable {K I O : Type*} [Semiring K]

private theorem hasRow_step {r : ℕ} {p : Program K I r} {f : (I → K) → K}
    (hf : HasRow p f) (g : BinaryGate K (I ⊕ Fin r)) : HasRow (p.step g) f := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero => exact ⟨.zero, hz⟩
  | scaled c w =>
    cases w with
    | inl i => exact ⟨.scaled c (.inl i), hz⟩
    | inr j => exact ⟨.scaled c (.inr j.succ), hz⟩

/-- Add one weighted input to an available output in a single gate. -/
private theorem addInput {r : ℕ} {p : Program K I r} {f : (I → K) → K}
    (hf : HasRow p f) (i : I) (a : K) :
    ∃ g : BinaryGate K (I ⊕ Fin r), HasRow (p.step g) (fun x => a * x i + f x) := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero =>
    refine ⟨⟨.inl i, .inl i, a, 0⟩, .scaled 1 (.inr 0), fun x => ?_⟩
    change _ = a * x i + f x
    rw [← hz x]
    simp [Readout.eval, Program.value, BinaryGate.eval]
  | scaled c w =>
    refine ⟨⟨.inl i, w, a, c⟩, .scaled 1 (.inr 0), fun x => ?_⟩
    change _ = a * x i + f x
    rw [← hz x]
    simp [Readout.eval, Program.value, BinaryGate.eval]

private theorem addRow [DecidableEq I] {r : ℕ} (p : Program K I r) (s : Finset I)
    (f : I → K) : ∃ n ≤ r + s.card, ∃ q : Program K I n,
      (∀ u, HasRow p u → HasRow q u) ∧ HasRow q (fun x => ∑ i ∈ s, f i * x i) := by
  induction s using Finset.induction with
  | empty => exact ⟨r, by simp, p, fun _ h => h, .zero, by simp [Readout.eval]⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, q, hpq, hrow⟩ := ih
    obtain ⟨g, hg⟩ := addInput hrow i (f i)
    refine ⟨n + 1, ?_, q.step g, fun u h => hasRow_step (hpq u h) _, ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      omega
    · simpa only [Finset.sum_insert hi] using hg

private theorem addRows [Fintype I] (t : Finset O) (M : Matrix O I K) :
    ∃ n ≤ t.card * Fintype.card I, ∃ q : Program K I n,
      ∀ o ∈ t, HasRow q (fun x => ∑ i, M o i * x i) := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨0, by simp, .nil, by simp⟩
  | @insert o t ho ih =>
    obtain ⟨r, hr, p, hrows⟩ := ih
    obtain ⟨n, hn, q, hpq, hrow⟩ := addRow p Finset.univ (M o)
    refine ⟨n, ?_, q, fun j hj => ?_⟩
    · rw [Finset.card_insert_of_notMem ho, Nat.succ_mul]
      exact hn.trans (Nat.add_le_add_right hr _)
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hrow
      · exact hpq _ (hrows j hj)

/-- The row-by-row construction realizes every finite matrix, including empty formats. -/
theorem realizableAtMost_card_mul_card [Fintype I] [Fintype O] (M : Matrix O I K) :
    RealizableAtMost M (Fintype.card O * Fintype.card I) := by
  classical
  obtain ⟨n, hn, q, hrows⟩ := addRows Finset.univ M
  choose z hz using fun o => hrows o (Finset.mem_univ o)
  refine ⟨n, hn, ⟨q, z⟩, ?_⟩
  ext o i
  change (z o).eval (Sum.elim _ _) = _
  rw [hz]
  simp [Pi.single_apply, mul_ite]

theorem realizableAtMost_complexity [Fintype I] [Fintype O] (M : Matrix O I K) :
    RealizableAtMost M (complexity M) := by
  classical
  exact Nat.sInf_mem (s := {n | RealizableAtMost M n}) ⟨_, realizableAtMost_card_mul_card M⟩

theorem complexity_le_iff [Fintype I] [Fintype O] (M : Matrix O I K) (s : ℕ) :
    complexity M ≤ s ↔ RealizableAtMost M s := by
  constructor
  · intro h
    obtain ⟨r, hr, p, hp⟩ := realizableAtMost_complexity M
    exact ⟨r, hr.trans h, p, hp⟩
  · intro h
    classical
    exact Nat.sInf_le h

end Existence

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitLinearity
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix action of a binary linear circuit -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I O : Type*} [Semiring K] [Fintype I]

private theorem wire_eq_sum [DecidableEq I] {s : ℕ} (p : Program K I s) (x : I → K) (w : I ⊕ Fin s) :
    Sum.elim x (p.value x) w =
      ∑ i, Sum.elim (Pi.single i 1) (p.value (Pi.single i 1)) w * x i := by
  classical
  induction p with
  | nil =>
    cases w with
    | inl j => simp [Pi.single_apply, ite_mul]
    | inr j => exact j.elim0
  | step p g ih =>
    cases w with
    | inl j => simp [Pi.single_apply, ite_mul]
    | inr j =>
      refine Fin.cases ?_ (fun k => ih (.inr k)) j
      change g.eval _ = ∑ i, g.eval _ * x i
      simp only [BinaryGate.eval, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [← ih g.left, ← ih g.right]

/-- Evaluating a circuit on any input gives the matrix-vector product of its basis
evaluations with that input. -/
theorem Circuit.eval_eq_mulVec {s : ℕ} (p : Circuit K I O s) (x : I → K) :
    p.eval x = p.matrix.mulVec x := by
  classical
  funext o
  change (p.output o).eval _ = ∑ i, (p.output o).eval _ * x i
  cases p.output o with
  | zero => simp [Readout.eval]
  | scaled a w =>
    simp only [Readout.eval, mul_assoc, ← Finset.mul_sum]
    rw [← wire_eq_sum p.program x w]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitComposition
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition and shared inputs for binary linear circuits

Readouts, including zero readouts, can be substituted into later gates.
The old registers remain available throughout the simulation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P : Type*}

section Semiring

variable [Semiring K]

private theorem available_step {r : ℕ} {p : Program K I r} (g : BinaryGate K (I ⊕ Fin r))
    {f : (I → K) → K} (hf : Available p f) : Available (p.step g) f := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero => exact ⟨.zero, hz⟩
  | scaled c w =>
    cases w with
    | inl i => exact ⟨.scaled c (.inl i), hz⟩
    | inr j => exact ⟨.scaled c (.inr j.succ), hz⟩

private theorem available_scale {r : ℕ} {p : Program K I r} {f : (I → K) → K}
    (c : K) (hf : Available p f) : Available p (fun x => c * f x) := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero => exact ⟨.zero, fun x => by simp [← hz x, Readout.eval]⟩
  | scaled d w => exact ⟨.scaled (c * d) w, fun x => by simp [← hz x, Readout.eval, mul_assoc]⟩

theorem available_combine {r : ℕ} (p : Program K I r)
    {f g : (I → K) → K} (a b : K) (hf : Available p f) (hg : Available p g) :
    ∃ n ≤ r + 1, ∃ q : Program K I n, (∀ u, Available p u → Available q u) ∧
      Available q (fun x => a * f x + b * g x) := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨w, hw⟩ := hg
  cases z with
  | zero =>
    refine ⟨r, Nat.le_succ _, p, fun _ h => h, ?_⟩
    simpa only [← hz, Readout.eval, mul_zero, zero_add] using available_scale b ⟨w, hw⟩
  | scaled c i =>
    cases w with
    | zero =>
      refine ⟨r, Nat.le_succ _, p, fun _ h => h, ?_⟩
      simpa only [← hw, Readout.eval, mul_zero, add_zero] using available_scale a ⟨.scaled c i, hz⟩
    | scaled d j =>
      let gate : BinaryGate K (I ⊕ Fin r) := ⟨i, j, a * c, b * d⟩
      exact ⟨r + 1, le_rfl, p.step gate, fun _ h => available_step gate h,
        .scaled 1 (.inr 0), fun x => by simp [← hz x, ← hw x, Readout.eval,
          Program.value, BinaryGate.eval, gate, mul_assoc]⟩

/-- Append the second program, given a free readout for each of its input values. -/
private theorem simulate {s t : ℕ} (p : Program K I s) (q : Program K J t)
    (y : (I → K) → J → K) (hin : ∀ j, Available p (fun x => y x j)) :
    ∃ n ≤ s + t, ∃ r : Program K I n, (∀ u, Available p u → Available r u) ∧
      (∀ w : J ⊕ Fin t, Available r (fun x => Sum.elim (y x) (q.value (y x)) w)) := by
  induction q with
  | nil =>
    refine ⟨s, le_rfl, p, fun _ h => h, ?_⟩
    rintro (j | j)
    · exact hin j
    · exact j.elim0
  | @step t q g ih =>
    obtain ⟨m, hm, r, hkeep, hav⟩ := ih
    obtain ⟨n, hn, r', hkeep', hnew⟩ := available_combine r g.leftCoeff g.rightCoeff
      (hav g.left) (hav g.right)
    refine ⟨n, by omega, r', fun u h => hkeep' u (hkeep u h), ?_⟩
    rintro (j | j)
    · exact hkeep' _ (hkeep _ (hin j))
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact hnew
      · exact hkeep' _ (hav (.inr k))

private theorem available_output {t n : ℕ} {r : Program K I n} {q : Program K J t}
    {y : (I → K) → J → K}
    (h : ∀ w : J ⊕ Fin t, Available r (fun x => Sum.elim (y x) (q.value (y x)) w))
    (z : Readout K (J ⊕ Fin t)) :
    Available r (fun x => z.eval (Sum.elim (y x) (q.value (y x)))) := by
  cases z with
  | zero => exact ⟨.zero, fun _ => rfl⟩
  | scaled c w => exact available_scale c (h w)

/-- Serial execution of two arbitrary circuits costs at most their combined sizes. -/
theorem circuit_comp {s t : ℕ} (p : Circuit K I J s) (q : Circuit K J O t) :
    ∃ n ≤ s + t, ∃ r : Circuit K I O n, ∀ x, r.eval x = q.eval (p.eval x) := by
  obtain ⟨n, hn, r, _, hv⟩ := simulate p.program q.program p.eval
    (fun j => ⟨p.output j, fun _ => rfl⟩)
  choose z hz using fun o => available_output hv (q.output o)
  exact ⟨n, hn, ⟨r, z⟩, fun x => funext fun o => hz o x⟩

/-- Execute two circuits on shared inputs while retaining all outputs. -/
theorem circuit_fanout {s t : ℕ} (p : Circuit K I O s) (q : Circuit K I P t) :
    ∃ n ≤ s + t, ∃ r : Circuit K I (O ⊕ P) n, ∀ x, r.eval x = Sum.elim (p.eval x) (q.eval x) := by
  obtain ⟨n, hn, r, hk, hv⟩ := simulate p.program q.program id
    (fun j => ⟨.scaled 1 (.inl j), fun x => by simp [Readout.eval]⟩)
  choose z₁ hz₁ using fun o => hk (fun x => p.eval x o) ⟨p.output o, fun _ => rfl⟩
  choose z₂ hz₂ using fun o => available_output hv (q.output o)
  refine ⟨n, hn, ⟨r, Sum.elim z₁ z₂⟩, fun x => funext fun o => ?_⟩
  cases o with
  | inl j => exact hz₁ j x
  | inr j => exact hz₂ j x

end Semiring

variable [Semiring K]

/-- Matrix multiplication is realized by serial circuit composition. -/
theorem RealizableAtMost.mul [Fintype J] {M : Matrix O J K} {N : Matrix J I K}
    {s t : ℕ} (hM : RealizableAtMost M s) (hN : RealizableAtMost N t) :
    RealizableAtMost (M * N) (s + t) := by
  classical
  obtain ⟨t', ht, p, rfl⟩ := hN
  obtain ⟨s', hs, q, rfl⟩ := hM
  obtain ⟨n, hn, r, he⟩ := circuit_comp p q
  refine ⟨n, by omega, r, ?_⟩
  ext o i
  change r.eval (Pi.single i 1) o = _
  rw [he, q.eval_eq_mulVec]
  rfl

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitReindex
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Free reindexing and diagonal scalings

A scaled input can be absorbed into the coefficient of each incident wire. A scaled
output uses the circuit's free readout. In particular a change of order on either
index and multiplication of any input or output by a unit preserve complexity.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I I' O O' W W' : Type*}

section Semiring

variable [Semiring K]

theorem BinaryGate.eval_rewire (g : BinaryGate K W) (f : W → K × W') (v : W' → K) :
    (g.rewire f).eval v = g.eval (fun w => (f w).1 * v (f w).2) := by
  simp [rewire, eval, mul_assoc]

theorem Readout.eval_rewire (r : Readout K W) (z : K) (f : W → K × W') (v : W' → K) :
    (r.rewire z f).eval v = z * r.eval (fun w => (f w).1 * v (f w).2) := by
  cases r <;> simp [rewire, eval, mul_assoc]

theorem Program.value_rewire {r : ℕ} (p : Program K I r) (f : I → K × I') (x : I' → K) :
    (p.rewire f).value x = p.value (fun i => (f i).1 * x (f i).2) := by
  induction p with
  | nil => rfl
  | step p g ih =>
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (g.rewire (wireMap f)).eval _ = g.eval _
      rw [BinaryGate.eval_rewire]
      congr 1
      funext w
      cases w <;> simp [wireMap, ih]
    · exact congrFun ih k

theorem Circuit.eval_rewire {s : ℕ} (p : Circuit K I O s) (f : I → K × I') (g : O' → K × O)
    (x : I' → K) (o : O') :
    (p.rewire f g).eval x o = (g o).1 * p.eval (fun i => (f i).1 * x (f i).2) (g o).2 := by
  simp only [eval, rewire, Readout.eval_rewire, Program.value_rewire]
  congr 2
  funext w
  cases w <;> simp [Program.wireMap]

end Semiring

section

variable [CommSemiring K]

private theorem programValue_scale {s : ℕ} (p : Program K I s) (v : I → K) (a : K) :
    p.value (fun j => a * v j) = fun j => a * p.value v j := by
  induction p with
  | nil => funext j; exact j.elim0
  | step p g ih =>
    have hw (w : I ⊕ _) : Sum.elim (fun j => a * v j) (p.value (fun j => a * v j)) w =
        a * Sum.elim v (p.value v) w := by cases w <;> simp [ih]
    funext j
    refine Fin.cases ?_ (fun i => congrFun ih i) j
    change g.eval _ = a * g.eval _
    simp only [BinaryGate.eval, hw]
    ring

private theorem circuitEval_scale {s : ℕ} (p : Circuit K I O s) (v : I → K) (a : K) (o : O) :
    p.eval (fun j => a * v j) o = a * p.eval v o := by
  simp only [Circuit.eval, programValue_scale]
  cases p.output o with
  | zero => simp [Readout.eval]
  | scaled c w => cases w <;> simp [Readout.eval] <;> ring

/-- Matrix entries after independent index bijections and diagonal scalings. -/
theorem Circuit.matrix_rewire_equiv {s : ℕ} (p : Circuit K I O s) (eo : O ≃ O') (ei : I ≃ I')
    (a : I → K) (b : O' → K) (o : O') (i : I') :
    (p.rewire (fun j => (a j, ei j)) (fun k => (b k, eo.symm k))).matrix o i =
      b o * (a (ei.symm i) * p.matrix (eo.symm o) (ei.symm i)) := by
  classical
  unfold Circuit.matrix
  rw [eval_rewire]
  have he : (fun j : I => a j * (Pi.single i (1 : K) : I' → K) (ei j)) =
      fun j => a (ei.symm i) * (Pi.single (ei.symm i) (1 : K) : I → K) j := by
    funext j
    by_cases h : j = ei.symm i
    · simp [h]
    · simp [h, (ei.eq_symm_apply.not).mp h]
  change b o * p.eval (fun j => a j * (Pi.single i (1 : K) : I' → K) (ei j)) (eo.symm o) = _
  rw [he, circuitEval_scale]

/-- Input and output permutations cost no binary gates. -/
theorem RealizableAtMost.reindex {M : Matrix O I K} {s : ℕ} (h : RealizableAtMost M s)
    (eo : O ≃ O') (ei : I ≃ I') : RealizableAtMost (Matrix.reindex eo ei M) s := by
  obtain ⟨r, hr, p, rfl⟩ := h
  refine ⟨r, hr, p.rewire (fun i => (1, ei i)) (fun o => (1, eo.symm o)), ?_⟩
  ext o i
  simpa [Matrix.reindex] using p.matrix_rewire_equiv eo ei (fun _ => 1) (fun _ => 1) o i

/-- Diagonal scaling can be folded into existing gates and readouts. -/
theorem RealizableAtMost.diagonal {M : Matrix O I K} {s : ℕ} (h : RealizableAtMost M s)
    (b : O → K) (a : I → K) :
    RealizableAtMost (Matrix.of fun o i => b o * (a i * M o i)) s := by
  obtain ⟨r, hr, p, rfl⟩ := h
  refine ⟨r, hr, p.rewire (fun i => (a i, i)) (fun o => (b o, o)), ?_⟩
  ext o i
  exact p.matrix_rewire_equiv (Equiv.refl _) (Equiv.refl _) a b o i

theorem RealizableAtMost.smul {M : Matrix O I K} {s : ℕ} (h : RealizableAtMost M s) (z : K) :
    RealizableAtMost (z • M) s := by
  have he : z • M = Matrix.of (fun o i => z * (1 * M o i)) := by
    ext; simp
  rw [he]
  exact h.diagonal _ _

/-- Restrict to an arbitrary selection of output rows and a subset of input columns.
Deleted input coordinates are set to zero in all their incident gates. -/
theorem RealizableAtMost.submatrix {M : Matrix O I K} {s : ℕ} (h : RealizableAtMost M s)
    (fo : O' → O) (fi : I' ↪ I) : RealizableAtMost (M.submatrix fo fi) s := by
  classical
  cases isEmpty_or_nonempty I' with
  | inl he =>
    exact ⟨0, Nat.zero_le _, ⟨.nil, fun _ => .zero⟩, by ext _ i; exact he.false i |>.elim⟩
  | inr hn =>
    let f (j : I) : K × I' :=
      if hj : ∃ i, fi i = j then (1, hj.choose) else (0, hn.some)
    have hf (i : I') (j : I) :
        (f j).1 * (Pi.single i (1 : K) : I' → K) (f j).2 = (Pi.single (fi i) 1 : I → K) j := by
      by_cases hj : ∃ k, fi k = j
      · have hj' := hj.choose_spec
        have hi : hj.choose = i ↔ j = fi i :=
          ⟨fun h => hj'.symm.trans (congrArg fi h), fun h => fi.injective (hj'.trans h)⟩
        simp [f, hj, Pi.single_apply, hi]
      · have hi : j ≠ fi i := fun he => hj ⟨i, he.symm⟩
        simp [f, hj, hi]
    obtain ⟨r, hr, p, rfl⟩ := h
    refine ⟨r, hr, p.rewire f (fun o => (1, fo o)), ?_⟩
    ext o i
    unfold Circuit.matrix
    rw [Circuit.eval_rewire]
    simp [hf, Matrix.submatrix]

theorem complexity_reindex [Fintype I] [Fintype O] [Fintype I'] [Fintype O']
    (M : Matrix O I K) (eo : O ≃ O') (ei : I ≃ I') :
    complexity (Matrix.reindex eo ei M) = complexity M := by
  apply le_antisymm
  · exact (complexity_le_iff ..).2 ((realizableAtMost_complexity M).reindex eo ei)
  · apply (complexity_le_iff ..).2
    simpa using (realizableAtMost_complexity (Matrix.reindex eo ei M)).reindex eo.symm ei.symm

end

variable [Field K]

theorem complexity_smul [Fintype I] [Fintype O] (M : Matrix O I K) {z : K} (hz : z ≠ 0) :
    complexity (z • M) = complexity M := by
  apply le_antisymm
  · exact (complexity_le_iff ..).2 ((realizableAtMost_complexity M).smul z)
  · apply (complexity_le_iff ..).2
    simpa [smul_smul, hz] using (realizableAtMost_complexity (z • M)).smul z⁻¹

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ArithmeticSpecialization
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pinned arithmetic circuits

After specializing at a fixed input, the differential of every scalar gate takes
at most one binary linear gate. All output differentials share the same
straight-line program. The formal polynomials can have integral coefficients
and the evaluation field can have arbitrary characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial OAI.LinearAlgebra.SpectralBooks
open scoped BigOperators

variable {R K I O : Type*} [CommRing R] [Fintype I]

section CommRing

variable [CommRing K]

private theorem differential_mul (φ : R →+* K) (u : I → K) (p q : MvPolynomial I R) (x : I → K) :
    differential φ u (p*q) x = eval₂Hom φ u q * differential φ u p x +
      eval₂Hom φ u p * differential φ u q x := by
  simp only [differential, derivativeRow, pderiv_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem simulateDifferential (φ : R →+* K) (u : I → K) {r : ℕ}
    (P : MatrixMultiplication.Arithmetic.Program R I r) :
    ∃ n ≤ P.cost, ∃ q : Program K I n,
      ∀ j, Available q (differential φ u (registerPolynomial P j)) := by
  classical
  induction P with
  | nil => exact ⟨0, le_rfl, .nil, fun i => i.elim0⟩
  | @step r p g ih =>
    obtain ⟨n, hn, q, hq⟩ := ih
    cases g with
    | constant c =>
      refine ⟨n, hn, q, Fin.cases ?_ hq⟩
      exact ⟨.zero, fun x => by simp [gatePolynomial, differential, derivativeRow, Readout.eval]⟩
    | input i =>
      refine ⟨n, hn, q, Fin.cases ?_ hq⟩
      refine ⟨.scaled 1 (.inl i), fun x => ?_⟩
      simp [gatePolynomial, differential, derivativeRow, Readout.eval, pderiv_X, Pi.single_apply,
        apply_ite, ite_mul]
    | add i j =>
      obtain ⟨m, hm, v, keep, out⟩ := available_combine q 1 1 (hq i) (hq j)
      refine ⟨m, hm.trans (Nat.add_le_add_right hn 1), v, Fin.cases ?_ (fun k => keep _ (hq k))⟩
      convert out using 1
      all_goals try with_reducible_and_instances rfl
      funext x
      simp [gatePolynomial, differential, derivativeRow, add_mul, Finset.sum_add_distrib]
    | sub i j =>
      obtain ⟨m, hm, v, keep, out⟩ := available_combine q 1 (-1) (hq i) (hq j)
      refine ⟨m, hm.trans (Nat.add_le_add_right hn 1), v, Fin.cases ?_ (fun k => keep _ (hq k))⟩
      convert out using 1
      all_goals try with_reducible_and_instances rfl
      funext x
      simp [gatePolynomial, differential, derivativeRow, add_mul, Finset.sum_add_distrib,
        sub_eq_add_neg]
    | mul i j =>
      obtain ⟨m, hm, v, keep, out⟩ := available_combine q
        (eval₂Hom φ u (registerPolynomial p j)) (eval₂Hom φ u (registerPolynomial p i))
        (hq i) (hq j)
      refine ⟨m, hm.trans (Nat.add_le_add_right hn 1), v, Fin.cases ?_ (fun k => keep _ (hq k))⟩
      convert out using 1
      all_goals try with_reducible_and_instances rfl
      funext x
      simp [gatePolynomial, differential_mul]

/-- A forward differential circuit works over any commutative coefficient
ring. Its linear coefficients are evaluated in that ring. -/
theorem exists_circuit_jacobian (φ : R →+* K) (u : I → K) {r : ℕ}
    (P : MatrixMultiplication.Arithmetic.Program R I r) (out : O → Fin r) :
    ∃ n ≤ P.cost, ∃ q : Circuit K I O n, ∀ x o,
      q.eval x o = ∑ i, derivativeRow φ u (registerPolynomial P (out o)) i * x i := by
  classical
  obtain ⟨n, hn, q, hv⟩ := simulateDifferential φ u P
  choose z hz using fun o => hv (out o)
  exact ⟨n, hn, ⟨q, z⟩, fun x o => hz o x⟩

end CommRing

/-- All rows of the formal Jacobian, after coefficient specialization, have a shared
binary linear circuit with at most the original number of arithmetic gates. -/
theorem realizableAtMost_jacobian [Field K] (φ : R →+* K) (u : I → K) {r : ℕ}
    (P : MatrixMultiplication.Arithmetic.Program R I r) (out : O → Fin r) :
    RealizableAtMost (Matrix.of (fun o i => derivativeRow φ u (registerPolynomial P (out o)) i)) P.cost := by
  classical
  obtain ⟨n, hn, q, hq⟩ := exists_circuit_jacobian φ u P out
  refine ⟨n, hn, q, ?_⟩
  ext o i
  simp [Circuit.matrix_apply, hq, Pi.single_apply, mul_ite]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_LayerSynchronization
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Synchronized monomial and shear layers

Each step of a word reserves one monomial slot followed by one shear slot.
The unused slot is the identity. Disjoint parallel calls and tensor products
can therefore share a common depth, independently of the number of calls.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix
open scoped BigOperators Kronecker

theorem gridTensor_one {K ι : Type*} [CommSemiring K] [Fintype ι] {I : ι → Type*}
    [∀ i, DecidableEq (I i)] [DecidableEq (∀ i, I i)] :
    gridTensor (fun i => (1 : Matrix (I i) (I i) K)) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [gridTensor]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      contrapose! h
      exact funext h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem gridTensor_mul {K ι : Type*} [CommSemiring K] [Fintype ι] {I : ι → Type*}
    [∀ i, Fintype (I i)] [DecidableEq ι] (A B : ∀ i, Matrix (I i) (I i) K) :
    gridTensor (fun i => A i * B i) = gridTensor A * gridTensor B := by
  ext x y
  simp only [gridTensor, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

variable {K : Type*} [CommSemiring K] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- A diagonal with unit entries is a monomial layer over a ring. -/
theorem layerMatrix_diagonal_units {d : I → K} (hd : ∀ i, IsUnit (d i)) :
    LayerMatrix .monomial (diagonal d) := by
  have h : diagonal d = (fun i j => if (Equiv.refl I) i = j then ((hd i).unit : K) else 0) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h]
  exact LayerMatrix.monomial (Equiv.refl I) fun i => (hd i).unit

/-- A diagonal with nonzero entries is a monomial layer over a field. -/
theorem layerMatrix_diagonal {F : Type*} [Field F] {d : I → F} (hd : ∀ i, d i ≠ 0) :
    LayerMatrix .monomial (diagonal d) :=
  layerMatrix_diagonal_units fun i => isUnit_iff_ne_zero.mpr (hd i)

theorem layerWord_one (d : ℕ) : LayerWord d (1 : Matrix I I K) := by
  induction d with
  | zero => rfl
  | succ d ih => exact ⟨1, 1, 1, .id _, .id _, ih, by simp⟩

theorem layerWord_of_layer {k : LayerKind} {A : Matrix I I K} (h : LayerMatrix k A) :
    LayerWord 1 A := by
  cases k with
  | monomial => exact ⟨A, 1, 1, h, .id _, rfl, by simp⟩
  | shear => exact ⟨1, A, 1, .id _, h, rfl, by simp⟩

theorem layerWord_mul {d e : ℕ} {A B : Matrix I I K} (hA : LayerWord d A)
    (hB : LayerWord e B) : LayerWord (d + e) (A * B) := by
  induction d generalizing A with
  | zero =>
    obtain rfl : A = 1 := hA
    simpa using hB
  | succ d ih =>
    obtain ⟨M, S, P, hM, hS, hP, rfl⟩ := hA
    rw [Nat.succ_add]
    exact ⟨M, S, P * B, hM, hS, ih hP, Matrix.mul_assoc _ _ _⟩

theorem LayerWord.pad {d e : ℕ} (hde : d ≤ e) {A : Matrix I I K} (hA : LayerWord d A) :
    LayerWord e A := by
  simpa [Nat.add_sub_of_le hde] using layerWord_mul hA (layerWord_one (I := I) (K := K) (e - d))

theorem layerWord_tensor {d : ℕ} {A : Matrix I I K} {B : Matrix J J K}
    (hA : LayerWord d A) (hB : LayerWord d B) : LayerWord d (A ⊗ₖ B) := by
  induction d generalizing A B with
  | zero => exact (congrArg₂ Matrix.kronecker hA hB).trans Matrix.one_kronecker_one
  | succ d ih =>
    obtain ⟨M, S, P, hM, hS, hP, rfl⟩ := hA
    obtain ⟨N, T, Q, hN, hT, hQ, rfl⟩ := hB
    exact ⟨M ⊗ₖ N, S ⊗ₖ T, P ⊗ₖ Q, .tensor hM hN, .tensor hS hT, ih hP hQ, by
      rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]⟩

theorem layerWord_parallel {d : ℕ} {A : Matrix I I K} {B : Matrix J J K}
    (hA : LayerWord d A) (hB : LayerWord d B) : LayerWord d (Matrix.fromBlocks A 0 0 B) := by
  induction d generalizing A B with
  | zero =>
    obtain rfl : A = 1 := hA
    obtain rfl : B = 1 := hB
    exact Matrix.fromBlocks_one
  | succ d ih =>
    obtain ⟨M, S, P, hM, hS, hP, rfl⟩ := hA
    obtain ⟨N, T, Q, hN, hT, hQ, rfl⟩ := hB
    exact ⟨_, _, _, .parallel hM hN, .parallel hS hT, ih hP hQ, by simp [Matrix.fromBlocks_multiply]⟩

theorem LayerWord.relabel {d : ℕ} {A : Matrix I I K} (hA : LayerWord d A) (e : I ≃ J) :
    LayerWord d (A.submatrix e.symm e.symm) := by
  induction d generalizing A with
  | zero =>
    obtain rfl : A = 1 := hA
    exact Matrix.submatrix_one_equiv e.symm
  | succ d ih =>
    obtain ⟨M, S, P, hM, hS, hP, rfl⟩ := hA
    exact ⟨_, _, _, .relabel e hM, .relabel e hS, ih hP, by
      simp only [Matrix.submatrix_mul_equiv]⟩

section Family

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

/-- Tensoring any number of words uses the same number of slot pairs. -/
theorem layerWord_grid {d : ℕ} {A : ∀ i, Matrix (P i) (P i) K} (h : ∀ i, LayerWord d (A i)) :
    LayerWord d (gridTensor A) := by
  induction d generalizing A with
  | zero =>
    exact (congrArg gridTensor (funext fun i => (h i : A i = 1))).trans gridTensor_one
  | succ d ih =>
    choose M S R hM hS hR ha using h
    rw [show A = fun i => S i * M i * R i from funext ha]
    exact ⟨_, _, _, .grid hM, .grid hS, ih hR, by rw [gridTensor_mul, gridTensor_mul]⟩

/-- Disjoint calls on independently sized blocks can run in parallel at the same depth. -/
theorem layerWord_blocks {d : ℕ} {A : ∀ i, Matrix (P i) (P i) K} (h : ∀ i, LayerWord d (A i)) :
    LayerWord d (Matrix.blockDiagonal' A) := by
  induction d generalizing A with
  | zero =>
    exact (congrArg Matrix.blockDiagonal' (funext fun i => (h i : A i = 1))).trans
      Matrix.blockDiagonal'_one
  | succ d ih =>
    choose M S R hM hS hR ha using h
    rw [show A = fun i => S i * M i * R i from funext ha]
    exact ⟨_, _, _, .blocks hM, .blocks hS, ih hR, by
      rw [Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_mul]⟩

end Family

/-- A word using occupied workspace can be run with a larger workspace.
The auxiliary registers retain their arbitrary initial contents. -/
theorem LayerWord.enlargeWorkspace {W V : Type} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] {d : ℕ} {A : Matrix I I K}
    (h : LayerWord d (Matrix.fromBlocks A 0 0 (1 : Matrix W W K)))
    (hle : Fintype.card W ≤ Fintype.card V) :
    LayerWord d (Matrix.fromBlocks A 0 0 (1 : Matrix V V K)) := by
  let R := Fin (Fintype.card V - Fintype.card W)
  let e : W ⊕ R ≃ V := Fintype.equivOfCardEq (by simpa [R] using Nat.add_sub_of_le hle)
  let Q := Matrix.fromBlocks (Matrix.fromBlocks A 0 0 (1 : Matrix W W K)) 0 0 (1 : Matrix R R K)
  have hQ : LayerWord d Q := layerWord_parallel h (layerWord_one _)
  have hS := hQ.relabel (Equiv.sumAssoc I W R)
  have heq : Q.submatrix (Equiv.sumAssoc I W R).symm (Equiv.sumAssoc I W R).symm =
      Matrix.fromBlocks A 0 0 (1 : Matrix (W ⊕ R) (W ⊕ R) K) := by
    ext i j
    rcases i with i | (w | r) <;> rcases j with j | (v | t) <;>
      simp [Q, Matrix.submatrix, Matrix.fromBlocks, Matrix.one_apply]
  rw [heq] at hS
  have hT := hS.relabel ((Equiv.refl I).sumCongr e)
  convert hT using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  rcases i with i | w <;> rcases j with j | v <;>
    simp [Matrix.submatrix, Matrix.fromBlocks, Matrix.one_apply]

/-- Apply an axis matrix to one fiber while borrowing and restoring registers
from the other fibers. No external coordinates are needed. -/
theorem LayerWord.applyOccupiedFiber {W : Type} [Fintype W] [DecidableEq W]
    {d : ℕ} {A : Matrix I I K} (h : LayerWord d (Matrix.fromBlocks A 0 0 (1 : Matrix W W K)))
    (j : J) (hc : Fintype.card W ≤ Fintype.card I * (Fintype.card J - 1)) :
    LayerWord d (Matrix.blockDiagonal (fun k : J => if k = j then A else 1)) := by
  have hcap : Fintype.card W ≤ Fintype.card (I × {k : J // k ≠ j}) := by
    simpa [Fintype.card_subtype_compl] using hc
  have hQ := (h.enlargeWorkspace hcap).relabel (splitFiber I j).symm
  convert hQ using 1
  all_goals try with_reducible_and_instances rfl
  ext ⟨x, k⟩ ⟨y, l⟩
  by_cases hk : k = j <;> by_cases hl : l = j <;> by_cases hkl : k = l <;>
    simp_all [Matrix.blockDiagonal_apply, Matrix.submatrix, splitFiber,
      Matrix.fromBlocks, Matrix.one_apply, Prod.ext_iff]

/-- Process a finite group of fibers in turn, using the same occupied registers
at each call. After all the calls the whole group has the axis matrix on every fiber. -/
theorem LayerWord.traverseOccupiedFibers {W : Type} [Fintype W] [DecidableEq W]
    {d : ℕ} {A : Matrix I I K} (h : LayerWord d (Matrix.fromBlocks A 0 0 (1 : Matrix W W K)))
    (hc : Fintype.card W ≤ Fintype.card I * (Fintype.card J - 1)) :
    LayerWord (Fintype.card J * d) (Matrix.blockDiagonal (fun _ : J => A)) := by
  have hS (s : Finset J) :
      LayerWord (s.card * d) (Matrix.blockDiagonal fun k : J => if k ∈ s then A else 1) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Nat.zero_mul, Finset.notMem_empty, ite_false, if_false]
      exact Matrix.blockDiagonal_one
    | insert j s hj ih =>
      have hprod := layerWord_mul (h.applyOccupiedFiber j hc) ih
      rw [← Matrix.blockDiagonal_mul] at hprod
      rw [Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      convert hprod using 2
      all_goals try with_reducible_and_instances rfl
      funext k
      by_cases hk : k = j
      · subst k
        simp [hj]
      · simp [hk]
  simpa using hS Finset.univ

/-- Partition a finite index set into groups whose sizes lie between `c` and
`2*c-1`. The remainder is added to the first group. -/
theorem exists_fiber_partition (J : Type) [Fintype J] {c : ℕ} (hc : 0 < c)
    (hcJ : c ≤ Fintype.card J) :
    ∃ (b : ℕ) (size : Fin b → ℕ), (∀ j, c ≤ size j ∧ size j < 2 * c) ∧
      Nonempty (J ≃ Σ j, Fin (size j)) := by
  let n := Fintype.card J
  let b := n / c
  have hb : 0 < b := Nat.div_pos hcJ hc
  let first : Fin b := ⟨0, hb⟩
  let size (j : Fin b) := c + if j = first then n % c else 0
  refine ⟨b, size, ?_, ⟨Fintype.equivOfCardEq ?_⟩⟩
  · intro j
    have hrem := Nat.mod_lt n hc
    dsimp [size]
    split <;> omega
  · rw [Fintype.card_sigma]
    simp [size, Finset.sum_add_distrib, b, Nat.mul_comm _ c, Nat.div_add_mod, n]

/-- The axis step in the occupied-fibers lemma. Partition a large family into
groups, borrow from the other fibers of each group, and run the groups in
parallel. The bound depends on the capacity ratio and the input word depth,
independently of the total number of fibers. -/
theorem LayerWord.synchronizeOccupiedFibers {W : Type} [Fintype W] [DecidableEq W]
    {d c : ℕ} {A : Matrix I I K} (h : LayerWord d (Matrix.fromBlocks A 0 0 (1 : Matrix W W K)))
    (hc : 0 < c) (hcJ : c ≤ Fintype.card J)
    (hcW : Fintype.card W ≤ Fintype.card I * (c - 1)) :
    LayerWord ((2 * c - 1) * d) (Matrix.blockDiagonal (fun _ : J => A)) := by
  obtain ⟨b, size, hs, ⟨e⟩⟩ := exists_fiber_partition J hc hcJ
  have hF (j : Fin b) : LayerWord ((2 * c - 1) * d)
      (Matrix.blockDiagonal fun _ : Fin (size j) => A) := by
    apply LayerWord.pad (hA := h.traverseOccupiedFibers (J := Fin (size j)) ?_)
    · simp
      exact Nat.mul_le_mul_right d (by have := hs j; omega)
    · rw [Fintype.card_fin]
      exact hcW.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hs j).1 1))
  have hG := (layerWord_blocks hF).relabel (regroupFibers (fun j => Fin (size j)) I).symm
  have hM : (Matrix.blockDiagonal' (fun j => Matrix.blockDiagonal fun _ : Fin (size j) => A)).submatrix
      (regroupFibers (fun j => Fin (size j)) I) (regroupFibers (fun j => Fin (size j)) I) =
      Matrix.blockDiagonal (fun _ : Σ j, Fin (size j) => A) := by
    ext ⟨x, j, u⟩ ⟨y, k, v⟩
    by_cases h : j = k
    · subst k
      simp [Matrix.submatrix, regroupFibers, Matrix.blockDiagonal_apply]
    · simp [Matrix.submatrix, regroupFibers, Matrix.blockDiagonal'_apply', Matrix.blockDiagonal_apply,
        h, Sigma.ext_iff]
  simp only [Equiv.symm_symm] at hG
  rw [hM] at hG
  have hT := hG.relabel ((Equiv.refl I).prodCongr e.symm)
  convert hT using 1
  all_goals try with_reducible_and_instances rfl
  ext ⟨x, j⟩ ⟨y, k⟩
  simp [Matrix.submatrix, Matrix.blockDiagonal_apply]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BorrowedComposition
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composition of additive operations on borrowed registers

A word adding a matrix may use arbitrary occupied workspace. Four signed updates
through an occupied intermediate array add the product of two matrices and restore
both the intermediate array and the workspace.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [CommRing K]
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]

private theorem addIntermediate {d : ℕ} {A : Matrix Z X K} (h : AdditiveWord W d A) :
    LayerWord d (fromBlocks (1 : Matrix (X ⊕ Y) (X ⊕ Y) K) 0
      (fromBlocks A 0 0 (0 : Matrix W Y K)) 1) := by
  have h' := (LayerWord.enlargeWorkspace h (V := Y ⊕ W) (by simp)).relabel
    (Equiv.sumSumSumComm X Z Y W)
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  rcases i with ((x | y) | (z | w)) <;> rcases j with ((x' | y') | (z' | w')) <;>
    simp [submatrix, fromBlocks, Matrix.one_apply]

private theorem addOutput {d : ℕ} {B : Matrix Y Z K} (h : AdditiveWord W d B) :
    LayerWord d (fromBlocks (1 : Matrix (X ⊕ Y) (X ⊕ Y) K)
      (fromBlocks (0 : Matrix X Z K) 0 B (0 : Matrix Y W K)) 0 1) := by
  let e := (((Equiv.sumComm Z Y).sumCongr (Equiv.refl (X ⊕ W))).trans
      (Equiv.sumSumSumComm Y Z X W)).trans
      ((Equiv.sumComm Y X).sumCongr (Equiv.refl (Z ⊕ W)))
  have h' := (LayerWord.enlargeWorkspace h (V := X ⊕ W) (by simp)).relabel e
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  rcases i with ((x | y) | (z | w)) <;> rcases j with ((x' | y') | (z' | w')) <;>
    simp [e, submatrix, fromBlocks, Matrix.one_apply]

/-- Four signed updates add `B * A` and restore the occupied intermediate array `Z`. -/
theorem AdditiveWord.mul {d e : ℕ} {A : Matrix Z X K} {B : Matrix Y Z K}
    (hA : AdditiveWord W d A) (hnA : AdditiveWord W d (-A))
    (hB : AdditiveWord W e B) (hnB : AdditiveWord W e (-B)) :
    AdditiveWord (Z ⊕ W) (2 * (d + e)) (B * A) := by
  let a := fromBlocks A 0 0 (0 : Matrix W Y K)
  let b := fromBlocks (0 : Matrix X Z K) 0 B (0 : Matrix Y W K)
  have hab : a * b = 0 := by simp [a, b, fromBlocks_multiply]
  have hna : LayerWord d (fromBlocks 1 0 (-a) 1) := by
    simpa only [a, fromBlocks_neg, neg_zero] using addIntermediate (Y := Y) hnA
  have hnb : LayerWord e (fromBlocks 1 (-b) 0 1) := by
    simpa only [b, fromBlocks_neg, neg_zero] using addOutput (X := X) hnB
  have h := layerWord_mul hnb (layerWord_mul hna
    (layerWord_mul (addOutput (X := X) hB) (addIntermediate (Y := Y) hA)))
  change LayerWord (e + (d + (e + d)))
    (fromBlocks 1 (-b) 0 1 * (fromBlocks 1 0 (-a) 1 * (fromBlocks 1 b 0 1 * fromBlocks 1 0 a 1))) at h
  rw [show e + (d + (e + d)) = 2 * (d + e) by omega] at h
  unfold AdditiveWord
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  simp [fromBlocks_multiply, Matrix.mul_add, ← Matrix.mul_assoc, hab, a, b]
  rw [← fromBlocks_one (l := X) (m := Y), fromBlocks_add]
  simp

/-- Applying the four updates twice realizes a three-factor product on arbitrary
occupied intermediate arrays. -/
theorem AdditiveWord.mul_three {V : Type} [Fintype V] [DecidableEq V] {d e f : ℕ}
    {A : Matrix Z X K} {B : Matrix V Z K} {C : Matrix Y V K}
    (hA : AdditiveWord W d A) (hnA : AdditiveWord W d (-A))
    (hB : AdditiveWord W e B) (hnB : AdditiveWord W e (-B))
    (hC : AdditiveWord W f C) (hnC : AdditiveWord W f (-C)) :
    AdditiveWord (V ⊕ (Z ⊕ W)) (2 * (2 * (d + e) + f)) (C * B * A) := by
  have hBA := AdditiveWord.mul hA hnA hB hnB
  have hnBA : AdditiveWord (Z ⊕ W) (2 * (d + e)) (-(B * A)) := by
    rw [← Matrix.neg_mul]
    exact AdditiveWord.mul hA hnA hnB (by simpa using hB)
  rw [Matrix.mul_assoc]
  exact AdditiveWord.mul hBA hnBA
    (LayerWord.enlargeWorkspace hC (by simp)) (LayerWord.enlargeWorkspace hnC (by simp))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Transform
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character transforms over splitting fields

The character table has characters as rows and group elements as columns.
The inverse uses the negative group element and divides by the group order.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

/-- The size of each cyclic factor divides the group exponent. -/
theorem cyclicFactor_dvd_exponent {A ι : Type*} [CommGroup A] {n : ι → ℕ}
    (e : A ≃* ((i : ι) → Multiplicative (ZMod (n i)))) (i : ι) :
    n i ∣ Monoid.exponent A := by
  classical
  have he : n i = orderOf (e.symm (Pi.mulSingle i (.ofAdd 1))) := by
    simpa only [MulEquiv.orderOf_eq, orderOf_piMulSingle, orderOf_ofAdd_eq_addOrderOf]
      using (ZMod.addOrderOf_one (n i)).symm
  exact he ▸ Monoid.order_dvd_exponent _

variable (G K : Type*) [AddCommGroup G] [Field K]

variable [Fintype G]

variable {G K}

theorem character_orthogonality (χ ψ : Character G K) [Decidable (χ = ψ)] :
    ∑ g : G, (χ (Multiplicative.ofAdd g) : K) * (ψ (Multiplicative.ofAdd (-g)) : K) =
      if χ = ψ then (Fintype.card G : K) else 0 := by
  classical
  let f : Multiplicative G →* K := (Units.coeHom K).comp (χ / ψ)
  have hsum := sum_hom_units f
  have heval (g : G) : f (Multiplicative.ofAdd g) =
      (χ (Multiplicative.ofAdd g) : K) * (ψ (Multiplicative.ofAdd (-g)) : K) := by
    change (↑(χ (Multiplicative.ofAdd g) / ψ (Multiplicative.ofAdd g)) : K) =
      _ * ↑(ψ (Multiplicative.ofAdd g)⁻¹)
    simp [div_eq_mul_inv]
  have hequiv : f = 1 ↔ χ = ψ := by
    constructor
    · intro hf
      apply DFunLike.ext
      intro g
      apply Units.ext
      have hval := DFunLike.congr_fun hf g
      change (↑(χ g / ψ g) : K) = 1 at hval
      exact (div_eq_one_iff_eq (Units.ne_zero (ψ g))).mp (by simpa using hval)
    · rintro rfl
      ext g
      simp [f]
  convert hsum using 1
  · rw [← Multiplicative.ofAdd.sum_comp f]
    exact Finset.sum_congr rfl (fun g _ => (heval g).symm)
  · by_cases h : χ = ψ <;> simp [h, hequiv]

variable (G K)

theorem fourier_mul_inverse_of_card_ne_zero [DecidableEq (Character G K)]
    (hN : (Fintype.card G : K) ≠ 0) :
    fourierMatrix G K * inverseFourierMatrix G K = 1 := by
  ext χ ψ
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [fourierMatrix, inverseFourierMatrix, Matrix.of_apply,
    mul_left_comm (↑(χ _) : K), ← Finset.mul_sum, character_orthogonality]
  split <;> simp_all

theorem fourier_mul_inverse [DecidableEq (Character G K)] (h : Admissible G K) :
    fourierMatrix G K * inverseFourierMatrix G K = 1 :=
  fourier_mul_inverse_of_card_ne_zero G K h.1

theorem inverse_mul_fourier [DecidableEq G] (h : Admissible G K) :
    inverseFourierMatrix G K * fourierMatrix G K = 1 := by
  classical
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (card_character G K h))).mp
    (fourier_mul_inverse G K h)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CharacterBasis
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character bases for translations

The positive Fourier transform diagonalizes every additive translation of a finite abelian
group. A symmetric identification of a group with its character group lets the same character
table act with either register as control in the two-phase construction.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable (G K : Type*) [AddCommGroup G] [Field K] [Fintype G]

private theorem cyclic_pairing_symmetric {A B : Type*} [CommGroup A] [IsCyclic A]
    [CommGroup B] (E : A ≃* (A →* B)) (x y : A) : E x y = E y x := by
  obtain ⟨a, h⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨i, rfl⟩ := h x
  obtain ⟨j, rfl⟩ := h y
  simp [← zpow_mul, mul_comm]

/-- On every admissible finite abelian group the character table admits a symmetric
enumeration. On a cyclic factor every isomorphism with its dual gives a symmetric pairing;
taking the product of the factor pairings proves the result for the whole group. -/
theorem exists_symmetric_character_equiv (h : Admissible G K) :
    ∃ e : Multiplicative G ≃* Character G K, ∀ x y : G,
      e (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) =
      e (Multiplicative.ofAdd y) (Multiplicative.ofAdd x) := by
  classical
  let : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
    ⟨h.2, rootsOfUnity.isCyclic _ _⟩
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite (Multiplicative G)
  let A (i : ι) := Multiplicative (ZMod (n i))
  have (i : ι) : NeZero (n i) := NeZero.of_gt (hn i)
  have (i : ι) : HasEnoughRootsOfUnity K (Nat.card (A i)) := by
    have he : n i = orderOf (e.symm (Pi.mulSingle i (.ofAdd 1))) := by
      simpa only [MulEquiv.orderOf_eq, orderOf_piMulSingle, orderOf_ofAdd_eq_addOrderOf]
        using (ZMod.addOrderOf_one (n i)).symm
    apply HasEnoughRootsOfUnity.of_dvd K (n := Monoid.exponent (Multiplicative G))
    change Nat.card (Multiplicative (ZMod (n i))) ∣ _
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, he]
    exact Monoid.order_dvd_exponent (e.symm (Pi.mulSingle i (.ofAdd 1)))
  let E (i : ι) : A i ≃* (A i →* Kˣ) := (IsCyclic.monoidHom_equiv_self (A i) K).some.symm
  let toDual := ((MulEquiv.piCongrRight E).trans (Pi.monoidHomMulEquiv A Kˣ).symm).trans
    e.symm.monoidHomCongrLeft
  refine ⟨e.trans toDual, fun x y => ?_⟩
  change ((∏ i, (E i (e (.ofAdd x) i)).comp (Pi.evalMonoidHom A i)) (e (.ofAdd y))) =
    ((∏ i, (E i (e (.ofAdd y) i)).comp (Pi.evalMonoidHom A i)) (e (.ofAdd x)))
  simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
  exact Finset.prod_congr rfl fun i _ => cyclic_pairing_symmetric (E i) _ _

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitParallel
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parallel copies of binary linear circuits -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P T : Type*}

section Semiring

variable [Semiring K]

private theorem eval_liftInputs {s : ℕ} (p : Circuit K I O s) (f : I → J) (x : J → K) (o : O) :
    (liftInputs p f).eval x o = p.eval (fun i => x (f i)) o := by
  simp [liftInputs, Circuit.eval_rewire]

/-- Each circuit reads and writes only its own fiber in a disjoint union of wires. -/
private theorem circuit_familyOn {I O : T → Type*} {s : T → ℕ}
    (p : ∀ k, Circuit K (I k) (O k) (s k)) (t : Finset T) :
    ∃ n ≤ ∑ k ∈ t, s k, ∃ r : Circuit K (Sigma I) (Sigma O) n,
      ∀ k ∈ t, ∀ (x : Sigma I → K) o, r.eval x ⟨k, o⟩ = (p k).eval (x ∘ Sigma.mk k) o := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨0, by simp, ⟨.nil, fun _ => .zero⟩, by simp⟩
  | @insert k t hk ih =>
    obtain ⟨m, hm, q, hq⟩ := ih
    obtain ⟨n, hn, r, hr⟩ := circuit_fanout (liftInputs (p k) (Sigma.mk k)) q
    let out (ot : Sigma O) : O k ⊕ Sigma O := if h : ot.1 = k then .inl (h ▸ ot.2) else .inr ot
    refine ⟨n, ?_, ⟨r.program, fun ot => r.output (out ot)⟩, fun j hj x o => ?_⟩
    · rw [Finset.sum_insert hk]
      omega
    · change r.eval x (out ⟨j, o⟩) = _
      rw [hr]
      by_cases h : j = k
      · subst j
        simp [out, eval_liftInputs, Function.comp_def]
      · simpa [out, h] using hq j ((Finset.mem_insert.mp hj).resolve_left h) x o

end Semiring

variable [CommSemiring K]

private theorem eval_zero [Fintype I] {s : ℕ} (p : Circuit K I O s) (o : O) :
    p.eval (fun _ => 0) o = 0 := by
  rw [Circuit.eval_eq_mulVec]
  simp [Matrix.mulVec, dotProduct]

/-- Running circuits on disjoint blocks costs at most the sum of their gate counts. -/
theorem RealizableAtMost.blockDiagonal' [Fintype T] [DecidableEq T]
    {I O : T → Type*} [∀ k, Fintype (I k)] {M : ∀ k, Matrix (O k) (I k) K} {s : T → ℕ}
    (h : ∀ k, RealizableAtMost (M k) (s k)) :
    RealizableAtMost (Matrix.blockDiagonal' M) (∑ k, s k) := by
  classical
  choose m hm p hp using h
  obtain ⟨n, hn, r, hr⟩ := circuit_familyOn p Finset.univ
  refine ⟨n, hn.trans (Finset.sum_le_sum (fun k _ => hm k)), r, ?_⟩
  ext ⟨k, o⟩ ⟨j, i⟩
  by_cases hkj : k = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq, ← hp k]
    unfold Circuit.matrix
    rw [hr k (Finset.mem_univ k)]
    congr 1
    ext u
    simp [Pi.single_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hkj]
    unfold Circuit.matrix
    rw [hr k (Finset.mem_univ k), ← eval_zero (p k) o]
    congr 1
    ext u
    simp [hkj]

/-- A block diagonal family of equal-shaped matrices costs at most the sum of the block costs. -/
theorem RealizableAtMost.blockDiagonal_family [Fintype T] [DecidableEq T] [Fintype I]
    {M : T → Matrix O I K} {s : T → ℕ} (h : ∀ k, RealizableAtMost (M k) (s k)) :
    RealizableAtMost (Matrix.blockDiagonal M) (∑ k, s k) := by
  exact (RealizableAtMost.blockDiagonal' h).reindex
    ((Equiv.sigmaEquivProd T O).trans (Equiv.prodComm T O))
    ((Equiv.sigmaEquivProd T I).trans (Equiv.prodComm T I))

/-- Running one copy of a circuit on each block costs at most the number of
blocks times the number of gates in one copy. -/
theorem RealizableAtMost.blockDiagonal (T : Type*) [Fintype T] [DecidableEq T] [Fintype I]
    {M : Matrix O I K} {s : ℕ} (hM : RealizableAtMost M s) :
    RealizableAtMost (Matrix.blockDiagonal (fun _ : T => M)) (Fintype.card T * s) := by
  simpa using RealizableAtMost.blockDiagonal_family (fun _ : T => hM)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Cyclic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The cyclic discrete Fourier transform

A primitive root orders the characters of `ZMod n` by frequencies in `Fin n`.
In that order the character transform and its inverse give the usual DFT matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [Field K] {n : ℕ} [NeZero n] {ζ : K}

private theorem finEquiv_eq_natCast (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact (ZMod.natCast_zmod_val (n := m + 1) i).symm

theorem reindex_fourierMatrix_zmod (hζ : IsPrimitiveRoot ζ n) :
    Matrix.reindex (cyclicCharacterEquiv hζ).symm (ZMod.finEquiv n).toEquiv.symm
      (fourierMatrix (ZMod n) K) = dftMatrix n ζ := by
  ext j a
  change (cyclicCharacter hζ j (Multiplicative.ofAdd (ZMod.finEquiv n a)) : K) = _
  rw [finEquiv_eq_natCast, cyclicCharacter_natCast]
  rfl

theorem reindex_inverseFourierMatrix_zmod (hζ : IsPrimitiveRoot ζ n) :
    Matrix.reindex (ZMod.finEquiv n).toEquiv.symm (cyclicCharacterEquiv hζ).symm
      (inverseFourierMatrix (ZMod n) K) = inverseDftMatrix n ζ := by
  ext a j
  change (Fintype.card (ZMod n) : K)⁻¹ *
    ((cyclicCharacter hζ j) (Multiplicative.ofAdd (ZMod.finEquiv n a))⁻¹ : Kˣ) = _
  rw [ZMod.card, map_inv, Units.val_inv_eq_inv_val, finEquiv_eq_natCast, cyclicCharacter_natCast]
  rfl

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TransvectionLayer
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A transvection on two selected registers

A unit transvection is a single shear layer, with every unused register in an identity
block. Diagonal conjugation gives an arbitrary scalar transvection.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix

variable {K : Type*} {I : Type} [Fintype I] [DecidableEq I]

section Ring

variable [CommRing K]

private theorem shear_eq_transvection :
    unitShear K = transvection (0 : Fin 2) 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (first | (simp [unitShear, transvection, Matrix.one_apply, Matrix.single_apply]; all_goals first | (norm_num [unitShear, transvection, Matrix.one_apply, Matrix.single_apply]; done) | rfl | decide) | (norm_num [unitShear, transvection, Matrix.one_apply, Matrix.single_apply]; done) | norm_num [unitShear, transvection, Matrix.one_apply, Matrix.single_apply])

theorem LayerMatrix.unitTransvection {i j : I} (hij : i ≠ j) :
    LayerMatrix .shear (transvection i j (1 : K)) := by
  classical
  let f : Fin 2 → I := ![i, j]
  have hf : Function.Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [f, hij, hij.symm]
  let R := (Set.range f)ᶜ
  let e : Fin 2 ⊕ (R : Set I) ≃ I :=
    ((Equiv.ofInjective f hf).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  have h₀ : e (.inl 0) = i := rfl
  have h₁ : e (.inl 1) = j := rfl
  have hblock : LayerMatrix .shear
      (transvection (Sum.inl (0 : Fin 2) : Fin 2 ⊕ (R : Set I)) (.inl 1) (1 : K)) := by
    have hb := (LayerMatrix.unitShear (K := K)).parallel
      (LayerMatrix.id .shear (I := (R : Set I)) (K := K))
    rw [shear_eq_transvection] at hb
    convert hb using 2
    all_goals try with_reducible_and_instances rfl
    ext (a | a) (b | b) <;>
      simp [transvection, Matrix.single_apply, Matrix.one_apply, Matrix.fromBlocks]
  have he := hblock.relabel e
  simpa [transvection, Matrix.submatrix_add, Matrix.submatrix_one_equiv, h₀, h₁] using he

/-- Conjugate the unit shear using a unit diagonal on the target register. -/
theorem layerWord_transvection_unit {i j : I} (hij : i ≠ j) (c : Kˣ) :
    LayerWord 3 (transvection i j (c : K)) := by
  let d (a : I) : Kˣ := if a = i then c else 1
  have hd (u : I → Kˣ) : LayerWord 1 (diagonal fun a => (u a : K)) :=
    layerWord_of_layer (LayerMatrix.monomial (Equiv.refl I) u)
  have h := layerWord_mul (layerWord_mul (hd d)
    (layerWord_of_layer (LayerMatrix.unitTransvection (K := K) hij))) (hd fun a => (d a)⁻¹)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, transvection, Matrix.add_apply,
    Matrix.single_apply, Matrix.one_apply]
  by_cases he : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := he
    simp [hij, hij.symm, d]
  · by_cases hab : a = b
    · subst b
      simp [he]
    · simp [he, hab]

end Ring

/-- An arbitrary scalar transvection costs at most three monomial/shear pairs. -/
theorem layerWord_transvection [Field K] {i j : I} (hij : i ≠ j) (c : K) :
    LayerWord 3 (transvection i j c) := by
  by_cases hc : c = 0
  · simpa [hc] using (layerWord_one (K := K) (I := I) 3)
  let d (a : I) := if a = i then c else 1
  have hd (a : I) : d a ≠ 0 := by dsimp [d]; split <;> simp_all
  have hD := layerWord_of_layer (layerMatrix_diagonal hd)
  have hD' := layerWord_of_layer (layerMatrix_diagonal (fun a => inv_ne_zero (hd a)))
  have hu := layerWord_of_layer (LayerMatrix.unitTransvection (K := K) hij)
  convert layerWord_mul (layerWord_mul hD hu) hD' using 1
  all_goals try with_reducible_and_instances rfl
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases he : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := he
    simp [hij, hij.symm, d]
  · by_cases hab : a = b
    · subst b
      simp [he, hd]
    · simp [he, hab]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DiagonalShear
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Disjoint scalar shears on two arrays

Each coordinate pair has its own scalar transvection. The block-diagonal word
performs all pairs simultaneously, including the identity on pairs with zero coefficient.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix

variable {K : Type*} [CommRing K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] in
private theorem pairArrays_transvections (d : I → K) :
    (blockDiagonal' fun i => transvection (0 : Fin 2) 1 (d i)).submatrix
      (pairArrays I).symm (pairArrays I).symm =
    fromBlocks 1 (diagonal d) 0 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;>
    simp [submatrix, pairArrays, blockDiagonal'_apply, h, transvection, Matrix.single_apply,
      Matrix.one_apply, fromBlocks, diagonal]

/-- Applying a scalar shear word to each pair synchronously gives a diagonal addition. -/
theorem layerWord_diagShear_upper_of_pairs {d : ℕ} (c : I → K)
    (h : ∀ i, LayerWord d (transvection (0 : Fin 2) 1 (c i))) :
    LayerWord d (fromBlocks 1 (diagonal c) 0 1) := by
  rw [← pairArrays_transvections]
  exact (layerWord_blocks h).relabel _

/-- All scalar shears execute in three synchronized slot pairs. -/
theorem layerWord_diagShear_upper {K : Type*} [Field K] (d : I → K) :
    LayerWord 3 (fromBlocks 1 (diagonal d) 0 1) := by
  exact layerWord_diagShear_upper_of_pairs d fun i => layerWord_transvection (by decide) (d i)

theorem layerWord_diagShear_lower {K : Type*} [Field K] (d : I → K) :
    LayerWord 3 (fromBlocks 1 0 (diagonal d) 1) := by
  convert (layerWord_diagShear_upper d).relabel (Equiv.sumComm I I) using 1
  all_goals try with_reducible_and_instances rfl
  ext (i | i) (j | j) <;> rfl

/-- The signed interchange sends the two arrays `(x, y)` to `(-y, x)`. -/
theorem layerMatrix_signedSwap :
    LayerMatrix .monomial (fromBlocks 0 (-1 : Matrix I I K) 1 0) := by
  let ε : I ⊕ I → Kˣ := Sum.elim (fun _ => -1) (fun _ => 1)
  have h : fromBlocks 0 (-1 : Matrix I I K) 1 0 =
      (fun i j => if (Equiv.sumComm I I) i = j then (ε i : K) else 0) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [fromBlocks, hij, ε]
  rw [h]
  exact LayerMatrix.monomial (Equiv.sumComm I I) ε

theorem layerWord_signedSwap :
    LayerWord 1 (fromBlocks 0 (-1 : Matrix I I K) 1 0) :=
  layerWord_of_layer layerMatrix_signedSwap

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ToeplitzCirculant
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adding a Toeplitz matrix with occupied temporary registers

Padding and truncation identify a Toeplitz matrix with a corner of a circulant.
The geometric Fourier transform diagonalizes this circulant. The four-update
identity composes additive maps while preserving arbitrary temporary values.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [CommRing K]

omit [CommRing K] in
/-- Embed the signed offsets as distinct residues of a cyclic convolution. -/
theorem rectangularToeplitz_eq_circulant_corner {a e b : ℕ} (hab : a+e ≤ b) (c : ℤ → K) :
    ∃ v : Fin b → K, rectangularToeplitz a e c =
      (circulant v).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega)) := by
  refine ⟨fun k ↦ if k.val < a then c k.val else c ((k.val : ℤ) - b), ?_⟩
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  change c ((i.val : ℤ) - j.val) =
    (if _ < a then c _ else c _)
  by_cases h : j.val ≤ i.val
  · rw [Fin.sub_val_of_le (show Fin.castLE (by omega : e ≤ b) j ≤ Fin.castLE (by omega) i from h)]
    simp only [Fin.val_castLE, ite_eq_left (show i.val - j.val < a by omega)]
    congr 1
    omega
  · rw [Fin.val_sub]
    simp only [Fin.val_castLE, Nat.mod_eq_of_lt (show b - j.val + i.val < b by omega),
      ite_eq_right (show ¬ b - j.val + i.val < a by omega)]
    congr 1
    omega

/-- A Toeplitz matrix factors as truncation times cyclic convolution times zero padding. -/
theorem rectangularToeplitz_eq_compressed_circulant {a e b : ℕ} (hab : a+e ≤ b) (c : ℤ → K) :
    let target := Fin.castLE (by omega : a ≤ b)
    let source := Fin.castLE (by omega : e ≤ b)
    ∃ v : Fin b → K, rectangularToeplitz a e c =
      (1 : Matrix (Fin b) (Fin b) K).submatrix target (Equiv.refl _) * circulant v *
      (1 : Matrix (Fin b) (Fin b) K).submatrix (Equiv.refl _) source := by
  dsimp only
  obtain ⟨v, hv⟩ := rectangularToeplitz_eq_circulant_corner hab c
  refine ⟨v, ?_⟩
  rw [one_submatrix_mul, mul_submatrix_one]
  exact hv

/-- A Toeplitz matrix factors as truncation times cyclic convolution times zero padding. -/
theorem toeplitz_eq_compressed_circulant {a b : ℕ} (hab : 2*a ≤ b) (c : ℤ → K) :
    let e := Fin.castLE (by omega : a ≤ b)
    ∃ v : Fin b → K, toeplitzOfOffsets a c =
      (1 : Matrix (Fin b) (Fin b) K).submatrix e (Equiv.refl _) * circulant v *
      (1 : Matrix (Fin b) (Fin b) K).submatrix (Equiv.refl _) e :=
  rectangularToeplitz_eq_compressed_circulant (by omega : a + a ≤ b) c

/-- A circulant becomes diagonal after changing to Fourier coordinates. -/
theorem fourier_mul_circulant_of_pow_eq_one {b : ℕ} [NeZero b] {u : K} (hu : u ^ b = 1)
    (v : Fin b → K) :
    geometricMatrix b u * circulant v =
      diagonal ((geometricMatrix b u).mulVec v) * geometricMatrix b u := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_apply,
    ← Equiv.sum_comp (Equiv.addRight j) (fun t : Fin b ↦ geometricMatrix b u i t * circulant v t j)]
  simp only [Equiv.coe_addRight, circulant_apply, add_sub_cancel_right, geometricMatrix_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hβ : u ^ ((k.val + j.val) % b) = u ^ (k.val + j.val) := by
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hu
  rw [Fin.val_add, Nat.mul_comm i.val, pow_mul, hβ, pow_add, mul_pow,
    Nat.mul_comm i.val k.val, pow_mul, Nat.mul_comm i.val j.val, pow_mul]
  ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CirculantWord
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circulant additions with occupied workspace

A normalized permutation of the Fourier frequencies implements the inverse
transform. Transforming both the source and target arrays permits an arbitrary
circulant addition using a single diagonal addition in frequency coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [Field K] {b : ℕ} [NeZero b] {u : K}
  {W : Type} [Fintype W] [DecidableEq W] {D : ℕ}

/-- The normalized negative-frequency matrix inverts geometric evaluation. -/
theorem inverseDftMatrix_mul_geometricMatrix (hu : IsPrimitiveRoot u b) :
    inverseDftMatrix b u * geometricMatrix b u = 1 := by
  have hF : geometricMatrix b u = dftMatrix b u := by
    ext i j
    exact geometricMatrix_apply b u i j
  rw [hF, ← reindex_fourierMatrix_zmod hu, ← reindex_inverseFourierMatrix_zmod hu]
  simp only [reindex_apply, Equiv.symm_symm, submatrix_mul_equiv,
    inverse_mul_fourier _ _ (admissible_zmod hu), submatrix_one_equiv]

/-- One monomial layer normalizes and reverses the Fourier frequencies, leaving
the arbitrary contents of the borrowed registers unchanged. -/
theorem layerWord_inverseDftMatrix (hu : IsPrimitiveRoot u b)
    (hF : LayerWord D (fromBlocks (geometricMatrix b u) 0 0 (1 : Matrix W W K))) :
    LayerWord (1+D) (fromBlocks (inverseDftMatrix b u) 0 0 (1 : Matrix W W K)) := by
  let P : Matrix (Fin b) (Fin b) K := fun i j => if -i = j then (b : K)⁻¹ else 0
  have hP : LayerMatrix .monomial P :=
    LayerMatrix.monomial (Equiv.neg _) (fun _ => Units.mk0 _ (inv_ne_zero hu.neZero'.out))
  have hneg (i : Fin b) : u ^ (-i).val = (u ^ i.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← pow_mod_orderOf, ← hu.eq_orderOf, ← Fin.val_add, neg_add_cancel]
    simp
  have hPF : P * geometricMatrix b u = inverseDftMatrix b u := by
    ext i j
    rw [Matrix.mul_apply]
    simp [P, ite_mul, inverseDftMatrix, hu.neZero'.out]
    rw [pow_mul, hneg, inv_pow, ← pow_mul, Nat.mul_comm i.val j.val]
  simpa [fromBlocks_multiply, hPF] using
    layerWord_mul (layerWord_of_layer (hP.parallel (.id .monomial))) hF

private theorem layerWord_duplicate {K : Type*} [CommRing K] {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I K} (hA : LayerWord D (fromBlocks A 0 0 (1 : Matrix W W K))) :
    LayerWord D (fromBlocks (fromBlocks A 0 0 A) 0 0 (1 : Matrix (W ⊕ W) (W ⊕ W) K)) := by
  have h := (layerWord_parallel hA hA).relabel (Equiv.sumSumSumComm I W I W)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext x y
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [submatrix, Equiv.sumSumSumComm, fromBlocks, one_apply]

/-- Conjugating diagonal additions by an occupied Fourier word adds a circulant
over the same coefficient ring. The inverse word may have a different depth. -/
theorem layerWord_circulantShear_of_inverse {K : Type*} [CommRing K] {u : K}
    {U : Matrix (Fin b) (Fin b) K} {E s : ℕ} (hu : u ^ b = 1)
    (hinv : U * geometricMatrix b u = 1) (v : Fin b → K)
    (hF : LayerWord D (fromBlocks (geometricMatrix b u) 0 0 (1 : Matrix W W K)))
    (hU : LayerWord E (fromBlocks U 0 0 (1 : Matrix W W K)))
    (hdiag : LayerWord s (fromBlocks 1 0 (diagonal ((geometricMatrix b u).mulVec v)) 1)) :
    LayerWord (E+s+D) (fromBlocks (fromBlocks 1 0 (circulant v) 1) 0 0
      (1 : Matrix (W ⊕ W) (W ⊕ W) K)) := by
  have hcir : U * diagonal ((geometricMatrix b u).mulVec v) * geometricMatrix b u = circulant v := by
    rw [Matrix.mul_assoc, ← fourier_mul_circulant_of_pow_eq_one hu v, ← Matrix.mul_assoc,
      hinv, Matrix.one_mul]
  have h := layerWord_mul
    (layerWord_mul (layerWord_duplicate hU) (layerWord_parallel hdiag (layerWord_one (I := W ⊕ W) s)))
    (layerWord_duplicate hF)
  simpa [fromBlocks_multiply, hinv, hcir] using h

/-- A diagonal addition in Fourier coordinates performs the circulant
addition on two arrays and restores both copies of the Fourier workspace. -/
theorem layerWord_circulantShear (hu : IsPrimitiveRoot u b) (v : Fin b → K)
    (hF : LayerWord D (fromBlocks (geometricMatrix b u) 0 0 (1 : Matrix W W K))) :
    LayerWord (2*D+4) (fromBlocks (fromBlocks 1 0 (circulant v) 1) 0 0
      (1 : Matrix (W ⊕ W) (W ⊕ W) K)) := by
  rw [show 2 * D + 4 = 1 + D + 3 + D by omega]
  exact layerWord_circulantShear_of_inverse hu.pow_eq_one (inverseDftMatrix_mul_geometricMatrix hu) v
    hF (layerWord_inverseDftMatrix hu hF) (layerWord_diagShear_lower _)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_InverseComplexity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Complexity of the inverse character transform

Choose a symmetric identification with the character group. The inverse matrix
is then the forward matrix with permuted indices and a common output scaling,
both free in the binary linear circuit model.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable (G K : Type*) [AddCommGroup G] [Fintype G] [Field K]

/-- Symmetric self-duality reindexes the inverse into a scalar multiple of the forward matrix. -/
theorem exists_reindex_inverseFourierMatrix (h : Admissible G K) :
    ∃ (R : Character G K ≃ G) (E : G ≃ Character G K), inverseFourierMatrix G K =
      (Fintype.card G : K)⁻¹ • Matrix.reindex R E (fourierMatrix G K) := by
  obtain ⟨e, hs⟩ := exists_symmetric_character_equiv G K h
  let E : G ≃ Character G K := Multiplicative.ofAdd.trans e.toEquiv
  let R : Character G K ≃ G := E.symm.trans (Equiv.neg G)
  refine ⟨R, E, ?_⟩
  ext g χ
  change _ * (χ (Multiplicative.ofAdd (-g)) : K) =
      _ * ↑(E (-g) (Multiplicative.ofAdd (E.symm χ)))
  congr 1
  conv_lhs => rw [← E.apply_symm_apply χ]
  exact congrArg Units.val (hs (E.symm χ) (-g))

/-- Equality of the forward and inverse minimum gate counts. -/
theorem complexity_inverseFourierMatrix (h : Admissible G K) :
    complexity (inverseFourierMatrix G K) = complexity (fourierMatrix G K) := by
  obtain ⟨R, E, he⟩ := exists_reindex_inverseFourierMatrix G K h
  rw [he, complexity_smul _ (inv_ne_zero h.1), complexity_reindex]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CyclicBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite cyclic transforms with the constants of the group theorem -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter
open scoped Topology

universe u v

/-- The forward upper estimate gives the inverse estimate with exactly the
same constant over every admissible ground field. -/
theorem UniformFourierUpper.both (h : UniformFourierUpper.{u,v}) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (G : Type u) (K : Type v) [AddCommGroup G] [Fintype G] [Field K],
      Admissible G K → 2 ≤ Fintype.card G →
      let N : ℝ := Fintype.card G
      let U := C * N * (1 + Real.logb 2 N) ^ ((1 : ℝ)/2 + ε)
      (complexity (fourierMatrix G K) : ℝ) ≤ U ∧
        (complexity (inverseFourierMatrix G K) : ℝ) ≤ U := by
  obtain ⟨C, hC, bound⟩ := h ε hε
  refine ⟨C, hC, fun G K _ _ _ had hN => ?_⟩
  have hf := bound G K had hN
  exact ⟨hf, by rwa [complexity_inverseFourierMatrix G K had]⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FourierCircuit_Triangular
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Exact coefficient-basis truncation, as used in the time cascade and feedback
proof on the path to the absent finite-win main theorem. Time comes first. -/

namespace ExactFourier.CoefficientTime
open scoped BigOperators Kronecker

theorem truncMatrix_mul {R : Type*} [Semiring R] (t : ℕ)
    (F G : PowerSeries R) : truncMatrix t (F*G) = truncMatrix t F * truncMatrix t G := by
  classical
  ext a b
  simp only [truncMatrix, Matrix.mul_apply]
  by_cases hab : b.val ≤ a.val
  · rw [ite_eq_left hab, PowerSeries.coeff_mul]
    let S : Finset (Fin t) := Finset.univ.filter (fun k => b.val ≤ k.val ∧ k.val ≤ a.val)
    have hs : (∑ k : Fin t,
        (if k.val ≤ a.val then PowerSeries.coeff (a.val-k.val) F else 0) *
        (if b.val ≤ k.val then PowerSeries.coeff (k.val-b.val) G else 0)) =
        ∑ k ∈ S, PowerSeries.coeff (a.val-k.val) F * PowerSeries.coeff (k.val-b.val) G := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h₁ : k.val ≤ a.val <;> by_cases h₂ : b.val ≤ k.val <;> simp [h₁, h₂]
    rw [hs]
    symm
    apply Finset.sum_bij (fun k _ => (a.val-k.val, k.val-b.val))
    · intro k hk
      have hk' : b.val ≤ k.val ∧ k.val ≤ a.val := (Finset.mem_filter.mp hk).2
      simp only [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · intro k hk l hl hkl
      have hk' := (Finset.mem_filter.mp hk).2
      have hl' := (Finset.mem_filter.mp hl).2
      have he := congrArg Prod.snd hkl
      apply Fin.ext
      dsimp at he
      omega
    · intro p hp
      have hp' : p.1+p.2 = a.val-b.val := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hkt : b.val+p.2 < t := by have := a.isLt; omega
      refine ⟨⟨b.val+p.2, hkt⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> omega
      · apply Prod.ext
        · change a.val - (b.val + p.2) = p.1; omega
        · change b.val + p.2 - b.val = p.2; omega
    · intro k hk
      rfl
  · rw [ite_eq_right hab]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    by_cases h : k.val ≤ a.val
    · have h' : ¬b.val ≤ k.val := by omega
      simp [h, h']
    · simp [h]

theorem coeff_mul_truncated {R : Type*} [Semiring R] {t : ℕ}
    (F G : PowerSeries R) (a : Fin t) :
    PowerSeries.coeff a.val (F*G) = ∑ k : Fin t,
      (if k.val ≤ a.val then PowerSeries.coeff (a.val-k.val) F else 0) *
        PowerSeries.coeff k.val G := by
  have ht : 0<t := Nat.zero_lt_of_lt a.isLt
  have h := congrFun (congrFun (truncMatrix_mul t F G) a) (⟨0, ht⟩ : Fin t)
  simpa only [truncMatrix, Nat.zero_le, ite_true, if_true, Nat.sub_zero, Matrix.mul_apply] using h

end ExactFourier.CoefficientTime

end

end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionBound
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed-convolution circuit estimate used for grid factors -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open ExactFourier.CoefficientTime

theorem convolutionBudget_le {β C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 0 < n) :
    (convolutionBudget β C n : ℝ) ≤ C * n * (1 + Real.logb 2 n) ^ β := by
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hone
  exact Nat.floor_le (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg n))
    (Real.rpow_nonneg (by linarith) _))

theorem FixedConvolutionBound.realizable {K : Type*} [Field K] {β C : ℝ}
    (h : FixedConvolutionBound K β C) (n : ℕ) (f : PowerSeries K) :
    RealizableAtMost (truncMatrix n f) (convolutionBudget β C n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Nat.zero_le _, ⟨.nil, fun _ ↦ .zero⟩, ?_⟩
    ext i
    exact i.elim0
  · exact (complexity_le_iff ..).mp (Nat.le_floor (h n hn f))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ExtensionProduct
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed scalar multiplication in a power basis

For an ordinary product of degree below twice the modulus degree, the reversed
high coefficients give the quotient via a fixed truncated reciprocal.  This
realizes power-basis reduction using fixed polynomial convolutions.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped PowerSeries Classical

noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- The reversed-series computation recovers the Euclidean quotient, for any
monic modulus of positive degree and any dividend of degree below twice that. -/
theorem reciprocalQuotient_eq_divByMonic {e : ℕ} (he : 0 < e) {m : K[X]}
    (hm : m.Monic) (hdeg : m.natDegree = e) (y : K[X]) (hy : y.natDegree < 2 * e) :
    reciprocalQuotient e m y = y /ₘ m := by
  let Q := y /ₘ m
  let R := y %ₘ m
  have hq : Q.natDegree ≤ e - 1 := by
    dsimp [Q]; rw [natDegree_divByMonic y hm, hdeg]; omega
  have hr : R.natDegree < e := by
    have hne : m ≠ 1 := fun h ↦ by simp [h] at hdeg; omega
    exact (natDegree_modByMonic_lt y hm hne).trans_eq hdeg
  let f : K⟦X⟧ := (m.reflect e : K[X])
  have hf : f.constantCoeff ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    change PowerSeries.coeff 0 (m.reflect e : K⟦X⟧) ≠ 0
    rw [Polynomial.coeff_coe, coeff_reflect, revAt_zero, ← hdeg, hm.coeff_natDegree]
    exact one_ne_zero
  have hrem : PowerSeries.trunc e ((R.reflect (e + (e - 1)) : K[X]) : K⟦X⟧) = 0 := by
    ext k
    rw [PowerSeries.coeff_trunc]
    by_cases hk : k < e
    · simp only [hk, ite_true, if_true, Polynomial.coeff_coe, coeff_reflect, coeff_zero]
      rw [revAt_le (by omega)]
      apply coeff_eq_zero_of_natDegree_lt
      omega
    · simp [hk]
  have hhigh : PowerSeries.trunc e ((y.reflect (e + (e - 1)) : K[X]) : K⟦X⟧) =
      PowerSeries.trunc e (f * (Q.reflect (e - 1) : K⟦X⟧)) := by
    conv_lhs => rw [← modByMonic_add_div y m]
    rw [reflect_add, reflect_mul _ _ hdeg.le hq, Polynomial.coe_add, map_add, hrem,
      zero_add, Polynomial.coe_mul]
  have hqr : (Q.reflect (e - 1)).natDegree < e :=
    natDegree_reflect_le.trans_lt (max_lt (by omega) (by omega))
  have hs : PowerSeries.trunc e (f⁻¹ * (y.reflect (e + (e - 1)) : K⟦X⟧)) = Q.reflect (e - 1) := by
    rw [← PowerSeries.trunc_mul_trunc, hhigh, PowerSeries.trunc_mul_trunc,
      ← mul_assoc, PowerSeries.inv_mul_cancel _ hf, one_mul, PowerSeries.trunc_coe_eq_self hqr]
  rw [reciprocalQuotient, hs, reflect_reflect]

theorem fixedProductReduction_eq_modByMonic {e : ℕ} (he : 0 < e) {m s x : K[X]}
    (hm : m.Monic) (hd : m.natDegree = e) (hs : s.natDegree < e) (hx : x.natDegree < e) :
    fixedProductReduction e m s x = (s * x) %ₘ m := by
  have hprod : (s * x).natDegree ≤ s.natDegree + x.natDegree := natDegree_mul_le
  rw [fixedProductReduction, reciprocalQuotient_eq_divByMonic he hm hd _ (by omega),
    modByMonic_eq_sub_mul_div]

/-- For a prescribed scalar in a finite simple extension, choose its polynomial
in the power basis. The three fixed multiplications compute the scalar product
in that same basis for every input polynomial of degree below the dimension. -/
theorem powerBasis_fixedProductReduction (pb : PowerBasis K E) (u : E) :
    ∃ s : K[X], s.natDegree < pb.dim ∧ aeval pb.gen s = u ∧
      ∀ x : K[X], x.natDegree < pb.dim →
        let r := fixedProductReduction pb.dim (minpoly K pb.gen) s x
        r.natDegree < pb.dim ∧ aeval pb.gen r = u * aeval pb.gen x := by
  obtain ⟨s, hs, hsu⟩ := pb.exists_eq_aeval u
  refine ⟨s, hs, hsu.symm, ?_⟩
  intro x hx
  have hm := minpoly.monic pb.isIntegral_gen
  have hd := pb.natDegree_minpoly
  have hm1 : minpoly K pb.gen ≠ 1 := fun h ↦ by simp [h] at hd; exact pb.dim_ne_zero hd.symm
  dsimp only
  rw [fixedProductReduction_eq_modByMonic pb.dim_pos hm hd hs hx]
  refine ⟨(natDegree_modByMonic_lt _ hm hm1).trans_eq hd, ?_⟩
  rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _), map_mul, ← hsu]

open ExactFourier.CoefficientTime

private lemma truncMatrix_coeff_apply (n : ℕ) (f g : K⟦X⟧) (i : Fin n) :
    (truncMatrix n f).mulVec (fun j : Fin n ↦ PowerSeries.coeff j.val g) i =
      PowerSeries.coeff i.val (f * g) :=
  (coeff_mul_truncated f g i).symm

theorem fixedScalarCoordinates_eq (e : ℕ) (m s : K[X]) (x : Fin e → K) (i : Fin e) :
    fixedScalarCoordinates e m s x i =
      (fixedProductReduction e m s (ofFn e x)).coeff i.val := by
  let Xp := ofFn e x
  let Y := s * Xp
  let f : K⟦X⟧ := (m.reflect e : K⟦X⟧)⁻¹
  let G : K⟦X⟧ := (Y.reflect (e + (e - 1)) : K[X])
  let Qrev := PowerSeries.trunc e (f * G)
  let Q := Qrev.reflect (e - 1)
  have hpad (j : Fin (2 * e)) :
      (if h : j.val < e then x ⟨j.val, h⟩ else 0) = PowerSeries.coeff j.val (Xp : K⟦X⟧) := by
    rw [Polynomial.coeff_coe]
    split_ifs with h
    · exact (ofFn_coeff_eq_val_of_lt x h).symm
    · exact (ofFn_coeff_eq_zero_of_ge x (by omega)).symm
  have hy (j : Fin (2 * e)) :
      (truncMatrix (2 * e) (s : K⟦X⟧)).mulVec
        (fun k ↦ if h : k.val < e then x ⟨k, h⟩ else 0) j = Y.coeff j.val := by
    simp_rw [hpad]
    rw [truncMatrix_coeff_apply, ← Polynomial.coe_mul, Polynomial.coeff_coe]
  have hhigh (j : Fin e) : Y.coeff (e + (e - 1) - j.val) = PowerSeries.coeff j.val G := by
    rw [show G = (Y.reflect (e + (e - 1)) : K⟦X⟧) from rfl, Polynomial.coeff_coe,
      coeff_reflect, revAt_le (by have := j.isLt; omega)]
  have hq (j : Fin e) : PowerSeries.coeff j.rev.val (f * G) = PowerSeries.coeff j.val (Q : K⟦X⟧) := by
    rw [Polynomial.coeff_coe, show Q = Qrev.reflect (e - 1) from rfl, coeff_reflect,
      revAt_le (by have := j.isLt; omega)]
    simp [Qrev, PowerSeries.coeff_trunc, Fin.val_rev, show e - (j.val + 1) = e - 1 - j.val by omega, show e - 1 - j.val < e by have := j.isLt; omega]
  unfold fixedScalarCoordinates
  simp_rw [hy, hhigh]
  change Y.coeff i.val - (truncMatrix e (m : K⟦X⟧)).mulVec
      (fun j ↦ (truncMatrix e f).mulVec (fun k : Fin e ↦ PowerSeries.coeff k.val G) j.rev) i = _
  simp_rw [truncMatrix_coeff_apply, hq]
  rw [truncMatrix_coeff_apply, ← Polynomial.coe_mul, Polynomial.coeff_coe]
  exact (coeff_sub Y (m * Q) i.val).symm

private theorem repr_aeval_of_lt (pb : PowerBasis K E) (x : K[X]) (hx : x.natDegree < pb.dim)
    (i : Fin pb.dim) : pb.basis.repr (aeval pb.gen x) i = x.coeff i.val := by
  rw [aeval_eq_sum_range' hx, ← Fin.sum_univ_eq_sum_range]
  simp only [← pb.basis_eq_pow, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  simp

/-- The base-field matrix for multiplication by a prescribed extension scalar
is realized by the three Toeplitz calls in `fixedScalarCoordinates`. -/
theorem powerBasis_scalar_coordinates (pb : PowerBasis K E) (u : E) :
    ∃ s : K[X], s.natDegree < pb.dim ∧ ∀ x : Fin pb.dim → K, ∀ i : Fin pb.dim,
      fixedScalarCoordinates pb.dim (minpoly K pb.gen) s x i =
        pb.basis.repr (u * ∑ j, x j • pb.basis j) i := by
  obtain ⟨s, hs, _, h⟩ := powerBasis_fixedProductReduction pb u
  refine ⟨s, hs, fun x i ↦ ?_⟩
  let Xp := ofFn pb.dim x
  have hx : Xp.natDegree < pb.dim := ofFn_natDegree_lt pb.dim_pos x
  have hx' : aeval pb.gen Xp = ∑ j, x j • pb.basis j := by
    rw [aeval_eq_sum_range' hx, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp [Xp, Algebra.smul_def, pb.basis_eq_pow, ofFn_coeff_eq_val_of_lt x j.isLt]
  obtain ⟨hr, he⟩ := h Xp hx
  rw [fixedScalarCoordinates_eq, ← repr_aeval_of_lt pb _ hr i, he, hx']

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ExtensionCost
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuit cost of multiplication in a power basis

The ordinary product is computed once. Its low part is retained while its
reversed high part feeds the reciprocal-modulus and quotient products.
Subtracting the correction costs one binary gate in each output coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial ExactFourier.CoefficientTime
open scoped PowerSeries

noncomputable section

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private theorem subtraction_circuit {I : Type*} (t : Finset I) :
    ∃ n ≤ t.card, ∃ p : Circuit K (I ⊕ I) I n, ∀ i ∈ t, ∀ x,
      p.eval x i = x (.inl i) - x (.inr i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp, ⟨.nil, fun _ => .zero⟩, by simp⟩
  | @insert j t hj ih =>
    obtain ⟨n, hn, p, hp⟩ := ih
    let gate : BinaryGate K ((I ⊕ I) ⊕ Fin 0) := ⟨.inl (.inl j), .inl (.inr j), 1, -1⟩
    let q : Circuit K (I ⊕ I) Unit 1 := ⟨Program.nil.step gate, fun _ => .scaled 1 (.inr 0)⟩
    obtain ⟨m, hm, r, hr⟩ := circuit_fanout q p
    refine ⟨m, by rw [Finset.card_insert_of_notMem hj]; omega, ⟨r.program, fun i =>
      r.output (if i = j then .inl () else .inr i)⟩, fun i hi x => ?_⟩
    change r.eval x (if i = j then .inl () else .inr i) = _
    rw [hr]
    by_cases h : i = j
    · subst i
      simp [q, gate, Circuit.eval, Readout.eval, Program.value, BinaryGate.eval, sub_eq_add_neg]
    · simpa [h] using hp i ((Finset.mem_insert.mp hi).resolve_left h) x

/-- Realize the three fixed Toeplitz calls in the power-basis reduction, retaining
the ordinary product for its second use. -/
theorem fixedScalarCoordinates_circuit (cost : ℕ → ℕ)
    (hcost : ∀ n (f : K⟦X⟧), RealizableAtMost (truncMatrix n f) (cost n))
    (e : ℕ) (m s : K[X]) :
    ∃ n ≤ cost (2 * e) + 2 * cost e + e, ∃ r : Circuit K (Fin e) (Fin e) n,
      ∀ x, r.eval x = fixedScalarCoordinates e m s x := by
  classical
  obtain ⟨s₁, h₁, p₁, hp₁⟩ := hcost (2 * e) (s : K⟦X⟧)
  obtain ⟨s₂, h₂, p₂, hp₂⟩ := hcost e ((m.reflect e : K⟦X⟧)⁻¹)
  obtain ⟨s₃, h₃, p₃, hp₃⟩ := hcost e (m : K⟦X⟧)
  let pad : Circuit K (Fin e) (Fin (2 * e)) 0 :=
    ⟨.nil, fun j => if h : j.val < e then .scaled 1 (.inl ⟨j.val, h⟩) else .zero⟩
  have hpad (x : Fin e → K) (j : Fin (2 * e)) :
      pad.eval x j = (if h : j.val < e then x ⟨j.val, h⟩ else 0) := by
    by_cases h : j.val < e <;> simp [pad, Circuit.eval, h, Readout.eval]
  obtain ⟨ny, hny, y, hy⟩ := circuit_comp pad p₁
  let high (j : Fin e) : Fin (2 * e) := ⟨e + (e - 1) - j.val, by have := j.isLt; omega⟩
  let low (j : Fin e) : Fin (2 * e) := ⟨j.val, by have := j.isLt; omega⟩
  let p₂' := p₂.rewire (fun j => ((1 : K), high j)) (fun j : Fin e => ((1 : K), j.rev))
  obtain ⟨nc, hnc, corr, hcorr⟩ := circuit_comp p₂' p₃
  let takeLow : Circuit K (Fin (2 * e)) (Fin e) 0 := ⟨.nil, fun i => .scaled 1 (.inl (low i))⟩
  obtain ⟨nr, hnr, both, hboth⟩ := circuit_fanout takeLow corr
  obtain ⟨nu, hnu, entire, hentire⟩ := circuit_comp y both
  obtain ⟨nv, hnv, sub, hsub⟩ := subtraction_circuit (K := K) (Finset.univ : Finset (Fin e))
  obtain ⟨nw, hnw, result, hresult⟩ := circuit_comp entire sub
  refine ⟨nw, by simp at hnv; omega, result, fun x => ?_⟩
  funext i
  rw [hresult, hsub i (Finset.mem_univ i), hentire, hboth]
  simp only [Sum.elim_inl, Sum.elim_inr, hcorr]
  have hlow (z : Fin (2 * e) → K) : takeLow.eval z i = z (low i) := by
    simp [takeLow, Circuit.eval, Readout.eval]
  have hrev (z : Fin (2 * e) → K) (j : Fin e) :
      p₂'.eval z j = (truncMatrix e ((m.reflect e : K⟦X⟧)⁻¹)).mulVec (fun k => z (high k)) j.rev := by
    simp [p₂', Circuit.eval_rewire, p₂.eval_eq_mulVec, hp₂]
  rw [hlow, p₃.eval_eq_mulVec, hp₃]
  simp_rw [show p₂'.eval (y.eval x) = fun j => _ from funext (hrev (y.eval x)), hy,
    p₁.eval_eq_mulVec, hp₁, show pad.eval x = _ from funext (hpad x)]
  rfl

/-- The matrix of multiplication by a fixed extension scalar in a power basis
of dimension `e` costs at most `cost (2e) + 2 cost e + e` binary gates. -/
theorem realizable_powerBasis_scalar (cost : ℕ → ℕ)
    (hcost : ∀ n (f : K⟦X⟧), RealizableAtMost (truncMatrix n f) (cost n))
    (pb : PowerBasis K E) (u : E) :
    RealizableAtMost (fun i j => pb.basis.repr (u * pb.basis j) i)
      (cost (2 * pb.dim) + 2 * cost pb.dim + pb.dim) := by
  classical
  obtain ⟨s, _, hs⟩ := powerBasis_scalar_coordinates pb u
  obtain ⟨n, hn, r, hr⟩ := fixedScalarCoordinates_circuit cost hcost pb.dim (minpoly K pb.gen) s
  refine ⟨n, hn, r, ?_⟩
  ext i j
  unfold Circuit.matrix
  rw [hr, hs]
  simp [Pi.single_apply, ite_smul]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ExtensionCostBound
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform cost bound for power-basis multiplication

The precision-doubling call increases the logarithmic factor by at most
`2 ^ β ≤ 2`. Together with the two original-precision calls and the final
subtractions this gives the constant `6 * C + 1`.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Real bound on the combined gate budgets for the three convolutions and
coordinate subtractions at any positive extension degree. -/
theorem powerBasis_budget_le {β C : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hC : 0 ≤ C)
    {e : ℕ} (he : 0 < e) :
    ((convolutionBudget β C (2 * e) + 2 * convolutionBudget β C e + e : ℕ) : ℝ) ≤
      (6 * C + 1) * e * (1 + Real.logb 2 e) ^ β := by
  have he₁ : (1 : ℝ) ≤ e := by exact_mod_cast he
  have he₀ : 0 < (e : ℝ) := by exact_mod_cast he
  have hlog : 0 ≤ Real.logb 2 e := Real.logb_nonneg (by norm_num) he₁
  have hpow := Real.one_le_rpow (show 1 ≤ 1 + Real.logb 2 e by linarith) hβ
  have htwo : (2 : ℝ) ^ β ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ₁
  have hdr : (1 + Real.logb 2 (2 * (e : ℝ))) ^ β ≤ 2 * (1 + Real.logb 2 e) ^ β := by
    rw [Real.logb_mul (by norm_num) he₀.ne']
    have hbase : Real.logb 2 2 = 1 := by norm_num [Real.logb]
    rw [hbase]
    calc
      _ ≤ (2 * (1 + Real.logb 2 e)) ^ β :=
        Real.rpow_le_rpow (by linarith) (by linarith) hβ
      _ = (2 : ℝ) ^ β * (1 + Real.logb 2 e) ^ β :=
        Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right htwo (by linarith)
  have hsmall := convolutionBudget_le (β := β) hC he
  have hlarge := convolutionBudget_le (β := β) hC (show 0 < 2 * e by omega)
  push_cast at hlarge ⊢
  have hdouble := mul_le_mul_of_nonneg_left hdr (show 0 ≤ C * (2 * (e : ℝ)) by positivity)
  have hadd := mul_le_mul_of_nonneg_left hpow he₀.le
  linarith

/-- Multiplication by a prescribed extension scalar has the uniform real gate
bound for every power basis of dimension `e`. -/
theorem FixedConvolutionBound.powerBasis_scalar {K E : Type*} [Field K] [Field E] [Algebra K E]
    {β C : ℝ} (h : FixedConvolutionBound K β C) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hC : 0 ≤ C)
    (pb : PowerBasis K E) (u : E) :
    (complexity (fun i j => pb.basis.repr (u * pb.basis j) i) : ℝ) ≤
      (6 * C + 1) * pb.dim * (1 + Real.logb 2 pb.dim) ^ β := by
  refine le_trans ?_ (powerBasis_budget_le hβ hβ₁ hC pb.dim_pos)
  exact_mod_cast (complexity_le_iff ..).mpr
    (realizable_powerBasis_scalar _ h.realizable pb u)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GeometricNewton
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Newton factorization of geometric evaluation matrices -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Matrix Polynomial
open scoped Matrix

variable {K : Type*}

section Ring

variable [CommRing K]

lemma geometricNewton_cross (q : K) (i j : ℕ) (hji : j ≤ i) :
    (∏ k ∈ range j, (q ^ i - q ^ k)) * geometricFactorial q (i - j) =
      newtonColumnFactor q j * geometricFactorial q i := by
  induction j with
  | zero => simp [newtonColumnFactor]
  | succ j ih =>
    have hj : j ≤ i := by omega
    have he : i - j = i - (j + 1) + 1 := by omega
    have hH : geometricFactorial q (i - j) =
        geometricFactorial q (i - (j + 1)) * (1 - q ^ (i - j)) := by
      conv_lhs => rw [he]
      unfold geometricFactorial
      rw [prod_range_succ, ← he]
    have hx : q ^ i - q ^ j = -(q ^ j) * (1 - q ^ (i - j)) := by
      conv_lhs => lhs; rw [← Nat.add_sub_of_le hj, pow_add]
      ring
    have hcol : newtonColumnFactor q (j + 1) = newtonColumnFactor q j * -(q ^ j) := by
      simp [newtonColumnFactor, Nat.choose_succ_succ, pow_succ, pow_add]
      ring
    rw [prod_range_succ, hx, hcol]
    calc
      _ = -(q ^ j) * ((∏ k ∈ range j, (q ^ i - q ^ k)) * geometricFactorial q (i - j)) := by
        rw [hH]; ring
      _ = _ := by rw [ih hj]; ring

/-- Newton evaluation is lower triangular. -/
theorem geometricNewtonMatrix_lower (a : ℕ) (q : K) :
    (geometricNewtonMatrix a q).IsLowerTriangular := by
  intro i j hij
  apply prod_eq_zero (mem_range.mpr (show i.val < j.val from hij))
  exact sub_self _

end Ring

section Field

variable [Field K]

theorem geometricFactorial_ne_zero {a : ℕ} {q : K}
    (hd : Function.Injective (fun i : Fin a ↦ q ^ i.val)) {i : ℕ} (hi : i < a) :
    geometricFactorial q i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk hkzero
  have hk' : k + 1 < a := by have := mem_range.mp hk; omega
  have heq : (⟨0, by omega⟩ : Fin a) = ⟨k+1, hk'⟩ := hd (by simpa using sub_eq_zero.mp hkzero)
  have := congrArg Fin.val heq
  simp at this

/-- Lower-triangular entries of the Newton evaluation matrix in closed form. -/
theorem geometricNewtonMatrix_entry {a : ℕ} (q : K)
    (hd : Function.Injective (fun i : Fin a ↦ q ^ i.val)) (i j : Fin a) (hji : j ≤ i) :
    geometricNewtonMatrix a q i j =
      (-1) ^ j.val * q ^ (j.val.choose 2) * geometricFactorial q i.val /
      geometricFactorial q (i.val - j.val) := by
  apply (eq_div_iff (geometricFactorial_ne_zero hd (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt))).mpr
  exact geometricNewton_cross q _ _ hji

private theorem newton_diag_ne_zero {a : ℕ} (q : K)
    (hd : Function.Injective (fun i : Fin a ↦ q ^ i.val)) (i : Fin a) :
    geometricNewtonMatrix a q i i ≠ 0 := by
  change (∏ k ∈ range i.val, (q ^ i.val - q ^ k)) ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk h
  have hk' := mem_range.mp hk
  have heq : i = ⟨k, hk'.trans i.isLt⟩ := hd (sub_eq_zero.mp h)
  have := congrArg Fin.val heq
  exact hk'.ne (show i.val = k from this).symm

end Field

section RingFactorization

variable [CommRing K] [Nontrivial K]

/-- The symmetric geometric Vandermonde factors through its Newton evaluations,
with the diagonal of these evaluations supplying the middle pivot matrix. -/
theorem geometric_newton_factorization_of_unit_pivots {a : ℕ} (q : K)
    (hu : ∀ i, IsUnit (geometricNewtonMatrix a q i i)) :
    let L := geometricNewtonMatrix a q
    geometricMatrix a q = L * (diagonal (fun i ↦ L i i))⁻¹ * Lᵀ := by
  classical
  let L := geometricNewtonMatrix a q
  let V := geometricMatrix a q
  let p := fun (j : Fin a) ↦ geometricNewtonPolynomial q j.val
  let P := Matrix.of (fun (i j : Fin a) ↦ (p j).coeff i.val)
  let D := diagonal (fun i ↦ L i i)
  have hdeg (i : Fin a) : (p i).natDegree = i.val := by
    exact (natDegree_finsetProd_X_sub_C_eq_card (range i.val) (fun k ↦ q ^ k)).trans (card_range _)
  have hmon (i : Fin a) : (p i).Monic := monic_prod_X_sub_C _ _
  have hVP : V * P = L := by
    rw [show V * P = Matrix.of (fun i j ↦ (p j).eval (q ^ i.val)) from
      (eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials _ p (fun i ↦ (hdeg i).le)).symm]
    ext i j
    simp [p, L, geometricNewtonPolynomial, geometricNewtonMatrix, Polynomial.eval_prod]
  have hP : P.IsUpperTriangular :=
    Matrix.matrixOfPolynomials_blockTriangular p (fun i ↦ (hdeg i).le)
  have hL : L.IsLowerTriangular := geometricNewtonMatrix_lower a q
  have hPl : Pᵀ.IsLowerTriangular := hP.transpose
  have hV : Vᵀ = V := by
    ext i j
    simp [V, geometricMatrix, vandermonde_apply, ← pow_mul, Nat.mul_comm]
  have hLt : Lᵀ = Pᵀ * V := by rw [← hVP, transpose_mul, hV]
  have hsym : (Pᵀ * L)ᵀ = Pᵀ * L := by rw [transpose_mul, transpose_transpose, hLt, Matrix.mul_assoc, hVP]
  have hdiag : Pᵀ * L = D := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [(hPl.mul hL) hij]
      simp [D, hij.ne]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [P, D, ← hdeg i, (hmon i).coeff_natDegree]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hk | hk
        · simp [hL (i := k) (j := i) hk]
        · simp [Matrix.transpose_apply, hP (i := k) (j := i) hk]
      · simp
    · rw [← congrFun (congrFun hsym i) j, transpose_apply, (hPl.mul hL) hji]
      simp [D, hji.ne']
  have hdu : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr hu
  have hleft : (D⁻¹ * Lᵀ) * P = 1 := by
    rw [Matrix.mul_assoc, hLt, Matrix.mul_assoc, hVP, hdiag, Matrix.nonsing_inv_mul _ hdu]
  have hright : P * (D⁻¹ * Lᵀ) = 1 := mul_eq_one_comm.mp hleft
  change V = L * D⁻¹ * Lᵀ
  calc
    V = V * (P * (D⁻¹ * Lᵀ)) := by rw [hright, Matrix.mul_one]
    _ = L * D⁻¹ * Lᵀ := by rw [← Matrix.mul_assoc, hVP, Matrix.mul_assoc]

end RingFactorization

section Field

variable [Field K]

/-- Distinct nodes give the unit pivots of the Newton decomposition over a field. -/
theorem geometric_newton_factorization {a : ℕ} (q : K)
    (hd : Function.Injective (fun i : Fin a ↦ q ^ i.val)) :
    let L := geometricNewtonMatrix a q
    geometricMatrix a q = L * (diagonal (fun i ↦ L i i))⁻¹ * Lᵀ :=
  geometric_newton_factorization_of_unit_pivots q fun i ↦ (newton_diag_ne_zero q hd i).isUnit

open ExactFourier.CoefficientTime

/-- Inverting a triangular Toeplitz matrix amounts to taking a reciprocal power series. -/
theorem lowerToeplitz_inv (a : ℕ) (f : PowerSeries K) (hf : f.constantCoeff ≠ 0) :
    (truncMatrix a f)⁻¹ = truncMatrix a f⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← truncMatrix_mul, PowerSeries.mul_inv_cancel _ hf, truncMatrix_one]

/-- Newton evaluation is diagonally equivalent to a lower triangular Toeplitz
matrix with constant coefficient one. -/
theorem geometricNewtonMatrix_toeplitz {a : ℕ} (q : K)
    (hd : Function.Injective (fun i : Fin a ↦ q ^ i.val)) :
    geometricNewtonMatrix a q =
      diagonal (fun i : Fin a ↦ geometricFactorial q i.val) *
      truncMatrix a (PowerSeries.mk (fun k ↦ (geometricFactorial q k)⁻¹)) *
      diagonal (fun i : Fin a ↦ (-1) ^ i.val * q ^ (i.val.choose 2)) := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hji : j.val ≤ i.val
  · rw [geometricNewtonMatrix_entry q hd i j hji]
    simp [truncMatrix, hji, div_eq_mul_inv, mul_comm, mul_assoc]
  · rw [geometricNewtonMatrix_lower a q (i := i) (j := j) (lt_of_not_ge hji)]
    simp [truncMatrix, hji]

theorem IsGridDiagonalOrToeplitz.inv {a : ℕ} {A : Matrix (Fin a) (Fin a) K}
    (h : IsGridDiagonalOrToeplitz A) : IsGridDiagonalOrToeplitz A⁻¹ := by
  cases h with
  | diagonal v hv =>
    rw [Matrix.inv_diagonal]
    have hu : IsUnit v := Pi.isUnit_iff.mpr fun i ↦ (hv i).isUnit
    apply IsGridDiagonalOrToeplitz.diagonal
    intro i
    have hunit := congrFun (Ring.inverse_mul_cancel v hu) i
    exact left_ne_zero_of_mul_eq_one hunit
  | lower f hf =>
    rw [lowerToeplitz_inv _ f hf]
    exact .lower _ (by simpa using hf)
  | upper f hf =>
    rw [← Matrix.transpose_nonsing_inv, lowerToeplitz_inv _ f hf]
    exact .upper _ (by simpa using hf)

/-- Both a geometric evaluation matrix and its inverse are products of at most
seven invertible diagonal and triangular Toeplitz factors over the original field. -/
theorem geometricMatrix_and_inverse_factors {a : ℕ} (q : K) (hq : q ≠ 0)
    (hd : Function.Injective (fun i : Fin a ↦ q ^ i.val))
    (A : Matrix (Fin a) (Fin a) K) (hA : A = geometricMatrix a q ∨ A = (geometricMatrix a q)⁻¹) :
    ∃ factors : List (Matrix (Fin a) (Fin a) K), factors.length ≤ 7 ∧
      (∀ B ∈ factors, IsGridDiagonalOrToeplitz B) ∧ factors.prod = A := by
  let b : Fin a → K := fun i ↦ geometricFactorial q i.val
  let c : Fin a → K := fun i ↦ (-1) ^ i.val * q ^ (i.val.choose 2)
  let f : PowerSeries K := PowerSeries.mk fun k ↦ (geometricFactorial q k)⁻¹
  let d : Fin a → K := fun i ↦ geometricNewtonMatrix a q i i
  let factors := [diagonal b, truncMatrix a f, diagonal c, (diagonal d)⁻¹,
                  diagonal c, (truncMatrix a f)ᵀ, diagonal b]
  have hf : f.constantCoeff ≠ 0 := by simp [f, geometricFactorial, PowerSeries.constantCoeff_mk]
  have hb : IsGridDiagonalOrToeplitz (diagonal b) := .diagonal _ (fun i ↦ geometricFactorial_ne_zero hd i.isLt)
  have hc : IsGridDiagonalOrToeplitz (diagonal c) :=
    .diagonal _ (fun i ↦ mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hq))
  have hD : IsGridDiagonalOrToeplitz (diagonal d) :=
    .diagonal _ (newton_diag_ne_zero q hd)
  have Hall : ∀ B ∈ factors, IsGridDiagonalOrToeplitz B := by
    simp [factors, hb, hc, hD.inv, IsGridDiagonalOrToeplitz.lower f hf,
      IsGridDiagonalOrToeplitz.upper f hf]
  have hprod : factors.prod = geometricMatrix a q := by
    have h := geometric_newton_factorization q hd
    change geometricMatrix a q = geometricNewtonMatrix a q * (diagonal d)⁻¹ *
      (geometricNewtonMatrix a q)ᵀ at h
    have hl : geometricNewtonMatrix a q = diagonal b * truncMatrix a f * diagonal c :=
      geometricNewtonMatrix_toeplitz q hd
    rw [h, hl]
    simp [factors, Matrix.transpose_mul, Matrix.mul_assoc]
  rcases hA with rfl | rfl
  · exact ⟨factors, by simp [factors], Hall, hprod⟩
  · refine ⟨factors.reverse.map Inv.inv, by simp [factors], ?_, ?_⟩
    · intro B hB
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
      exact (Hall C (List.mem_reverse.mp hC)).inv
    · rw [← Matrix.list_prod_inv_reverse, hprod]

end Field

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GeometricCost
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuit cost of a geometric factor from fixed convolution -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open ExactFourier.CoefficientTime Matrix
open scoped Matrix

variable {K : Type*} [Field K]

/-- Turning a lower triangular Toeplitz matrix upside-down gives its transpose. -/
theorem truncMatrix_transpose_reindex {K : Type*} [CommSemiring K] (a : ℕ) (f : PowerSeries K) :
    (truncMatrix a f)ᵀ = Matrix.reindex Fin.revPerm Fin.revPerm (truncMatrix a f) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Fin.revPerm_symm, Fin.revPerm_apply, truncMatrix, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  have hle : a - (j.val + 1) ≤ a - (i.val + 1) ↔ i.val ≤ j.val := by omega
  have hsub : a - (i.val + 1) - (a - (j.val + 1)) = j.val - i.val := by omega
  simp only [hle, hsub]

private theorem realizable_diagonal_free {a : ℕ} (v : Fin a → K) :
    RealizableAtMost (Matrix.diagonal v) 0 := by
  refine ⟨0, le_rfl, ⟨.nil, fun i ↦ .scaled (v i) (.inl i)⟩, ?_⟩
  ext i j
  by_cases hij : i = j <;>
    simp [Circuit.matrix, Circuit.eval, Readout.eval, hij]

/-- A uniform gate bound on triangular truncated convolutions also bounds the
allowed factors including upper triangular matrices. -/
theorem IsGridDiagonalOrToeplitz.realizable {a B : ℕ} {A : Matrix (Fin a) (Fin a) K}
    (h : IsGridDiagonalOrToeplitz A)
    (hconv : ∀ f : PowerSeries K, f.constantCoeff ≠ 0 → RealizableAtMost (truncMatrix a f) B) :
    RealizableAtMost A B := by
  cases h with
  | diagonal v _ =>
    obtain ⟨s, hs, hs'⟩ := realizable_diagonal_free v
    exact ⟨s, hs.trans (Nat.zero_le _), hs'⟩
  | lower f hf => exact hconv f hf
  | upper f hf => rw [truncMatrix_transpose_reindex]; exact (hconv f hf).reindex _ _

/-- Forward and inverse geometric factors have at most a constant multiple
of the triangular Toeplitz circuit cost. -/
theorem geometric_cost_of_convolution {a B : ℕ} (q : K) (hq : q ≠ 0)
    (hd : Function.Injective (fun i : Fin a ↦ q ^ i.val))
    (hconv : ∀ f : PowerSeries K, f.constantCoeff ≠ 0 → RealizableAtMost (truncMatrix a f) B)
    (A : Matrix (Fin a) (Fin a) K) (hA : A = geometricMatrix a q ∨ A = (geometricMatrix a q)⁻¹) :
    complexity A ≤ 7 * B := by
  obtain ⟨l, hl, hf, rfl⟩ := geometricMatrix_and_inverse_factors q hq hd A hA
  refine le_trans ?_ (Nat.mul_le_mul_right B hl)
  apply (complexity_le_iff ..).2
  clear hl hA
  induction l with
  | nil =>
    simpa [Matrix.diagonal_one] using (realizable_diagonal_free (fun _ : Fin a ↦ (1 : K)))
  | cons A l ih =>
    have h₁ := (hf A List.mem_cons_self).realizable hconv
    have h₂ := ih (fun C hC ↦ hf C (List.mem_cons_of_mem _ hC))
    simpa [Nat.succ_mul, Nat.add_comm] using h₁.mul h₂

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridFactor
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The factors of a geometric grid

The geometric-grid theorem allows evaluation at distinct geometric nodes, its inverse,
and either orientation of a triangular Toeplitz matrix with nonzero main diagonal.
These conditions persist when the entries are embedded in a working field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix ExactFourier.CoefficientTime
open scoped Matrix

variable {K E : Type*} [Field K] [Field E] {a : ℕ}

theorem map_geometricMatrix (φ : K →+* E) (q : K) :
    (geometricMatrix a q).map φ = geometricMatrix a (φ q) := by
  ext i j
  simp

theorem map_geometricMatrix_inv (φ : K →+* E) (q : K)
    (hd : Function.Injective (fun i : Fin a ↦ q ^ i.val)) :
    ((geometricMatrix a q)⁻¹).map φ = (geometricMatrix a (φ q))⁻¹ := by
  rw [← map_geometricMatrix φ q]
  refine (Matrix.inv_eq_right_inv ?_).symm
  change φ.mapMatrix (geometricMatrix a q) * φ.mapMatrix (geometricMatrix a q)⁻¹ = 1
  rw [← map_mul, Matrix.mul_nonsing_inv (geometricMatrix a q) (Matrix.det_vandermonde_ne_zero_iff.mpr hd).isUnit,
    map_one]

theorem map_truncMatrix (φ : K →+* E) (f : PowerSeries K) :
    (truncMatrix a f).map φ = truncMatrix a (f.map φ) := by
  ext i j
  simp [truncMatrix, apply_ite φ]

theorem GridFactor.map {A : Matrix (Fin a) (Fin a) K} (hA : GridFactor A) (φ : K →+* E) :
    GridFactor (A.map φ) := by
  have nodes (q : K) (hd : Function.Injective (fun i : Fin a ↦ q ^ i.val)) :
      Function.Injective (fun i : Fin a ↦ (φ q) ^ i.val) := by
    simpa [Function.comp_def] using φ.injective.comp hd
  have coeff (f : PowerSeries K) (hf : f.constantCoeff ≠ 0) :
      (f.map φ).constantCoeff ≠ 0 := by
    simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
      using ((map_ne_zero φ).mpr hf)
  cases hA with
  | geometric q hq hd =>
    rw [map_geometricMatrix]
    exact .geometric _ ((map_ne_zero φ).mpr hq) (nodes q hd)
  | inverseGeometric q hq hd =>
    rw [map_geometricMatrix_inv φ q hd]
    exact .inverseGeometric _ ((map_ne_zero φ).mpr hq) (nodes q hd)
  | lower f hf =>
    rw [map_truncMatrix]
    exact .lower _ (coeff f hf)
  | upper f hf =>
    change GridFactor ((truncMatrix a f).map φ)ᵀ
    rw [map_truncMatrix]
    exact .upper _ (coeff f hf)

/-- The same seven-factor bound covers every allowed axis matrix. -/
theorem GridFactor.factor_list {A : Matrix (Fin a) (Fin a) K} (hA : GridFactor A) :
    ∃ factors : List (Matrix (Fin a) (Fin a) K), factors.length ≤ 7 ∧
      (∀ B ∈ factors, IsGridDiagonalOrToeplitz B) ∧ factors.prod = A := by
  cases hA with
  | geometric q hq hd => exact geometricMatrix_and_inverse_factors q hq hd _ (Or.inl rfl)
  | inverseGeometric q hq hd => exact geometricMatrix_and_inverse_factors q hq hd _ (Or.inr rfl)
  | lower f hf =>
    exact ⟨[truncMatrix a f], by simp, by simpa using IsGridDiagonalOrToeplitz.lower (a := a) f hf, by simp⟩
  | upper f hf =>
    exact ⟨[(truncMatrix a f)ᵀ], by simp, by simpa using IsGridDiagonalOrToeplitz.upper (a := a) f hf, by simp⟩

/-- Embedding all coefficients of the tensor product gives the tensor product
of the embedded factors. -/
theorem map_gridTensor {ι : Type*} [Fintype ι] {I : ι → Type*}
    (φ : K →+* E) (A : ∀ i, Matrix (I i) (I i) K) :
    (gridTensor A).map φ = gridTensor (fun i ↦ (A i).map φ) := by
  ext i j
  simp [gridTensor]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FactorCosts
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform cost of a single geometric-grid axis -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open ExactFourier.CoefficientTime

universe u v

/-- A grid axis costs at most seven fixed convolutions of its side length,
uniformly over the field, the grid ratio and the Toeplitz coefficients. -/
theorem gridFactor_cost_of_convolution {K : Type*} [Field K] {β C : ℝ}
    (hC : 0 ≤ C) (hconv : FixedConvolutionBound K β C) {a : ℕ} (ha : 0 < a)
    {T : Matrix (Fin a) (Fin a) K} (hT : GridFactor T) :
    (complexity T : ℝ) ≤ (7 * C) * a * (1 + Real.logb 2 a) ^ β := by
  let B := convolutionBudget β C a
  have hB (f : PowerSeries K) (_ : f.constantCoeff ≠ 0) : RealizableAtMost (truncMatrix a f) B :=
    hconv.realizable _ _
  have hcost : complexity T ≤ 7 * B := by
    cases hT with
    | geometric q hq hd => exact geometric_cost_of_convolution q hq hd hB _ (Or.inl rfl)
    | inverseGeometric q hq hd => exact geometric_cost_of_convolution q hq hd hB _ (Or.inr rfl)
    | lower f hf =>
      exact ((complexity_le_iff ..).2 (hB f hf)).trans (by omega)
    | upper f hf =>
      exact ((complexity_le_iff ..).2 ((IsGridDiagonalOrToeplitz.upper f hf).realizable hB)).trans
        (by omega)
  have hreal : (complexity T : ℝ) ≤ 7 * B := by exact_mod_cast hcost
  exact hreal.trans <| calc
    7 * (B : ℝ) ≤ 7 * (C * a * (1 + Real.logb 2 a) ^ β) :=
      mul_le_mul_of_nonneg_left (convolutionBudget_le hC ha) (by norm_num)
    _ = _ := by ring

/-- Acting on every complementary fiber multiplies the one-axis circuit cost by
the number of fibers. The resulting estimate uses the total grid volume. -/
theorem axis_fiber_cost_of_convolution {K : Type*} [Field K] {ι : Type} [Fintype ι]
    [DecidableEq ι] {a : ι → ℕ} (A : ∀ j, Matrix (Fin (a j)) (Fin (a j)) K)
    {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) (hconv : FixedConvolutionBound K β C)
    (ha : ∀ j, 0 < a j) (i : ι) (hT : GridFactor (A i)) :
    ((Fintype.card (∀ j : {j // j ≠ i}, Fin (a j.val)) * complexity (A i) : ℕ) : ℝ) ≤
      (7 * C) * ((∏ j, a j : ℕ) : ℝ) * (1 + Real.logb 2 (∏ j, a j : ℕ)) ^ β := by
  classical
  let F := (∀ j : {j // j ≠ i}, Fin (a j.val))
  let N := ∏ j, a j
  let f := Fintype.card F
  have he : a i * f = N := by
    have hh := (Fintype.card_congr (Equiv.piSplitAt i (fun j ↦ Fin (a j)))).symm
    rw [Fintype.card_prod, Fintype.card_fin] at hh
    exact hh.trans (by simp [N, Fintype.card_pi])
  have : Nonempty F := ⟨fun j ↦ ⟨0, ha _⟩⟩
  have hf : 0 < f := Fintype.card_pos
  have hai : a i ≤ N := he ▸ Nat.le_mul_of_pos_right _ hf
  have hone : (1 : ℝ) ≤ a i := by exact_mod_cast ha i
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hone
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < a i by exact_mod_cast ha i) (show (a i : ℝ) ≤ N by exact_mod_cast hai)
  have hh : (1 + Real.logb 2 (a i)) ^ β ≤ (1 + Real.logb 2 N) ^ β :=
    Real.rpow_le_rpow (by linarith) (by linarith) hβ
  have he' : (a i : ℝ) * f = N := by exact_mod_cast he
  rw [Nat.cast_mul]
  calc
    (f : ℝ) * (complexity (A i) : ℝ) ≤ f * ((7 * C) * a i * (1 + Real.logb 2 (a i)) ^ β) :=
      mul_le_mul_of_nonneg_left (gridFactor_cost_of_convolution hC hconv (ha i) hT) (by positivity)
    _ = (7 * C) * ((a i : ℝ) * f) * (1 + Real.logb 2 (a i)) ^ β := by ring
    _ ≤ (7 * C) * (N : ℝ) * (1 + Real.logb 2 N) ^ β := by
      rw [he']
      exact mul_le_mul_of_nonneg_left hh (by positivity)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridPartition
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Partition of the axes of a geometric grid

With `c = 1/24` the two thresholds have integer forms `N ≤ B^24` and
`B^12 ≤ N`. A full group satisfies both. At most one group falls short
of the first threshold.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {ι : Type*}

/-- Greedily add a small axis to the current group and close it as soon as it
reaches `N^(1/24)`. -/
theorem exists_gridPartition (a : ι → ℕ) {N : ℕ} (hN : 1 < N) (xs : List ι) :
    Nonempty (GridPartition a N xs) := by
  induction xs with
  | nil =>
    exact ⟨⟨[], [], [], by simp, by simp, by simp, by simp, by simp, by simpa using hN⟩⟩
  | cons x xs ih =>
    obtain ⟨w⟩ := ih
    by_cases hx : N < a x ^ 24
    · exact ⟨⟨x :: w.large, w.full, w.rest, w.covers.cons x, by
        simpa using And.intro hx w.large_spec, w.small_spec, w.full_lower, w.full_upper, w.rest_lt⟩⟩
    have hperm := (List.perm_middle (a := x) (l₁ := w.large)
      (l₂ := w.rest ++ w.full.flatten)).trans (w.covers.cons x)
    have hsmall (i) (hi : i ∈ x :: w.rest ++ w.full.flatten) : a i ^ 24 ≤ N := by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact le_of_not_gt hx
      · exact w.small_spec i hi
    by_cases hfull : N ≤ axisVolume a (x :: w.rest) ^ 24
    · have hupper : axisVolume a (x :: w.rest) ^ 12 ≤ N := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        rw [← pow_mul, axisVolume_cons, mul_pow]
        simpa only [show 12 * 2 = 24 by decide, pow_two] using
          Nat.mul_le_mul (le_of_not_gt hx) w.rest_lt.le
      refine ⟨⟨w.large, (x :: w.rest) :: w.full, [], ?_, w.large_spec, ?_, ?_, ?_, by simpa using hN⟩⟩
      · simpa using hperm
      · simpa using hsmall
      · simpa using And.intro hfull w.full_lower
      · simpa using And.intro hupper w.full_upper
    · exact ⟨⟨w.large, w.full, x :: w.rest, hperm, w.large_spec, hsmall, w.full_lower,
        w.full_upper, lt_of_not_ge hfull⟩⟩

namespace GridPartition

variable {a : ι → ℕ} {N : ℕ} {xs : List ι} (w : GridPartition a N xs)

/-- The incomplete group's volume also fits the extension-capacity bound. -/
theorem rest_upper : axisVolume a w.rest ^ 12 ≤ N := by
  apply le_trans _ w.rest_lt.le
  rw [show 24 = 12 * 2 by decide, pow_mul]
  exact Nat.le_pow (by decide : 0 < 2)

private theorem pow_length_le_prod {l : List ℕ} (h : ∀ b ∈ l, N ≤ b ^ 24) :
    N ^ l.length ≤ l.prod ^ 24 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.length_cons, List.prod_cons, mul_pow]
    rw [pow_succ' N l.length]
    exact Nat.mul_le_mul (h b (.head _)) (ih (fun x hx ↦ h x (.tail _ hx)))

/-- Counting the full groups and the large axes together gives at most 24.
Adding the (possibly empty) final group gives at most 25 calls. -/
theorem length_le (hN : 1 < N) (hvol : axisVolume a xs = N) :
    w.large.length + w.full.length ≤ 24 := by
  let sizes := w.large.map a ++ w.full.map (axisVolume a)
  have hs (b : ℕ) (hb : b ∈ sizes) : N ≤ b ^ 24 := by
    rcases List.mem_append.mp hb with hl | hf
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      exact (w.large_spec i hi).le
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact w.full_lower g hg
  have hv : sizes.prod * axisVolume a w.rest = N := by
    have hp := (w.covers.map a).prod_eq
    change axisVolume a _ = axisVolume a xs at hp
    rw [hvol, axisVolume_append, axisVolume_append, axisVolume_flatten] at hp
    simpa [sizes, axisVolume, mul_assoc, mul_left_comm, mul_comm] using hp
  have hle : sizes.prod ≤ N := Nat.le_of_dvd (by omega) ⟨_, hv.symm⟩
  have hh := (Nat.pow_le_pow_iff_right hN).mp <|
    (pow_length_le_prod hs).trans (Nat.pow_le_pow_left hle 24)
  simpa [sizes] using hh

end GridPartition

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OccupiedAxes
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Traversing the axes of an occupied group

A single axis acts on each fiber with the other coordinates fixed. Traversing
the axes multiplies those commuting matrices to give their tensor product.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators

variable {K : Type*} [CommSemiring K] {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

omit [∀ i, Fintype (P i)] in
/-- Splitting off an axis displays its action as a block diagonal matrix. -/
theorem axisMatrix_eq_blockDiagonal (A : ∀ i, Matrix (P i) (P i) K) (i : ι) :
    axisMatrix A i =
      (Matrix.blockDiagonal (fun _ : (∀ j : {j // j ≠ i}, P j.val) => A i)).submatrix
        (Equiv.piSplitAt i P) (Equiv.piSplitAt i P) := by
  classical
  ext x y
  rw [Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
  change (∏ j, (if j = i then A j else 1) (x j) (y j)) =
    if (fun j : {j // j ≠ i} => x j.val) = (fun j : {j // j ≠ i} => y j.val)
      then A i (x i) (y i) else 0
  split_ifs with h
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      have hxy : x j = y j := congrFun h ⟨j, hj⟩
      rw [ite_eq_right hj, hxy]
      exact Matrix.one_apply_eq _
    · simp
  · have he : ∃ j : {j // j ≠ i}, x j.val ≠ y j.val := by
      by_contra! he
      exact h (funext he)
    obtain ⟨⟨j, hj⟩, hxy⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hxy])

/-- Composing one step per axis on a common occupied workspace. -/
theorem layerWord_grid_traverse_workspace {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (h : ∀ i, LayerWord d (Matrix.fromBlocks (axisMatrix A i) 0 0 (1 : Matrix V V K))) :
    LayerWord (Fintype.card ι * d) (Matrix.fromBlocks (gridTensor A) 0 0 (1 : Matrix V V K)) := by
  have hs (S : Finset ι) : LayerWord (S.card * d) (Matrix.fromBlocks
      (gridTensor fun i => if i ∈ S then A i else 1) 0 0 (1 : Matrix V V K)) := by
    induction S using Finset.induction_on with
    | empty => simpa [gridTensor_one] using (layerWord_one (I := (∀ i, P i) ⊕ V) (K := K) 0)
    | insert j S hj ih =>
      have hprod := layerWord_mul (h j) ih
      rw [Matrix.fromBlocks_multiply] at hprod
      simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.one_mul] at hprod
      rw [axisMatrix, ← gridTensor_mul] at hprod
      rw [Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      convert hprod using 3
      all_goals try with_reducible_and_instances rfl
      funext i
      by_cases hij : i = j
      · subst i
        simp [hj]
      · simp [hij]
  simpa using hs Finset.univ

/-- Composing the in-place axis calls gives the tensor product on the original registers. -/
theorem layerWord_grid_traverse {d : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (h : ∀ i, LayerWord d (axisMatrix A i)) :
    LayerWord (Fintype.card ι * d) (gridTensor A) := by
  have hs (S : Finset ι) : LayerWord (S.card * d)
      (gridTensor fun i => if i ∈ S then A i else 1) := by
    induction S using Finset.induction_on with
    | empty => simpa [gridTensor_one] using (layerWord_one (I := ∀ i, P i) (K := K) 0)
    | insert j S hj ih =>
      have hprod := layerWord_mul (h j) ih
      rw [axisMatrix, ← gridTensor_mul] at hprod
      rw [Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      convert hprod using 2
      all_goals try with_reducible_and_instances rfl
      funext i
      by_cases hij : i = j
      · subst i
        simp [hj]
      · simp [hij]
  simpa using hs Finset.univ

/-- A group with at least `k` axes has `2^(k-1)` or more fibers along every axis,
so the synchronized occupied-fiber algorithm runs entirely on the group coordinates. -/
theorem layerWord_grid_block {W : ι → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {d c k : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (hc : 0 < c) (hck : c ≤ 2 ^ (k - 1)) (hk : k ≤ Fintype.card ι)
    (hr : Fintype.card ι ≤ 2 * k - 1) (ha : ∀ i, 2 ≤ Fintype.card (P i))
    (hw : ∀ i, Fintype.card (W i) ≤ Fintype.card (P i) * (c - 1))
    (h : ∀ i, LayerWord d (Matrix.fromBlocks (A i) 0 0 (1 : Matrix (W i) (W i) K))) :
    LayerWord ((2 * k - 1) * ((2 * c - 1) * d)) (gridTensor A) := by
  apply LayerWord.pad (Nat.mul_le_mul_right _ hr)
  apply layerWord_grid_traverse
  intro i
  rw [axisMatrix_eq_blockDiagonal]
  apply LayerWord.relabel (e := (Equiv.piSplitAt i P).symm)
  apply (h i).synchronizeOccupiedFibers hc _ (hw i)
  rw [Fintype.card_pi]
  calc
    c ≤ 2 ^ (k - 1) := hck
    _ ≤ 2 ^ (Fintype.card ι - 1) := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hk _)
    _ = ∏ _ : {j // j ≠ i}, 2 := by simp [Fintype.card_subtype_compl]
    _ ≤ ∏ j : {j // j ≠ i}, Fintype.card (P j.val) :=
      Finset.prod_le_prod' (fun j _ => ha j.val)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingCapacity
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common working order and extension capacity

The least common multiple of the outer working lengths and short radix orders
fits within the number of complementary coordinate settings.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Finset

section

variable {ι : Type*}

theorem workingOrder_cast_ne_zero (K : Type*) [Field K]
    {A : Finset ι} {b : ι → ℕ} {D : Finset ℕ} {s : ℕ → ℕ}
    (hb : ∀ i ∈ A, (b i : K) ≠ 0) (hs : ∀ d ∈ D, (s d : K) ≠ 0) :
    (workingOrder A b D s : K) ≠ 0 := by
  have hdiv : workingOrder A b D s ∣ (A.prod b) * D.prod s :=
    (Nat.lcm_dvd_mul _ _).trans (Nat.mul_dvd_mul (A.lcm_dvd_prod b) (D.lcm_dvd_prod s))
  obtain ⟨k, hk⟩ := hdiv
  intro hz
  have hc := congrArg (fun n : ℕ ↦ (n : K)) hk
  simp only [Nat.cast_mul, Nat.cast_prod, hz, zero_mul] at hc
  exact mul_ne_zero (prod_ne_zero_iff.mpr hb) (prod_ne_zero_iff.mpr hs) hc

private theorem axis_prod_le {A : Finset ι} {a b : ι → ℕ}
    (ha : ∀ i ∈ A, 2 ≤ a i) (hb : ∀ i ∈ A, b i < 6 * a i) :
    A.prod b ≤ (A.prod a) ^ 4 := by
  rw [← prod_pow]
  apply prod_le_prod' (fun i hi ↦ ?_)
  have h := ha i hi
  have hc : 8 ≤ (a i) ^ 3 := by
    exact pow_le_pow_left' h 3
  calc
    b i ≤ 6 * a i := (hb i hi).le
    _ ≤ (a i) ^ 3 * a i := Nat.mul_le_mul_right _ (by omega)
    _ = (a i) ^ 4 := (pow_succ _ _).symm

private theorem short_lcm_le {D : Finset ℕ} {s j : ℕ → ℕ} {t ℓ : ℕ} (ht : 0 < t)
    (hℓ : 0 < ℓ) (hj : ∀ d ∈ D, s d = ℓ ^ j d)
    (hs : ∀ d ∈ D, s d < 6 * d) (hd : ∀ d ∈ D, d ≤ 3 * t ^ 2) :
    D.lcm s ≤ 18 * t ^ 2 := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · rw [Finset.lcm_empty]
    exact show 0 < 18 * t ^ 2 by positivity
  obtain ⟨d, hmem, hmax⟩ := D.exists_max_image j hD
  have hx : D.lcm s ∣ s d := by
    apply Finset.lcm_dvd
    intro x h
    rw [hj x h, hj d hmem]
    exact pow_dvd_pow _ (hmax x h)
  have hpos : 0 < s d := by rw [hj d hmem]; positivity
  exact (Nat.le_of_dvd hpos hx).trans <| by linarith [hs d hmem, hd d hmem]

/-- The common order has at most one factor of size `18t²` from the radix
powers. The product of all outer lengths contributes at most `B⁴`. -/
theorem workingOrder_le {A : Finset ι} {a b : ι → ℕ} {D : Finset ℕ} {s j : ℕ → ℕ}
    {t ℓ : ℕ} (ht : 0 < t) (hℓ : 0 < ℓ)
    (ha : ∀ i ∈ A, 2 ≤ a i) (hb : ∀ i ∈ A, b i < 6 * a i)
    (hd : ∀ d ∈ D, d ≤ 3 * t ^ 2) (hj : ∀ d ∈ D, s d = ℓ ^ j d)
    (hs : ∀ d ∈ D, s d < 6 * d) :
    workingOrder A b D s ≤ 18 * t ^ 2 * (A.prod a) ^ 4 := by
  by_cases hzero : ∃ i ∈ A, b i = 0
  · simp [workingOrder, Finset.lcm_eq_zero_iff.mpr hzero]
  have hp : 0 < A.prod b := prod_pos (fun i hi ↦ Nat.pos_of_ne_zero (fun h ↦ hzero ⟨i, hi, h⟩))
  have hsp : 0 < D.lcm s := by
    apply Nat.pos_of_ne_zero
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    rintro ⟨d, hm, hz⟩
    rw [hj d hm] at hz
    exact (pow_ne_zero _ hℓ.ne') hz
  calc
    workingOrder A b D s ≤ A.prod b * D.lcm s :=
      Nat.le_of_dvd (Nat.mul_pos hp hsp) ((Nat.lcm_dvd_mul _ _).trans
        (Nat.mul_dvd_mul (A.lcm_dvd_prod b) dvd_rfl))
    _ ≤ (A.prod a) ^ 4 * (18 * t ^ 2) :=
      Nat.mul_le_mul (axis_prod_le ha hb) (short_lcm_le ht hℓ hj hs hd)
    _ = _ := Nat.mul_comm _ _

/-- The common-order bound fits in the `N/B` complementary coordinate settings
uniformly for every block volume satisfying the paper's `B¹² ≤ N`. -/
theorem eventually_workingCapacity_le :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℕ, 0 < B → B ^ 12 ≤ N →
      18 * (Nat.clog 2 N) ^ 2 * B ^ 4 ≤ N / B := by
  have hclog : Tendsto (Nat.clog 2) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_gt_atTop (2 ^ k : ℕ)] with n hn
    exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 hn).le
  have hg := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)
    ).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 648)
  filter_upwards [hclog.eventually hg, eventually_gt_atTop (1 : ℕ)] with N hN hN₁ B hB hvol
  let t := Nat.clog 2 N
  have ht := Nat.clog_pos (by decide : 1 < 2) hN₁
  have hg' : 648 * t ^ 4 ≤ 2 ^ t := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ t)).mp hN
    exact_mod_cast (show (648 : ℝ) * t ^ 4 ≤ 2 ^ t by linarith)
  have hpow : 2 ^ (t - 1) < N := Nat.pow_lt_of_lt_clog (show t - 1 < t by dsimp [t]; omega)
  have hsq : (18 * t ^ 2) ^ 2 ≤ N := by
    have heq : 2 ^ t = 2 ^ (t - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ t by exact ht)]
      rw [pow_succ]
    rw [heq] at hg'
    nlinarith only [hg', hpow]
  have hBpow : B ^ 10 ≤ N := (Nat.pow_le_pow_right hB (by decide : 10 ≤ 12)).trans hvol
  apply (Nat.le_div_iff_mul_le hB).2
  change 18 * t ^ 2 * B ^ 4 * B ≤ N
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (18 * t ^ 2 * B ^ 4 * B) ^ 2 = (18 * t ^ 2) ^ 2 * B ^ 10 := by ring
    _ ≤ N * N := Nat.mul_le_mul hsq hBpow
    _ = N ^ 2 := (sq _).symm

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingPrimes
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supply of auxiliary primes for the Fourier working lengths

Even after deleting the radix and the field characteristic, the primes between
`t` and `t²` have product larger than `2^(t+1)` for all sufficiently large `t`.
Chebyshev's elementary estimates suffice for this use of the prime number theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Finset Real

section

private theorem sum_le_sum_erase_add {s : Finset ℕ} {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p ∈ s, log p ≤ c) :
    ∑ p ∈ s, log p ≤ (∑ p ∈ s.erase n, log p) + c := by
  by_cases hn : n ∈ s
  · rw [← sum_erase_add _ _ hn]
    gcongr
    exact h _ hn
  · simpa [erase_eq_of_notMem hn] using hc

private theorem theta_le_working_sum {t : ℕ} (ht : 1 ≤ t) (a b : ℕ) :
    Chebyshev.theta (t ^ 2 : ℕ) ≤ Chebyshev.theta t +
      (∑ p ∈ workingPrimes t a b, log p) + 2 * log ((t : ℝ) ^ 2) := by
  let s := (Nat.primesLE (t ^ 2)).filter (t ≤ ·)
  have htl : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hc : 0 ≤ log ((t : ℝ) ^ 2) := log_nonneg (one_le_pow₀ htl)
  have hcap (p) (hp : p ∈ s) : log p ≤ log ((t : ℝ) ^ 2) := by
    obtain ⟨hp', _⟩ := mem_filter.mp hp
    apply log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp').pos)
    exact_mod_cast Nat.le_of_mem_primesLE hp'
  have h₁ := sum_le_sum_erase_add (n := a) hc hcap
  have h₂ := sum_le_sum_erase_add (s := s.erase a) (n := b) hc
    (fun p hp ↦ hcap p (mem_of_mem_erase hp))
  have hsmall : (∑ p ∈ (Nat.primesLE (t ^ 2)).filter (fun p ↦ ¬t ≤ p), log p) ≤
      ∑ p ∈ Nat.primesLE t, log p := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp', hlt⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_of_mem_primesLE hp'⟩
    · intro p hp _
      exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
  have hsplit := sum_filter_add_sum_filter_not (Nat.primesLE (t ^ 2)) (t ≤ ·) (fun p ↦ log p)
  change (∑ p ∈ s, log p) + _ = _ at hsplit
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  change _ ≤ _ + (∑ p ∈ (s.erase a).erase b, log p) + _
  linarith

/-- Uniformly in the two exclusions, Chebyshev's lower bound supplies the
required product of auxiliary primes. -/
theorem eventually_pow_lt_prod_workingPrimes :
    ∀ᶠ t : ℕ in atTop, ∀ a b : ℕ, 2 ^ (t + 1) < ∏ p ∈ workingPrimes t a b, p := by
  have hslow := (isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hslow, eventually_ge_atTop 128]
    with t hlog ht a b
  have htr : (128 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have htl := log_nonneg (show (1 : ℝ) ≤ t by linarith)
  simp only [Real.norm_eq_abs, id, abs_of_nonneg htl, abs_of_pos htpos] at hlog
  have hlog2lo : (1 : ℝ) / 2 < log 2 := by linarith [log_two_gt_d9]
  have hlog2hi : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hlo := Chebyshev.theta_ge (t ^ 2)
  push_cast at hlo
  rw [sqrt_sq htpos.le, log_pow] at hlo
  have hu := Chebyshev.theta_le_log4_mul_x htpos.le
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at hu
  have hmass := theta_le_working_sum (show 1 ≤ t by omega) a b
  push_cast at hmass
  rw [log_pow] at hmass
  norm_num1 at hlo hu hmass
  have hlogadd : log ((t : ℝ) ^ 2 + 1) ≤ 2 * t := by
    calc
      _ ≤ log (((t : ℝ) + 1) ^ 2) := log_le_log (by positivity) (by nlinarith)
      _ ≤ 2 * t := by
        rw [log_pow]
        norm_num1
        linarith [log_le_sub_one_of_pos (show 0 < (t : ℝ) + 1 by positivity)]
  have hsum : ((t : ℝ) + 1) * log 2 < ∑ p ∈ workingPrimes t a b, log p := by
    nlinarith only [hlo, hu, hmass, hlogadd, mul_le_mul_of_nonneg_left hlog htpos.le,
      mul_le_mul_of_nonneg_left hlog2lo.le (sq_nonneg (t : ℝ)),
      mul_le_mul_of_nonneg_left hlog2hi htpos.le, hlog2hi, hlog,
      mul_nonneg (sub_nonneg.mpr htr) htpos.le, htr]
  have hp (p) (hp : p ∈ workingPrimes t a b) : (0 : ℝ) < p := by
    exact_mod_cast (mem_workingPrimes.mp hp).1.pos
  have hcmp : ((2 : ℝ) ^ (t + 1)) < ∏ p ∈ workingPrimes t a b, (p : ℝ) := by
    apply (log_lt_log_iff (by positivity) (prod_pos hp)).mp
    rw [log_prod (fun p hp' ↦ (hp p hp').ne'), log_pow]
    push_cast
    exact hsum
  rw [← Nat.cast_prod] at hcmp
  exact_mod_cast hcmp

/-- The remaining primes in the paper's construction have product greater than
`2N` for every `N ≤ 2^t`, with a single threshold in `t`. -/
theorem eventually_two_mul_lt_prod_workingPrimes :
    ∀ᶠ t : ℕ in atTop, ∀ a b N : ℕ, N ≤ 2 ^ t →
      2 * N < ∏ p ∈ workingPrimes t a b, p := by
  filter_upwards [eventually_pow_lt_prod_workingPrimes] with t ht a b N hN
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hN) (by simpa [pow_succ, Nat.mul_comm] using ht a b)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingLengths
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coprime working lengths for the geometric-grid algorithm

A prefix of the available small primes is padded by a single radix power.
The chosen working length is within a factor of three of the requested
convolution length and all its factors are small and prime to the characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Polynomial

theorem fourierRadix_prime (K : Type*) [Field K] : Nat.Prime (fourierRadix K) := by
  unfold fourierRadix
  split <;> decide

theorem fourierRadix_le_three (K : Type*) [Field K] : fourierRadix K ≤ 3 := by
  unfold fourierRadix
  split <;> decide

theorem fourierRadix_cast_ne_zero (K : Type*) [Field K] : (fourierRadix K : K) ≠ 0 := by
  unfold fourierRadix
  split <;> rename_i h
  · intro hz
    have := CharP.ringChar_of_prime_eq_zero Nat.prime_three hz
    omega
  · intro hz
    exact h (CharP.ringChar_of_prime_eq_zero Nat.prime_two hz)

private theorem exists_crossing_factor {k : ℕ} (hk : 1 < k) (s : Finset ℕ)
    (hs : k ≤ ∏ p ∈ s, p) :
    ∃ u ⊆ s, ∃ p ∈ s, p ∉ u ∧ (∏ q ∈ u, q) < k ∧ k ≤ (∏ q ∈ u, q) * p := by
  induction s using Finset.induction_on with
  | empty => simp at hs; omega
  | @insert x s hx ih =>
    by_cases hc : k ≤ ∏ p ∈ s, p
    · obtain ⟨u, hu, p, hp, hpu, hlt, hle⟩ := ih hc
      exact ⟨u, hu.trans (subset_insert _ _), p, mem_insert_of_mem hp, hpu, hlt, hle⟩
    · rw [prod_insert hx, mul_comm] at hs
      exact ⟨s, subset_insert _ _, x, mem_insert_self .., hx, lt_of_not_ge hc, hs⟩

/-- Least radix padding brings `P` up to the target `k`. Its exponent is positive and the
working length is still strictly below `k * ℓ`. -/
theorem exists_radix_padding {ℓ k P : ℕ} (hℓ : 1 < ℓ) (hP : 0 < P) (hPk : P < k) :
    ∃ j : ℕ, 0 < j ∧ k ≤ P * ℓ ^ j ∧ P * ℓ ^ j < k * ℓ ∧
      ∀ i < j, P * ℓ ^ i < k := by
  have hex : ∃ j : ℕ, k ≤ P * ℓ ^ j :=
    ⟨k, (Nat.lt_pow_self hℓ).le.trans (Nat.le_mul_of_pos_left _ hP)⟩
  have hge := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! hn
    have hzero := Nat.eq_zero_of_le_zero hn
    simp [hzero] at hge
    omega
  have hmin : ∀ i < Nat.find hex, P * ℓ ^ i < k := fun i hi ↦ lt_of_not_ge (Nat.find_min hex hi)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨Nat.find hex, hpos, hge, ?_, hmin⟩
  rw [hm, pow_succ, ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (hmin m (by omega)) (by omega)

/-- Construct the manuscript's working length from any sufficiently long list of
available primes. The omitted characteristic also allows characteristic zero. -/
theorem exists_workingFactors_of_primes (K : Type*) [Field K] {a t : ℕ} (ha : 2 ≤ a)
    (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime ∧ p ≤ t ^ 2 ∧
      p ≠ fourierRadix K ∧ p ≠ ringChar K) (hbig : 2 * a ≤ ∏ p ∈ s, p) :
    Nonempty (WorkingFactors K a t) := by
  let ℓ := fourierRadix K
  have hpℓ : ℓ.Prime := fourierRadix_prime K
  have hℓ : ℓ ≤ 3 := fourierRadix_le_three K
  obtain ⟨u, hus, p, hps, -, hlt, hle⟩ := exists_crossing_factor (by omega) s hbig
  let P := ∏ q ∈ u, q
  have hP : 0 < P := Finset.prod_pos fun q hq ↦ (hprime q (hus hq)).1.pos
  obtain ⟨j, hj, hlo, hup, hmin⟩ := exists_radix_padding hpℓ.one_lt hP hlt
  have hsmall : ℓ ^ j ≤ 3 * t ^ 2 := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hprev : ℓ ^ i < p := Nat.lt_of_mul_lt_mul_left ((hmin i (by omega)).trans_le hle)
    rw [hi, pow_succ, mul_comm]
    exact Nat.mul_le_mul hℓ (hprev.le.trans (hprime p hps).2.1)
  have hco (q : ℕ) (hq : q ∈ u) : q.Coprime (ℓ ^ j) := by
    obtain ⟨hqp, -, hne, -⟩ := hprime q (hus hq)
    exact ((Nat.coprime_primes hqp hpℓ).mpr hne).pow_right _
  have hq1 : 1 < ℓ ^ j := one_lt_pow₀ hpℓ.one_lt hj.ne'
  have hnew : ℓ ^ j ∉ u := fun hy ↦ hq1.ne' (by simpa [Nat.Coprime] using (hco _ hy))
  refine ⟨⟨insert (ℓ ^ j) u, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl | hu
    · omega
    · exact (hprime _ (hus hu)).1.two_le
  · intro d hd
    rcases mem_insert.mp hd with rfl | hu
    · exact hsmall
    · have := (hprime _ (hus hu)).2.1; omega
  · intro d hd
    rcases mem_insert.mp hd with rfl | hu
    · simpa using pow_ne_zero j (fourierRadix_cast_ne_zero K)
    · obtain ⟨hqp, -, -, hchar⟩ := hprime _ (hus hu)
      exact fun hz ↦ hchar (CharP.ringChar_of_prime_eq_zero hqp hz).symm
  · intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact (hxy rfl).elim
    · exact (hco _ hy).symm
    · exact hco _ hx
    · exact (Nat.coprime_primes (hprime _ (hus hx)).1 (hprime _ (hus hy)).1).mpr hxy
  · simpa [prod_insert hnew, P, mul_comm] using hlo
  · rw [prod_insert hnew, mul_comm]
    exact hup.trans_le (by nlinarith)

/-- The least radix power sufficient for the short transform on a factor of size `d`. -/
theorem exists_short_radix_order (K : Type*) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    ∃ j : ℕ, 2 * d ≤ fourierRadix K ^ j ∧ fourierRadix K ^ j < 6 * d ∧
      (∀ i < j, fourierRadix K ^ i < 2 * d) := by
  obtain ⟨j, -, h, hu, hm⟩ := exists_radix_padding (fourierRadix_prime K).one_lt
    (P := 1) (by decide) (show 1 < 2 * d by omega)
  simp only [one_mul] at h hu hm
  exact ⟨j, h, hu.trans_le (by nlinarith [fourierRadix_le_three K]), hm⟩

/-- All axis sizes at most `N` have admissible working lengths, uniformly in the field,
when the group size `N` is sufficiently large. -/
theorem eventually_exists_workingFactors :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (K : Type*) [Field K] (a : ℕ), 2 ≤ a → a ≤ N →
      Nonempty (WorkingFactors K a (Nat.clog 2 N)) := by
  have hlim : Filter.Tendsto (Nat.clog 2) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr (fun k ↦ ?_)
    filter_upwards [Filter.eventually_ge_atTop (2 ^ k)] with N hN
    simpa [Nat.clog_pow _ _ (by decide : 1 < 2)] using Nat.clog_mono_right 2 hN
  filter_upwards [hlim.eventually eventually_two_mul_lt_prod_workingPrimes] with N hN K _ a ha hau
  let s := workingPrimes (Nat.clog 2 N) (fourierRadix K) (ringChar K)
  refine exists_workingFactors_of_primes K ha s ?_ ?_
  · intro p hp
    exact ⟨(mem_workingPrimes.mp hp).1, (mem_workingPrimes.mp hp).2.2⟩
  · exact (Nat.mul_le_mul_left 2 hau).trans (hN _ _ N (Nat.le_pow_clog (by decide : 1 < 2) N)).le

/-- The field generated by a primitive `M`th root has degree at most `M` over
the base field, even when the cyclotomic polynomial is reducible there. -/
theorem working_cyclotomic_finrank_le (K : Type*) [Field K] {M : ℕ} [NeZero M] [NeZero (M : K)] :
    Module.finrank K (CyclotomicField M K) ≤ M := by
  let ζ := IsCyclotomicExtension.zeta M K (CyclotomicField M K)
  have hζ : IsPrimitiveRoot ζ M := IsCyclotomicExtension.zeta_spec M K _
  rw [(hζ.powerBasis K).finrank, hζ.powerBasis_dim K]
  have hd : minpoly K ζ ∣ (X ^ M - C (1 : K)) := minpoly.dvd K ζ (by simp [hζ.pow_eq_one])
  simpa only [natDegree_X_pow_sub_C] using Polynomial.natDegree_le_of_dvd hd (X_pow_sub_C_ne_zero (NeZero.pos _) (1 : K))

/-- Auxiliary Fourier roots of every divisor order are powers of the same generator. -/
theorem working_cyclotomic_root (K : Type*) [Field K] {M k : ℕ} [NeZero M] [NeZero (M : K)]
    (hk : k ∣ M) :
    IsPrimitiveRoot (IsCyclotomicExtension.zeta M K (CyclotomicField M K) ^ (M / k)) k :=
  (IsCyclotomicExtension.zeta_spec M K _).pow (NeZero.pos _) (Nat.div_mul_cancel hk).symm

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingGroup
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common extension for the Fourier transforms within one group of axes -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Filter

section

variable (K : Type*) [Field K] {ι : Type*} [Fintype ι]

namespace WorkingGroup

variable {K} {a : ι → ℕ} {t : ℕ} (w : WorkingGroup K a t)

theorem length_dvd_order (i : ι) : w.length i ∣ w.order :=
  (Finset.dvd_lcm (mem_univ i)).trans (Nat.dvd_lcm_left ..)

theorem short_dvd_order {i : ι} {d : ℕ} (hd : d ∈ (w.axes i).factors) :
    fourierRadix K ^ w.shortExponent d ∣ w.order :=
  (Finset.dvd_lcm (show d ∈ w.shortFactors from mem_biUnion.mpr ⟨i, mem_univ _, hd⟩)).trans
    (Nat.dvd_lcm_right ..)

theorem order_cast_ne_zero : (w.order : K) ≠ 0 := by
  apply workingOrder_cast_ne_zero
  · intro i _
    simpa [length] using Finset.prod_ne_zero_iff.mpr (w.axes i).cast_ne_zero
  · intro d _
    exact_mod_cast (show ((fourierRadix K : K) ^ w.shortExponent d) ≠ 0 from
      pow_ne_zero _ (fourierRadix_cast_ne_zero K))

theorem extension_degree_le : Module.finrank K (CyclotomicField w.order K) ≤ w.order := by
  let : NeZero (w.order : K) := ⟨w.order_cast_ne_zero⟩
  let : NeZero w.order := NeZero.of_neZero_natCast K
  exact working_cyclotomic_finrank_le K

/-- A single primitive root supplies all the long and short transforms of the group. -/
theorem exists_roots : ∃ ζ : CyclotomicField w.order K, IsPrimitiveRoot ζ w.order ∧
    (∀ i, IsPrimitiveRoot (ζ ^ (w.order / w.length i)) (w.length i)) ∧
    ∀ i, ∀ d ∈ (w.axes i).factors, IsPrimitiveRoot
      (ζ ^ (w.order / fourierRadix K ^ w.shortExponent d)) (fourierRadix K ^ w.shortExponent d) := by
  let : NeZero (w.order : K) := ⟨w.order_cast_ne_zero⟩
  let : NeZero w.order := NeZero.of_neZero_natCast K
  exact ⟨_, IsCyclotomicExtension.zeta_spec w.order K _, fun i ↦
    working_cyclotomic_root K (w.length_dvd_order i), fun _ _ hd ↦
    working_cyclotomic_root K (w.short_dvd_order hd)⟩

theorem order_le (ht : 0 < t) (ha : ∀ i, 2 ≤ a i) : w.order ≤ 18 * t ^ 2 * (∏ i, a i) ^ 4 := by
  apply workingOrder_le (j := w.shortExponent) ht (fourierRadix_prime K).pos
    (fun i _ ↦ ha i) (fun i _ ↦ (w.axes i).upper)
  · intro d hd
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hd
    exact (w.axes i).factor_le _ hi
  · intros
    rfl
  · intro d hd
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hd
    exact w.short_upper i _ hi

end WorkingGroup

/-- For sufficiently large total volume `N`, every axis group with `B¹² ≤ N` has
admissible long and short working lengths. Their common cyclotomic field has
degree at most `M`, and `M ≤ 18 t² B⁴ ≤ N/B`. The threshold is uniform in
the field and the axes. -/
theorem eventually_exists_workingGroup :
    ∀ᶠ N : ℕ in atTop, ∀ (K : Type*) [Field K] (ι : Type*) [Fintype ι] (a : ι → ℕ),
      (∀ i, 2 ≤ a i) → (∏ i, a i) ^ 12 ≤ N →
      ∃ w : WorkingGroup K a (Nat.clog 2 N),
        Module.finrank K (CyclotomicField w.order K) ≤ w.order ∧
        w.order ≤ 18 * (Nat.clog 2 N) ^ 2 * (∏ i, a i) ^ 4 ∧
        18 * (Nat.clog 2 N) ^ 2 * (∏ i, a i) ^ 4 ≤ N / (∏ i, a i) := by
  classical
  filter_upwards [eventually_exists_workingFactors, eventually_workingCapacity_le,
    eventually_gt_atTop (1 : ℕ)] with N hN hcap hNpos K _ ι _ a ha hvol
  let B := ∏ i, a i
  have hB : 0 < B := Finset.prod_pos (fun i _ ↦ by have := ha i; omega)
  have hau (i : ι) : a i ≤ N :=
    ((Finset.single_le_prod' (fun j _ ↦ (ha j).trans' (by decide)) (mem_univ i)).trans
      (Nat.le_pow (by decide : 0 < 12))).trans hvol
  let axis (i : ι) := Classical.choice (hN K (a i) (ha i) (hau i))
  let j (d : ℕ) := if h : 2 ≤ d then Nat.find (exists_short_radix_order K h) else 0
  have hj (d : ℕ) (hd : 2 ≤ d) := Nat.find_spec (exists_short_radix_order K hd)
  let w : WorkingGroup K a (Nat.clog 2 N) :=
    { axes := axis
      shortExponent := j
      short_lower i d hd := by simpa [j, (axis i).factor_ge d hd] using (hj d ((axis i).factor_ge d hd)).1
      short_upper i d hd := by simpa [j, (axis i).factor_ge d hd] using (hj d ((axis i).factor_ge d hd)).2.1
      short_min i d hd := by simpa [j, (axis i).factor_ge d hd] using (hj d ((axis i).factor_ge d hd)).2.2 }
  exact ⟨w, w.extension_degree_le, w.order_le (Nat.clog_pos (by decide) hNpos) ha,
    hcap B hB hvol⟩

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridAssembly
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reassembling the grouped transforms on the original grid of coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open Finset Matrix

variable {K : Type*} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
  {P : ι → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  (A : ∀ i, Matrix (P i) (P i) K)

omit [∀ i, Fintype (P i)] in
theorem partialGrid_eq_fiberGrid (S : Finset ι) :
    partialGrid A S = (fiberGrid A S).submatrix
      (Equiv.piEquivPiSubtypeProd (· ∈ S) P) (Equiv.piEquivPiSubtypeProd (· ∈ S) P) := by
  classical
  ext x y
  rw [Matrix.submatrix_apply, fiberGrid, Matrix.blockDiagonal_apply]
  change (∏ i, (if i ∈ S then A i else 1) (x i) (y i)) =
    if (fun i : {i // i ∉ S} ↦ x i.val) = (fun i : {i // i ∉ S} ↦ y i.val) then
      ∏ i : S, A i.val (x i) (y i) else 0
  have hp (i : S) : (if i.val ∈ S then A i.val else 1) (x i) (y i) =
      A i.val (x i) (y i) := by rw [ite_eq_left i.property]
  have hn (i : {i // i ∉ S}) : (if i.val ∈ S then A i.val else 1) (x i) (y i) =
      (1 : Matrix (P i.val) (P i.val) K) (x i) (y i) := by rw [ite_eq_right i.property]
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
  simp_rw [hp, hn]
  split_ifs with h
  · have hx (i : {i // i ∉ S}) : x i = y i := congrFun h i
    have hid : (∏ i : {i // i ∉ S}, (1 : Matrix (P i.val) (P i.val) K) (x i) (y i)) = 1 :=
      Finset.prod_eq_one (fun i _ ↦ by rw [hx i, Matrix.one_apply_eq])
    rw [hid, mul_one]
    exact Finset.prod_congr (by ext; simp) (fun _ _ ↦ rfl)
  · obtain ⟨i, hi⟩ : ∃ i : {i // i ∉ S}, x i.val ≠ y i.val := by
      contrapose! h
      exact funext h
    have hid : (∏ j : {i // i ∉ S}, (1 : Matrix (P j.val) (P j.val) K) (x j) (y j)) = 0 :=
      Finset.prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)
    rw [hid, mul_zero]

theorem partialGrid_disjoint_mul {S T : Finset ι} (h : Disjoint S T) :
    partialGrid A S * partialGrid A T = partialGrid A (S ∪ T) := by
  rw [partialGrid, partialGrid, partialGrid, ← gridTensor_mul]
  apply congrArg gridTensor
  funext i
  by_cases hs : i ∈ S
  · simp [hs, Finset.disjoint_left.mp h hs]
  · by_cases ht : i ∈ T <;> simp [hs, ht]

/-- The single-axis matrix is run once per complementary fiber. -/
theorem axis_realizable_on_full_grid (i : ι) :
    RealizableAtMost (partialGrid A {i})
      (Fintype.card (∀ j : {j // j ≠ i}, P j.val) * complexity (A i)) := by
  have hid : partialGrid A {i} = axisMatrix A i := by simp [partialGrid, axisMatrix]
  rw [hid, axisMatrix_eq_blockDiagonal]
  exact (((complexity_le_iff ..).mp le_rfl).blockDiagonal _).submatrix
    (Equiv.piSplitAt i P) (Equiv.piSplitAt i P).toEmbedding

private theorem realizable_partialGrid_list (gs : List (List ι)) (hn : gs.flatten.Nodup)
    (C : ℕ) (hb : ∀ g ∈ gs, RealizableAtMost (partialGrid A g.toFinset) C) :
    RealizableAtMost (partialGrid A gs.flatten.toFinset) (gs.length * C) := by
  induction gs with
  | nil =>
    simp only [List.flatten_nil, List.toFinset_nil, partialGrid, Finset.notMem_empty,
      ite_false, if_false, gridTensor_one, List.length_nil, Nat.zero_mul]
    refine ⟨0, le_rfl, ⟨.nil, fun i ↦ .scaled 1 (.inl i)⟩, ?_⟩
    ext i j
    simp [Circuit.matrix, Circuit.eval, Readout.eval, Matrix.one_apply, Pi.single_apply]
  | cons g gs ih =>
    simp only [List.flatten_cons, List.nodup_append] at hn
    have hd : Disjoint g.toFinset gs.flatten.toFinset := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      exact hn.2.2 i (List.mem_toFinset.mp hi) i (List.mem_toFinset.mp hi') rfl
    rw [List.flatten_cons, List.toFinset_append, ← partialGrid_disjoint_mul A hd]
    simpa [Nat.succ_mul, Nat.add_comm] using
      (hb g (.head _)).mul (ih hn.2.1 (fun d hm ↦ hb d (.tail _ hm)))

/-- If every large axis and every small group costs at most `C` on all its fibers,
the circuit for the original (unpermuted) tensor product costs at most `25*C`. -/
theorem complexity_gridTensor_of_partition {N C : ℕ} {xs : List ι}
    (w : GridPartition (fun i ↦ Fintype.card (P i)) N xs)
    (hxs : xs.Perm (Finset.univ : Finset ι).toList) (hN : 1 < N)
    (hv : axisVolume (fun i ↦ Fintype.card (P i)) xs = N)
    (hlarge : ∀ i ∈ w.large, Fintype.card (∀ j : {j // j ≠ i}, P j.val) * complexity (A i) ≤ C)
    (hsmall : ∀ g ∈ w.rest :: w.full, complexity (fiberGrid A g.toFinset) ≤ C) :
    complexity (gridTensor A) ≤ 25 * C := by
  let gs := (w.large.map (fun i ↦ [i])) ++ w.rest :: w.full
  have hflat : gs.flatten.Perm (Finset.univ : Finset ι).toList := by
    have hs (l : List ι) : (l.map (fun i ↦ [i])).flatten = l := by induction l <;> simp_all
    simpa [gs, hs] using w.covers.trans hxs
  have hparts := realizable_partialGrid_list A gs (hflat.nodup_iff.mpr (Finset.nodup_toList _)) C
  have hcost : RealizableAtMost (partialGrid A gs.flatten.toFinset) (gs.length * C) := by
    apply hparts
    intro g hg
    rcases List.mem_append.mp hg with hl | hs
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
      apply (complexity_le_iff ..).mp
      exact ((complexity_le_iff ..).mpr (axis_realizable_on_full_grid A i)).trans (hlarge i hi)
    · rw [partialGrid_eq_fiberGrid]
      exact ((complexity_le_iff ..).mp (hsmall g hs)).submatrix
        (Equiv.piEquivPiSubtypeProd (· ∈ g.toFinset) P)
        (Equiv.piEquivPiSubtypeProd (· ∈ g.toFinset) P).toEmbedding
  have hall : gs.flatten.toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset, hflat.mem_iff, Finset.mem_toList]
  have hid : partialGrid A gs.flatten.toFinset = gridTensor A := by simp [hall, partialGrid]
  rw [hid] at hcost
  apply ((complexity_le_iff ..).mpr hcost).trans
  have hlen := w.length_le hN hv
  apply Nat.mul_le_mul_right
  simp [gs]
  omega

/-- Apply the greedy partition and compose the local circuits. The small-group
estimate is needed only at volumes satisfying the extension-capacity threshold. -/
theorem complexity_gridTensor_of_group_bounds {N C : ℕ} (hN : 1 < N)
    (hvol : ∏ i, Fintype.card (P i) = N)
    (hlarge : ∀ i, N < Fintype.card (P i) ^ 24 →
      Fintype.card (∀ j : {j // j ≠ i}, P j.val) * complexity (A i) ≤ C)
    (hsmall : ∀ S : Finset ι, (∀ i ∈ S, Fintype.card (P i) ^ 24 ≤ N) →
      (∏ i : S, Fintype.card (P i.val)) ^ 12 ≤ N → complexity (fiberGrid A S) ≤ C) :
    complexity (gridTensor A) ≤ 25 * C := by
  let xs := (univ : Finset ι).toList
  let a (i : ι) := Fintype.card (P i)
  obtain ⟨w⟩ := exists_gridPartition a hN xs
  have hxs : xs.Nodup := Finset.nodup_toList _
  have hv : axisVolume a xs = N := by
    rw [axisVolume, ← List.prod_toFinset a hxs]
    simpa [xs, a] using hvol
  apply complexity_gridTensor_of_partition A w (.refl _) hN hv
    (fun i hi ↦ hlarge i (w.large_spec i hi))
  intro g hg
  have hsmallmem : ∀ i ∈ g, i ∈ w.rest ++ w.full.flatten := by
    intro i hi
    rcases List.mem_cons.mp hg with rfl | hf
    · exact List.mem_append_left _ hi
    · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨g, hf, hi⟩)
  have hnd := (List.nodup_append.mp (w.covers.nodup_iff.mpr hxs)).2.1
  have hgn : g.Nodup := by
    rcases List.mem_cons.mp hg with rfl | hf
    · exact (List.nodup_append.mp hnd).1
    · exact (List.nodup_flatten.mp (List.nodup_append.mp hnd).2.1).1 _ hf
  apply hsmall g.toFinset
  · exact fun i hi ↦ w.small_spec _ (hsmallmem _ (List.mem_toFinset.mp hi))
  · change (∏ i : g.toFinset, a i.val) ^ 12 ≤ N
    rw [Finset.prod_coe_sort, List.prod_toFinset a hgn]
    rcases List.mem_cons.mp hg with rfl | hf
    · exact w.rest_upper
    · exact w.full_upper g hf

omit [∀ i, DecidableEq (P i)] in
/-- The complementary coordinate tuple has exactly `N/B` settings. -/
theorem card_group_complement (S : Finset ι) {N : ℕ} (hvol : ∏ i, Fintype.card (P i) = N)
    (hp : ∀ i ∈ S, 0 < Fintype.card (P i)) :
    Fintype.card (∀ j : {j // j ∉ S}, P j.val) = N / (∏ i : S, Fintype.card (P i.val)) := by
  have hprod := Fintype.prod_subtype_mul_prod_subtype (· ∈ S) (fun i ↦ Fintype.card (P i))
  rw [hvol] at hprod
  have hpos : 0 < ∏ i : S, Fintype.card (P i.val) := Finset.prod_pos fun i _ ↦ hp _ i.property
  have heq : (∏ i : S, Fintype.card (P i.val)) *
      (∏ j : {j // j ∉ S}, Fintype.card (P j.val)) = N := by
    convert! hprod using 2
    all_goals try with_reducible_and_instances rfl
    exact Finset.prod_congr (by ext; simp) (fun _ _ ↦ rfl)
  rw [← heq, Nat.mul_div_cancel_left _ hpos, Fintype.card_pi]

/-- Replace the complementary-coordinate labels by a compact batch index for
use with the scalar-descent circuit. This reindexing costs no gates. -/
theorem complexity_fiberGrid_eq_fin (S : Finset ι) {h : ℕ}
    (hc : Fintype.card (∀ j : {j // j ∉ S}, P j.val) = h) :
    complexity (fiberGrid A S) = complexity (Matrix.blockDiagonal (fun _ : Fin h ↦
      gridTensor (fun i : S ↦ A i.val))) := by
  let e := Fintype.equivFinOfCardEq hc
  let q := (Equiv.refl (∀ i : S, P i.val)).prodCongr e
  rw [← complexity_reindex (fiberGrid A S) q q]
  congr 1
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases hij : i = j
  · subst j
    simp [q, fiberGrid, Matrix.reindex_apply, Matrix.blockDiagonal_apply]
  · simp [q, fiberGrid, Matrix.reindex_apply, Matrix.blockDiagonal_apply, hij]

/-- Real-valued gate budgets on the large axes and descended small blocks assemble
with the same factor 25. The small-group costs here use `Fin (N/B)`, matching
the packed scalar-descent theorem. -/
theorem complexity_gridTensor_of_batch_bounds {N : ℕ} {C : ℝ} (hN : 1 < N) (hC : 0 ≤ C)
    (hvol : ∏ i, Fintype.card (P i) = N) (hp : ∀ i, 0 < Fintype.card (P i))
    (hlarge : ∀ i, N < Fintype.card (P i) ^ 24 →
      (Fintype.card (∀ j : {j // j ≠ i}, P j.val) : ℝ) * complexity (A i) ≤ C)
    (hsmall : ∀ S : Finset ι, (∀ i ∈ S, Fintype.card (P i) ^ 24 ≤ N) →
      (∏ i : S, Fintype.card (P i.val)) ^ 12 ≤ N →
      (complexity (Matrix.blockDiagonal (fun _ : Fin (N / (∏ i : S, Fintype.card (P i.val))) ↦
        gridTensor (fun i : S ↦ A i.val))) : ℝ) ≤ C) :
    (complexity (gridTensor A) : ℝ) ≤ 25 * C := by
  have hg : complexity (gridTensor A) ≤ 25 * ⌊C⌋₊ := by
    apply complexity_gridTensor_of_group_bounds A hN hvol
    · intro i hi
      exact Nat.le_floor (by simpa only [Nat.cast_mul] using hlarge i hi)
    · intro S hs hB
      apply Nat.le_floor
      rw [complexity_fiberGrid_eq_fin A S (card_group_complement S hvol (fun i _ ↦ hp i))]
      exact hsmall S hs hB
  calc
    (complexity (gridTensor A) : ℝ) ≤ 25 * (⌊C⌋₊ : ℝ) := by exact_mod_cast hg
    _ ≤ 25 * C := mul_le_mul_of_nonneg_left (Nat.floor_le hC) (by norm_num)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridUniform
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending the eventual grid upper bound to every size -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter

universe v

/-- The naive row-by-row circuit gives a uniform bound below the size threshold
of the auxiliary-prime and extension-capacity construction. -/
theorem uniformGridUpper_of_eventually
    (h : ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (K : Type v) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
        (T : ∀ i, Matrix (Fin (a i)) (Fin (a i)) K), (∀ i, 2 ≤ a i) →
        (∀ i, GridFactor (T i)) → (∏ i, a i) = N →
        (complexity (gridTensor T) : ℝ) ≤ C * N * (1 + Real.logb 2 N) ^ α) :
    UniformGridUpper.{v} := by
  intro α hα
  obtain ⟨C, hC, he⟩ := h α hα
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp he
  let D := max C (N₀ : ℝ)
  refine ⟨D, hC.trans_le (le_max_left ..), ?_⟩
  intro K _ ι _ _ a T ha hT
  let N := ∏ i, a i
  have hpos : 0 < N := Finset.prod_pos (fun i _ ↦ by have := ha i; omega)
  have hpos' : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)
  have hw : 1 ≤ (1 + Real.logb 2 N) ^ α :=
    Real.one_le_rpow (by linarith) (by linarith : 0 ≤ α)
  change (complexity (gridTensor T) : ℝ) ≤ D * N * (1 + Real.logb 2 N) ^ α
  by_cases hN : N₀ ≤ N
  · exact (hN₀ N hN K ι a T ha hT rfl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hpos') (by linarith))
  · have hnaive : complexity (gridTensor T) ≤ N * N := by
      simpa [N, Fintype.card_pi] using
        (complexity_le_iff ..).mpr (realizableAtMost_card_mul_card (gridTensor T))
    have hND : (N : ℝ) ≤ D := (show (N : ℝ) ≤ N₀ by exact_mod_cast (lt_of_not_ge hN).le).trans
      (le_max_right ..)
    calc
      (complexity (gridTensor T) : ℝ) ≤ N * (N : ℝ) := by exact_mod_cast hnaive
      _ ≤ D * N := mul_le_mul_of_nonneg_right hND hpos'
      _ ≤ D * N * (1 + Real.logb 2 N) ^ α := le_mul_of_one_le_right
        (mul_nonneg (hpos'.trans hND) hpos') hw

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GroupGrid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The character transform is a product of geometric grids

The finite abelian group structure theorem supplies the cyclic factors. Each
factor order divides the group exponent, so primitive roots for all factors
already lie in the given admissible field. Permuting the two index sets
identifies the character table entrywise with the tensor product.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped BigOperators

variable (G K : Type*) [AddCommGroup G] [Fintype G] [Field K]

/-- Every finite abelian group satisfying the manuscript's hypotheses has
a geometric grid presentation over its ground field. -/
theorem exists_fourierGrid (h : Admissible G K) : Nonempty (FourierGrid G K) := by
  classical
  let : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
    ⟨h.2, rootsOfUnity.isCyclic _ _⟩
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite (Multiplicative G)
  let A (i : ι) := Multiplicative (ZMod (n i))
  have (i : ι) : NeZero (n i) := NeZero.of_gt (hn i)
  have (i : ι) : HasEnoughRootsOfUnity K (n i) :=
    HasEnoughRootsOfUnity.of_dvd K (cyclicFactor_dvd_exponent e i)
  choose q hq using fun i => HasEnoughRootsOfUnity.exists_primitiveRoot K (n i)
  let axisEquiv (i : ι) : Fin (n i) ≃ A i :=
    (ZMod.finEquiv (n i)).toEquiv.trans Multiplicative.ofAdd
  let C := ((Equiv.piCongrRight axisEquiv).trans e.symm.toEquiv).trans Multiplicative.toAdd
  let R := (Equiv.piCongrRight (fun i => cyclicCharacterEquiv (hq i))).trans
    (((Pi.monoidHomMulEquiv A Kˣ).symm.trans e.symm.monoidHomCongrLeft).toEquiv)
  refine ⟨⟨ι, n, hn, q, hq, R.symm, C.symm, ?_⟩⟩
  ext f x
  change (↑((∏ i, ((cyclicCharacterEquiv (hq i)) (f i)).comp
      (Pi.evalMonoidHom A i)) (e (e.symm (fun i => axisEquiv i (x i))))) : K) = _
  rw [e.apply_symm_apply]
  simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply,
    Units.coe_prod, gridTensor, geometricMatrix_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (congrFun (reindex_fourierMatrix_zmod (hq i)) (f i)) (x i)

variable {G K}

omit [Fintype G] in
/-- The primitive roots give distinct evaluation nodes on every axis. -/
theorem FourierGrid.gridFactor (D : FourierGrid G K) (i : D.Axis) :
    GridFactor (geometricMatrix (D.size i) (D.root i)) := by
  apply GridFactor.geometric
  · exact (D.primitive i).ne_zero (by have := D.two_le i; omega)
  · exact fun a b hab => Fin.ext ((D.primitive i).pow_inj a.isLt b.isLt hab)

/-- The total grid size equals the group order. -/
theorem FourierGrid.prod_size (D : FourierGrid G K) : ∏ i, D.size i = Fintype.card G := by
  classical
  simpa [Fintype.card_pi] using (Fintype.card_congr D.cols).symm

open scoped Classical in
/-- Complexity of the grid agrees with both choices of transform direction. -/
theorem FourierGrid.complexity_eq (D : FourierGrid G K) (h : Admissible G K) :
    let C := complexity (gridTensor (fun i => geometricMatrix (D.size i) (D.root i)))
    complexity (fourierMatrix G K) = C ∧ complexity (inverseFourierMatrix G K) = C := by
  dsimp only
  rw [← D.reindex_eq, complexity_reindex, complexity_inverseFourierMatrix G K h]
  exact ⟨rfl, rfl⟩

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GroupGridBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specialization of the geometric grid upper estimate to character transforms -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u v

/-- The geometric-grid algorithm gives the uniform upper half of the Fourier
complexity theorem with the same exponent and constants, in all characteristics. -/
theorem uniformFourierUpper_of_grid (hg : UniformGridUpper.{v}) : UniformFourierUpper.{u,v} := by
  classical
  intro ε hε
  obtain ⟨C, hc, h⟩ := hg (1/2 + ε) (by linarith)
  refine ⟨C, hc, ?_⟩
  intro G K _ _ _ had _
  obtain ⟨D⟩ := exists_fourierGrid G K had
  have hgrid := h K D.Axis D.size (fun i => geometricMatrix (D.size i) (D.root i))
    D.two_le D.gridFactor
  dsimp only at hgrid
  rw [D.prod_size] at hgrid
  rw [(D.complexity_eq had).1]
  exact hgrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FixedConvolution
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specialization of polynomial multiplication to fixed Toeplitz maps

A length-`n` program for the formal product has one output for each of the
`2*n-1` possible coefficients. Pinning its second operand gives all rows of a
fixed convolution at the same binary-gate budget. Reading the low coefficients
gives the triangular Toeplitz map, and reading the middle coefficients of a
padded product gives arbitrary signed offsets.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial OAI.LinearAlgebra.SpectralBooks
open scoped BigOperators

variable {R K : Type*} [CommRing R]
/-- At a fixed right operand the left-input block of the Jacobian is the
ordinary convolution matrix. -/
theorem derivativeRow_convolution_left [CommRing K] (φ : R →+* K) {n : ℕ} (y : Fin n → K) (d : ℕ)
    (i : Fin n) :
    derivativeRow φ (Sum.elim (fun _ => 0) y) (convolutionCoefficient R n d) (.inl i) =
      ∑ j : Fin n, if i.val + j.val = d then y j else 0 := by
  classical
  simp only [derivativeRow, convolutionCoefficient, map_sum, pderiv_mul, map_add, map_mul,
    eval₂Hom_X', Sum.elim_inl, zero_mul, add_zero, pderiv_X, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp [apply_ite]
  · intro j _ hj
    simp [hj]
  · simp

variable [Field K]

/-- Specializing a shared formal multiplication program produces a shared linear
circuit of no greater cost for all coefficients of fixed convolution. -/
theorem ComputesConvolution.realizable_fixed {n r : ℕ}
    {P : MatrixMultiplication.Arithmetic.Program R (Fin n ⊕ Fin n) r}
    {out : Fin (2*n-1) → Fin r} (hP : ComputesConvolution P out) (φ : R →+* K) (y : Fin n → K) :
    RealizableAtMost (fixedConvolutionMatrix y) P.cost := by
  have h := (realizableAtMost_jacobian φ (Sum.elim (fun _ => 0) y) P out).submatrix id
    (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext d i
  change _ = derivativeRow φ _ (registerPolynomial P (out d)) (.inl i)
  rw [hP d, derivativeRow_convolution_left]
  rfl

private theorem fixedConvolutionMatrix_apply {n : ℕ} (y : Fin n → K)
    (d : Fin (2*n-1)) (i : Fin n) :
    fixedConvolutionMatrix y d i =
      if h : i.val ≤ d.val ∧ d.val-i.val < n then y ⟨d.val-i.val, h.2⟩ else 0 := by
  classical
  unfold fixedConvolutionMatrix
  split_ifs with h
  · let k : Fin n := ⟨d.val-i.val, h.2⟩
    rw [Finset.sum_eq_single k]
    · simp [k, Nat.add_sub_of_le h.1]
    · intro j _ hj
      apply ite_eq_right
      intro he
      apply hj
      apply Fin.ext
      change j.val = d.val - i.val
      omega
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    intro he
    apply h
    have := j.isLt
    omega

/-- Reading the low coefficients of length-`n` multiplication gives the lower
triangular Toeplitz matrix of any power series, with the same gate count. -/
theorem ComputesConvolution.realizable_truncMatrix {n r : ℕ}
    {P : MatrixMultiplication.Arithmetic.Program R (Fin n ⊕ Fin n) r}
    {out : Fin (2*n-1) → Fin r} (hP : ComputesConvolution P out) (φ : R →+* K)
    (f : PowerSeries K) : RealizableAtMost (ExactFourier.CoefficientTime.truncMatrix n f) P.cost := by
  let low (i : Fin n) : Fin (2*n-1) := ⟨i.val, by have := i.isLt; omega⟩
  have h := (hP.realizable_fixed φ (fun j => PowerSeries.coeff j.val f)).submatrix low
    (Function.Embedding.refl (Fin n))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  simp only [ExactFourier.CoefficientTime.truncMatrix, Matrix.submatrix_apply,
    Function.Embedding.refl_apply, fixedConvolutionMatrix_apply, low]
  split_ifs <;> first | rfl | (exfalso; have := i.isLt; omega)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralGridInputs
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the two integral companion constructions

The fixed-convolution hypothesis comes from the formal integer polynomial
multiplication circuit. The tensor-power shear hypothesis comes from integer
binary linear gates. In both cases exactly the same cost bound works in every
characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section MapCoefficients

variable {R K I O W : Type*} [Semiring R] [Semiring K]

private theorem Program.value_mapCoeff (φ : R →+* K) {s : ℕ} (p : Program R I s) (x : I → R) :
    (p.mapCoeff φ).value (fun i => φ (x i)) = fun j => φ (p.value x j) := by
  induction p with
  | nil => funext j; exact j.elim0
  | step p g ih =>
    have hw (w : I ⊕ _) : Sum.elim (fun i => φ (x i)) ((p.mapCoeff φ).value (fun i => φ (x i))) w =
        φ (Sum.elim x (p.value x) w) := by cases w <;> simp [ih]
    funext j
    refine Fin.cases ?_ (fun k => congrFun ih k) j
    change (g.mapCoeff φ).eval _ = φ (g.eval _)
    simp only [BinaryGate.mapCoeff, BinaryGate.eval, map_add, map_mul, hw]

theorem Circuit.eval_mapCoeff {s : ℕ} (p : Circuit R I O s) (φ : R →+* K)
    (x : I → R) (o : O) :
    (p.mapCoeff φ).eval (fun i => φ (x i)) o = φ (p.eval x o) := by
  simp only [eval, mapCoeff, Program.value_mapCoeff]
  cases p.output o with
  | zero => simp [Readout.mapCoeff, Readout.eval]
  | scaled c w => cases w <;> simp [Readout.mapCoeff, Readout.eval]

theorem Circuit.matrix_mapCoeff {s : ℕ} (p : Circuit R I O s) (φ : R →+* K) :
    (p.mapCoeff φ).matrix = p.matrix.map φ := by
  classical
  ext o i
  have he : (Pi.single i (1 : K) : I → K) = fun j => φ ((Pi.single i (1 : R) : I → R) j) := by
    funext j
    by_cases h : j = i <;> simp [h]
  change (p.mapCoeff φ).eval (Pi.single i 1) o = φ (p.eval (Pi.single i 1) o)
  rw [he, eval_mapCoeff]

end MapCoefficients

theorem IntegralConvolutionBound.fixedConvolutionBound {β C : ℝ} (h : IntegralConvolutionBound β C)
    (K : Type*) [Field K] : FixedConvolutionBound K β C := by
  intro n hn f
  obtain ⟨r, p, out, hp, hs⟩ := h n hn
  exact (Nat.cast_le (α := ℝ) |>.mpr ((complexity_le_iff ..).2
    (hp.realizable_truncMatrix (Int.castRingHom K) f))).trans hs

theorem IntegralShearBound.shearTensorBound {β C : ℝ} (h : IntegralShearBound β C)
    (K : Type*) [CommRing K] : ShearTensorBound K β C := by
  intro j
  obtain ⟨s, p, hp, hs⟩ := h j
  apply le_trans _ hs
  apply Nat.cast_le (α := ℝ) |>.mpr
  apply (complexity_le_iff ..).2
  refine ⟨s, le_rfl, p.mapCoeff (Int.castRingHom K), ?_⟩
  rw [Circuit.matrix_mapCoeff, hp]
  ext x y
  simp only [gridTensor, Matrix.map_apply, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  generalize x i = x₀
  generalize y i = y₀
  fin_cases x₀ <;> fin_cases y₀ <;> simp [unitShear]

/-- Both estimates specialize together, with constants independent of the field. -/
theorem uniformGridInputs_of_integral_bounds
    (h : ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ C > (0 : ℝ),
      IntegralConvolutionBound β C ∧ IntegralShearBound β C) : UniformGridInputs := by
  intro β hβ hβ'
  obtain ⟨C, hC, hc, hs⟩ := h β hβ hβ'
  exact ⟨C, hC, fun K _ => ⟨hc.fixedConvolutionBound K, hs.shearTensorBound K⟩⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ScalarDescent
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restriction of scalars and independent inputs

Expanding every coordinate of an extension-field matrix in a basis over the
ground field gives its base-field action on a block of inputs. If the final
matrix is defined over the ground field, these blocks separate into independent
copies of exactly the same transform.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

noncomputable section

variable {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
variable {D I J H : Type*} [Fintype D]

/-- Scalar restriction respects composition, so a product of layers may be
expanded one layer at a time. -/
theorem restrictMatrix_mul [Fintype J] (b : Module.Basis D K E)
    (A : Matrix H J E) (B : Matrix J I E) :
    restrictMatrix b (A * B) = restrictMatrix b A * restrictMatrix b B := by
  classical
  ext ⟨h, t⟩ ⟨i, s⟩
  simp only [restrictMatrix, Matrix.mul_apply, Finset.sum_mul, map_sum,
    Finsupp.finsetSum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]
  calc
    _ = (b.repr (A h j * ∑ d, b.repr (B j i * b s) d • b d)) t := by rw [b.sum_repr]
    _ = _ := by
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro d _
      ring

omit [Fintype D] in
/-- A base-field matrix acts independently on each of the packed inputs, as in
the descent identity of the grid theorem. -/
theorem restrictMatrix_algebraMap [DecidableEq D] (b : Module.Basis D K E) (M : Matrix J I K) :
    restrictMatrix b (M.map (algebraMap K E)) =
      fun j i ↦ if j.2 = i.2 then M j.1 i.1 else 0 := by
  ext ⟨j, d⟩ ⟨i, u⟩
  simp [restrictMatrix, ← Algebra.smul_def, Finsupp.single_apply, eq_comm]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_MonomialLayer
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monomial layers under restriction of scalars

Each monomial layer has one unit in each row and column. After a permutation
of the input coordinates, scalar restriction decomposes it into one
multiplication over the ground field for every row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators Kronecker

variable {E : Type*} [CommRing E] {I : Type} [Fintype I] [DecidableEq I]

/-- The permutation and nonzero row factors of a synchronized monomial layer. -/
theorem LayerMatrix.monomial_form {A : Matrix I I E} (hA : LayerMatrix .monomial A) :
    ∃ (p : Equiv.Perm I) (c : I → Eˣ), ∀ i j,
      A i j = if p i = j then (c i : E) else 0 := by
  generalize hk : LayerKind.monomial = k at hA
  induction hA with
  | id k =>
    refine ⟨Equiv.refl _, fun _ => 1, fun i j => ?_⟩
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | monomial e d => exact ⟨e, d, fun _ _ => rfl⟩
  | unitShear => contradiction
  | relabel e _ ih =>
    obtain ⟨p, c, h⟩ := ih hk
    refine ⟨(e.symm.trans p).trans e, fun i => c (e.symm i), fun i j => ?_⟩
    simp [Matrix.submatrix, h, ← e.eq_symm_apply]
  | tensor _ _ ihA ihB =>
    obtain ⟨p, c, ha⟩ := ihA hk
    obtain ⟨q, d, hb⟩ := ihB hk
    refine ⟨p.prodCongr q, fun i => c i.1 * d i.2, ?_⟩
    rintro ⟨i, k⟩ ⟨j, l⟩
    by_cases h : p i = j <;> by_cases g : q k = l <;>
      simp [Matrix.kroneckerMap_apply, ha, hb, h, g]
  | parallel _ _ ihA ihB =>
    obtain ⟨p, c, ha⟩ := ihA hk
    obtain ⟨q, d, hb⟩ := ihB hk
    refine ⟨p.sumCongr q, Sum.elim c d, ?_⟩
    rintro (i | i) (j | j) <;> simp [Matrix.fromBlocks, ha, hb]
  | grid _ ih =>
    choose p c h using fun i => ih i hk
    refine ⟨Equiv.piCongrRight p, fun x => ∏ i, c i (x i), fun x y => ?_⟩
    by_cases he : (Equiv.piCongrRight p) x = y
    · subst y
      simp [gridTensor, h]
    · obtain ⟨i, hi⟩ : ∃ i, p i (x i) ≠ y i := by
        contrapose! he
        exact funext he
      rw [ite_eq_right he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, hi])
  | blocks _ ih =>
    choose p c h using fun i => ih i hk
    refine ⟨Equiv.sigmaCongrRight p, fun x => c x.1 x.2, ?_⟩
    rintro ⟨k, i⟩ ⟨l, j⟩
    by_cases he : k = l
    · subst l
      simp [h, Equiv.sigmaCongrRight]
    · simp [Matrix.blockDiagonal'_apply', Equiv.sigmaCongrRight, Sigma.ext_iff, he]

section Restriction

variable {K D : Type*} [CommRing K] [Algebra K E] [Fintype D]

omit [Fintype I] [Fintype D] in
/-- After permuting its inputs, restriction of a monomial matrix consists of
independent blocks of multiplication by the row units. -/
theorem restrictMatrix_monomial {A : Matrix I I E} (b : Module.Basis D K E)
    (p : Equiv.Perm I) (c : I → Eˣ)
    (h : ∀ i j, A i j = if p i = j then (c i : E) else 0) :
    restrictMatrix b A =
      Matrix.reindex (Equiv.prodComm D I)
        ((Equiv.prodComm D I).trans (p.prodCongr (Equiv.refl D)))
        (Matrix.blockDiagonal fun i : I => (fun d u : D => b.repr ((c i : E) * b u) d)) := by
  ext ⟨i, d⟩ ⟨j, u⟩
  change b.repr (A i j * b u) d = if i = p.symm j then b.repr ((c i : E) * b u) d else 0
  by_cases hij : p i = j <;> simp [h, p.eq_symm_apply, hij]

/-- A monomial layer descends at the sum of the individual row multiplication
costs. Both the row indexing permutation and the units are returned. -/
theorem LayerMatrix.restrictMatrix_monomial_cost {A : Matrix I I E}
    (hA : LayerMatrix .monomial A) (b : Module.Basis D K E) (cost : Eˣ → ℕ)
    (hc : ∀ a : Eˣ, RealizableAtMost (fun d u : D => b.repr ((a : E) * b u) d) (cost a)) :
    ∃ (p : Equiv.Perm I) (c : I → Eˣ),
      (∀ i j, A i j = if p i = j then (c i : E) else 0) ∧
        RealizableAtMost (restrictMatrix b A) (∑ i, cost (c i)) := by
  obtain ⟨p, c, h⟩ := hA.monomial_form
  refine ⟨p, c, h, ?_⟩
  rw [restrictMatrix_monomial b p c h]
  exact (RealizableAtMost.blockDiagonal_family (fun i => hc (c i))).reindex _ _

/-- A uniform scalar multiplication cost bounds a descended monomial layer. -/
theorem LayerMatrix.restrictMatrix_monomial_uniform {A : Matrix I I E}
    (hA : LayerMatrix .monomial A) (b : Module.Basis D K E) {s : ℕ}
    (hc : ∀ a : Eˣ, RealizableAtMost (fun d u : D => b.repr ((a : E) * b u) d) s) :
    RealizableAtMost (restrictMatrix b A) (Fintype.card I * s) := by
  obtain ⟨_, _, _, h⟩ := hA.restrictMatrix_monomial_cost b (fun _ => s) hc
  simpa using h

end Restriction

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ShearDescent
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Base change for the shear layers of a grid word -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped Kronecker

variable {K E : Type*} [CommRing K] [CommRing E]

private lemma shearLayer_baseChange_aux (f : K →+* E)
    {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I E} {k : LayerKind}
    (h : LayerMatrix k A) (hk : k = .shear) :
    ∃ B : Matrix I I K, LayerMatrix .shear B ∧ B.map f = A := by
  classical
  induction h with
  | id =>
    refine ⟨1, .id _, ?_⟩
    ext i j
    simp [one_apply]
  | monomial => contradiction
  | unitShear =>
    refine ⟨unitShear K, .unitShear, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unitShear]
  | relabel e _ ih =>
    obtain ⟨B, hB, rfl⟩ := ih hk
    exact ⟨_, .relabel e hB, rfl⟩
  | tensor _ _ ih₁ ih₂ =>
    obtain ⟨B₁, h₁, rfl⟩ := ih₁ hk
    obtain ⟨B₂, h₂, rfl⟩ := ih₂ hk
    refine ⟨B₁ ⊗ₖ B₂, .tensor h₁ h₂, ?_⟩
    ext x y
    exact map_mul f _ _
  | parallel _ _ ih₁ ih₂ =>
    obtain ⟨B₁, h₁, rfl⟩ := ih₁ hk
    obtain ⟨B₂, h₂, rfl⟩ := ih₂ hk
    refine ⟨_, .parallel h₁ h₂, ?_⟩
    simp [Matrix.fromBlocks_map]
  | grid _ ih =>
    choose B hB hM using fun i => ih i hk
    refine ⟨_, .grid hB, ?_⟩
    ext x y
    simp [gridTensor, ← hM]
  | blocks _ ih =>
    choose B hB hM using fun i => ih i hk
    refine ⟨_, .blocks hB, ?_⟩
    rw [Matrix.blockDiagonal'_map B f (map_zero f)]
    exact congrArg Matrix.blockDiagonal' (funext hM)

/-- The same shear layer acts on every base coordinate. This applies to all
tensor products and disjoint blocks represented by a shear layer. -/
theorem shearLayer_baseChange (f : K →+* E)
    {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I E}
    (hA : LayerMatrix .shear A) :
    ∃ B : Matrix I I K, LayerMatrix .shear B ∧ B.map f = A :=
  shearLayer_baseChange_aux f hA rfl

/-- Restriction of scalars charges at most one base-layer circuit per basis
coordinate in each shear slot. -/
theorem realizable_restrict_shear [Algebra K E] {D : Type*} [Fintype D] [DecidableEq D]
    {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I E} (b : Module.Basis D K E)
    (hA : LayerMatrix .shear A) {s : ℕ}
    (hcost : ∀ B : Matrix I I K, LayerMatrix .shear B → RealizableAtMost B s) :
    RealizableAtMost (restrictMatrix b A) (Fintype.card D * s) := by
  obtain ⟨B, hB, rfl⟩ := shearLayer_baseChange (algebraMap K E) hA
  rw [restrictMatrix_algebraMap]
  exact (hcost B hB).blockDiagonal D

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ShearLayer
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A shear layer is a disjoint sum of cube transforms

Each block carries an independent set of Boolean coordinates. Parallel composition
takes the disjoint union of block labels. Tensoring chooses one block from each
factor and concatenates the Boolean coordinates of those blocks. These operations
give a single simultaneous row and column permutation for the entire layer.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix
open scoped Kronecker

variable {K : Type*} [CommSemiring K] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem shearLayer_decomposition {k : LayerKind} {A : Matrix I I K} (h : LayerMatrix k A) :
    k = .shear → Nonempty (CubeDecomposition A) := by
  induction h with
  | id k => exact fun _ => ⟨CubeDecomposition.one⟩
  | monomial e d => intro h; cases h
  | unitShear => exact fun _ => ⟨CubeDecomposition.elementary⟩
  | relabel e h ih => exact fun hk => ⟨(ih hk).some.relabel e⟩
  | tensor h₁ h₂ ih₁ ih₂ => exact fun hk => ⟨(ih₁ hk).some.tensor (ih₂ hk).some⟩
  | parallel h₁ h₂ ih₁ ih₂ => exact fun hk => ⟨(ih₁ hk).some.parallel (ih₂ hk).some⟩
  | grid h ih => exact fun hk => ⟨CubeDecomposition.grid fun i => (ih i hk).some⟩
  | blocks h ih => exact fun hk => ⟨CubeDecomposition.blocks fun i => (ih i hk).some⟩

/-- A shear layer is simultaneously row- and column-equivalent to a disjoint sum
of powers of the two-coordinate shear. The exponent may vary between blocks. -/
theorem shearLayer_normalForm {A : Matrix I I K} (hA : LayerMatrix .shear A) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (j : B → ℕ)
      (e : (Σ b, Fin (j b) → Fin 2) ≃ I),
      A.submatrix e e = Matrix.blockDiagonal' (fun b => gridTensor (fun _ : Fin (j b) => unitShear K)) := by
  classical
  let D := (shearLayer_decomposition hA rfl).some
  let j (b : D.B) := Fintype.card (D.Z b)
  let f (b : D.B) : D.Z b ≃ Fin (j b) := Fintype.equivFin _
  let g (p : Σ b, Fin (j b) → Fin 2) := D.point p.1 (p.2 ∘ f p.1)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨b,x⟩ ⟨c,y⟩ h
      have he : b = c :=
        (D.tag_point b _).symm.trans ((congrArg D.tag h).trans (D.tag_point c _))
      subst c
      apply congrArg (Sigma.mk b)
      funext k
      obtain ⟨z, rfl⟩ := (f b).surjective k
      exact congrFun (D.injective b h) z
    · intro i
      obtain ⟨x, hx⟩ := D.covers i
      refine ⟨⟨D.tag i, x ∘ (f _).symm⟩, ?_⟩
      simpa [g, Function.comp_def] using hx
  refine ⟨D.B, D.fb, inferInstance, j, Equiv.ofBijective g hg, ?_⟩
  ext ⟨b,x⟩ ⟨c,y⟩
  change A (D.point b (x ∘ f b)) (D.point c (y ∘ f c)) = _
  by_cases h : b = c
  · subst c
    rw [D.inside, Matrix.blockDiagonal'_apply_eq]
    exact (f b).prod_comp (fun k => unitShear K (x k) (y k))
  · exact (D.outside h _ _).trans (Matrix.blockDiagonal'_apply_ne _ _ _ h).symm

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ShearLayerCost
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary gate count of a shear layer

The cost of each Boolean cube is charged to its own coordinates. Every cube dimension
is at most the logarithm of the total coordinate count, so disjoint cubes obey the
same bound as one large cube.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset

variable {K : Type*} [CommSemiring K] {C β : ℝ}

/-- Sum the companion cube estimate over the disjoint blocks. The total count includes even the singleton blocks. -/
private theorem sum_cube_cost_le {B I : Type} [Fintype B] [Fintype I]
    (j : B → ℕ) (e : (Σ b, Fin (j b) → Fin 2) ≃ I)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) (hcube : ShearTensorBound K β C) :
    (∑ b, (complexity (gridTensor (fun _ : Fin (j b) => unitShear K)) : ℝ)) ≤
      C * (Fintype.card I : ℝ) * (1 + Real.logb 2 (Fintype.card I)) ^ β := by
  classical
  have htotal : ∑ b, 2 ^ j b = Fintype.card I := by
    simpa using Fintype.card_congr e
  have hmass : ∑ b, (2 : ℝ) ^ j b = Fintype.card I := by exact_mod_cast htotal
  have hwidth (b : B) : (j b : ℝ) ≤ Real.logb 2 (Fintype.card I) := by
    have hsize : 2 ^ j b ≤ Fintype.card I :=
      (Finset.single_le_sum (f := fun k => 2 ^ j k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b)).trans_eq htotal
    have hs : (2 : ℝ) ^ j b ≤ Fintype.card I := by exact_mod_cast hsize
    have hpow : 0 < (2 : ℝ) ^ j b := by positivity
    have hh := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) hpow hs
    simpa [Real.logb_pow] using hh
  calc
    _ ≤ ∑ b, C * (2 : ℝ) ^ j b * (1 + Real.logb 2 (Fintype.card I)) ^ β :=
      Finset.sum_le_sum fun b _ => (hcube (j b)).trans <|
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (add_le_add_right (hwidth b) 1) hβ) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hmass]

/-- A shear layer obeys the companion cube estimate at its total number of registers. -/
theorem shearLayer_complexity_le {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I K}
    (hA : LayerMatrix .shear A) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hcube : ShearTensorBound K β C) :
    (complexity A : ℝ) ≤ C * (Fintype.card I : ℝ) * (1 + Real.logb 2 (Fintype.card I)) ^ β := by
  obtain ⟨B, _, _, j, e, he⟩ := shearLayer_normalForm hA
  let U (b : B) := gridTensor (fun _ : Fin (j b) => unitShear K)
  have hb := RealizableAtMost.blockDiagonal' (fun b : B => realizableAtMost_complexity (U b))
  have hreindex : complexity (A.submatrix e e) = complexity A := complexity_reindex A e.symm e.symm
  have hnat : complexity A ≤ ∑ b, complexity (U b) := by
    rw [← hreindex, he]
    exact (complexity_le_iff ..).mpr hb
  exact (show (complexity A : ℝ) ≤ ∑ b, (complexity (U b) : ℝ) by exact_mod_cast hnat).trans
    (sum_cube_cost_le j e hC hβ hcube)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridStageCost
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cost of a pair of extension-field grid layers -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- A monomial layer charges fixed-scalar multiplication at each spatial
coordinate. A shear layer charges a ground-field layer at each basis
coordinate. The resulting bounds have the same dependence on both sizes. -/
theorem grid_stage_cost {K E : Type*} [Field K] [Field E] [Algebra K E]
    {I : Type} [Fintype I] [DecidableEq I] (b : PowerBasis K E)
    {β C t : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hC : 0 ≤ C)
    (hconv : FixedConvolutionBound K β C) (hshear : ShearTensorBound K β C)
    (hI : 0 < Fintype.card I) (he : Real.logb 2 b.dim ≤ t) (hsp : Real.logb 2 (Fintype.card I) ≤ t) :
    ∃ mc sc : ℕ,
      (∀ M : Matrix I I E, LayerMatrix .monomial M → RealizableAtMost (restrictMatrix b.basis M) mc) ∧
      (∀ S : Matrix I I E, LayerMatrix .shear S → RealizableAtMost (restrictMatrix b.basis S) sc) ∧
      ((mc + sc : ℕ) : ℝ) ≤ (7*C+1) * b.dim * Fintype.card I * (1+t)^β := by
  let n := Fintype.card I
  let q := (1+t)^β
  have hlog (i : ℕ) (hi : 0 < i) : 0 ≤ Real.logb 2 i :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hi)
  have hq : 0 ≤ q := Real.rpow_nonneg (by linarith [hlog b.dim b.dim_pos]) _
  have hpow (i : ℕ) (hi : 0 < i) (ht : Real.logb 2 i ≤ t) : (1+Real.logb 2 i)^β ≤ q :=
    Real.rpow_le_rpow (by linarith [hlog i hi]) (by linarith) hβ
  let m := (6*C+1) * b.dim * q
  let s := C * n * q
  have hm : 0 ≤ m := by dsimp [m] <;> positivity
  have hs : 0 ≤ s := by dsimp [s] <;> positivity
  refine ⟨n * ⌊m⌋₊, b.dim * ⌊s⌋₊, ?_, ?_, ?_⟩
  · intro M hM
    apply hM.restrictMatrix_monomial_uniform b.basis
    intro u
    apply (complexity_le_iff ..).mp
    apply Nat.le_floor
    exact (hconv.powerBasis_scalar hβ hβ' hC b u).trans
      (mul_le_mul_of_nonneg_left (hpow _ b.dim_pos he) (by positivity))
  · intro S hS
    have hcost (B : Matrix I I K) (hB : LayerMatrix .shear B) : RealizableAtMost B ⌊s⌋₊ := by
      apply (complexity_le_iff ..).mp
      apply Nat.le_floor
      exact (shearLayer_complexity_le hB hC hβ hshear).trans
        (mul_le_mul_of_nonneg_left (hpow _ hI hsp) (by positivity))
    simpa only [Fintype.card_fin] using realizable_restrict_shear b.basis hS hcost
  · push_cast
    calc
      _ ≤ (n : ℝ)*m + (b.dim : ℝ)*s := by
        exact add_le_add (mul_le_mul_of_nonneg_left (Nat.floor_le hm) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (Nat.floor_le hs) (Nat.cast_nonneg _))
      _ = _ := by dsimp [m,s,n,q] <;> ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OccupiedWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Words that restore occupied workspace

The lower-right identity block requires the workspace to be returned with its
original value on every input. Products can reuse the same workspace.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
variable {K : Type*} [CommSemiring K] {I J W : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]

theorem LayerWord.occupied {d : ℕ} {A : Matrix I I K} (h : LayerWord d A) :
    OccupiedWord W d A := layerWord_parallel h (layerWord_one _)

theorem OccupiedWord.mul {d e : ℕ} {A B : Matrix I I K}
    (hA : OccupiedWord W d A) (hB : OccupiedWord W e B) : OccupiedWord W (d+e) (A*B) := by
  simpa only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
    zero_add, add_zero] using layerWord_mul hA hB

theorem OccupiedWord.relabel {d : ℕ} {A : Matrix I I K} (h : OccupiedWord W d A) (e : I ≃ J) :
    OccupiedWord W d (A.submatrix e.symm e.symm) := by
  have h' := LayerWord.relabel h (e.sumCongr (Equiv.refl W))
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  ext (i | i) (j | j) <;> rfl

theorem OccupiedWord.assoc {d : ℕ} {A : Matrix I I K}
    (h : OccupiedWord W d (fromBlocks A 0 0 (1 : Matrix J J K))) :
    OccupiedWord (J ⊕ W) d A := by
  have h' := LayerWord.relabel h (Equiv.sumAssoc I J W)
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  rcases i with i | (j₁|w) <;> rcases j with k | (l|v) <;>
    simp [fromBlocks, Matrix.submatrix, Matrix.one_apply]

theorem occupiedWord_list_prod (l : List (Matrix I I K)) {d : ℕ}
    (h : ∀ A ∈ l, OccupiedWord W d A) : OccupiedWord W (l.length*d) l.prod := by
  induction l with
  | nil => simpa using (layerWord_one (K := K) (I := I) 0).occupied (W := W)
  | cons A l ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using (h A List.mem_cons_self).mul
      (ih (fun B hb ↦ h B (List.mem_cons_of_mem _ hb)))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Upper
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cost of descent for a geometric grid

An extension-field word is simulated on all coordinates of a basis. A
monomial slot requires multiplication by fixed extension scalars. A shear
slot acts independently on the base coordinates. When a word implements a
ground-field matrix, the resulting ground-field circuit realizes one copy
per basis coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

noncomputable section

variable {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
variable {D : Type*} [Fintype D] [DecidableEq D] {I : Type} [Fintype I] [DecidableEq I]

private theorem identity_free {A : Type*} [DecidableEq A] (K : Type*) [CommRing K] :
    RealizableAtMost (1 : Matrix A A K) 0 := by
  refine ⟨0, le_rfl, ⟨.nil, fun i => .scaled 1 (.inl i)⟩, ?_⟩
  ext i j
  simp [Circuit.matrix, Circuit.eval, Readout.eval, Matrix.one_apply, Pi.single_apply]

omit [Fintype D] [Fintype I] in
private theorem restrictMatrix_one (b : Module.Basis D K E) :
    restrictMatrix b (1 : Matrix I I E) = 1 := by
  classical
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases h : i = j
  · subst j
    simp [restrictMatrix, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  · simp [restrictMatrix, h]

/-- Two slots per stage give additive gate bounds when simulating an
extension word in base-field coordinates. -/
theorem realizable_restrictMatrix_of_word (b : Module.Basis D K E)
    {A : Matrix I I E} {d monCost shearCost : ℕ} (hw : LayerWord d A)
    (hmon : ∀ M : Matrix I I E, LayerMatrix .monomial M → RealizableAtMost (restrictMatrix b M) monCost)
    (hshear : ∀ S : Matrix I I E, LayerMatrix .shear S → RealizableAtMost (restrictMatrix b S) shearCost) :
    RealizableAtMost (restrictMatrix b A) (d * (monCost + shearCost)) := by
  induction d generalizing A with
  | zero =>
    obtain rfl : A = 1 := hw
    simpa only [restrictMatrix_one, Nat.zero_mul] using identity_free (A := I × D) K
  | succ d ih =>
    obtain ⟨M, S, P, hM, hS, hP, rfl⟩ := hw
    rw [restrictMatrix_mul, restrictMatrix_mul]
    simpa only [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      ((hshear S hS).mul (hmon M hM)).mul (ih hP)

/-- The circuit obtained by restricting the scalars of a word for a
ground-field transform implements independent copies on all basis coordinates. -/
theorem realizable_packed_of_word (b : Module.Basis D K E) (T : Matrix I I K)
    {d monCost shearCost : ℕ} (hw : LayerWord d (T.map (algebraMap K E)))
    (hmon : ∀ M : Matrix I I E, LayerMatrix .monomial M → RealizableAtMost (restrictMatrix b M) monCost)
    (hshear : ∀ S : Matrix I I E, LayerMatrix .shear S → RealizableAtMost (restrictMatrix b S) shearCost) :
    RealizableAtMost (Matrix.blockDiagonal (fun _ : D => T)) (d * (monCost + shearCost)) := by
  have h := realizable_restrictMatrix_of_word b hw hmon hshear
  rw [restrictMatrix_algebraMap] at h
  exact h

omit [DecidableEq I] in
/-- Repeat a packed circuit and restrict its last batch to the required number
of inputs. The cost counts every gate over the ground field. -/
theorem realizable_from_packed {R : Type*} [CommSemiring R] {J : Type*} (T : Matrix J I R) {s : ℕ}
    (hp : RealizableAtMost (Matrix.blockDiagonal (fun _ : D => T)) s)
    (hd : 0 < Fintype.card D) (h : ℕ) :
    RealizableAtMost (Matrix.blockDiagonal (fun _ : Fin h => T)) ((h ⌈/⌉ Fintype.card D) * s) := by
  classical
  let q := h ⌈/⌉ Fintype.card D
  have hcap : h ≤ Fintype.card D * q := (ceilDiv_le_iff_le_mul hd).mp le_rfl
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin h) (β := D × Fin q)
    (by simpa using hcap)
  have hbatch := (hp.blockDiagonal (Fin q)).submatrix (batchEmbedding J f) (batchEmbedding I f)
  rw [Fintype.card_fin] at hbatch
  convert hbatch using 1
  all_goals try with_reducible_and_instances rfl
  ext ⟨j,u⟩ ⟨i,v⟩
  change (if u = v then T j i else 0) =
    if (f u).2 = (f v).2 then (if (f u).1 = (f v).1 then T j i else 0) else 0
  by_cases huv : u = v
  · simp [huv]
  · have hf : f u ≠ f v := fun he => huv (f.injective he)
    by_cases h₂ : (f u).2 = (f v).2
    · have h₁ : (f u).1 ≠ (f v).1 := fun h₁ => hf (Prod.ext h₁ h₂)
      simp [huv, h₁, h₂]
    · simp [huv, h₂]

/-- The number of base arrays after padding a last, partial batch is at most
twice the number required, whenever the extension degree fits the capacity. -/
theorem paddedBatch_capacity (h e : ℕ) (he : e ≤ h) :
    (h ⌈/⌉ e) * e ≤ 2 * h := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  have := Nat.div_mul_le_self (h + e - 1) e
  omega

/-- The logarithmic number of layers is absorbed by the gap between the
single-layer exponent `β` and the target exponent `α`. This estimate is
uniform on all base sizes, including the smallest grids. -/
theorem absorb_grid_depth {t α β : ℝ} (ht : 0 ≤ t) (hβα : β < α) :
    (1 + Real.logb 2 (1+t)) * (1+t)^β ≤
      (1 + 1 / ((α - β) * Real.log 2)) * (1+t)^α := by
  have hpos : 0 < 1+t := by linarith
  have hg := sub_pos.mpr hβα
  have hpow : 1 ≤ (1+t)^(α-β) := Real.one_le_rpow (by linarith) hg.le
  have hlog := Real.log_le_rpow_div hpos.le hg
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf : Real.logb 2 (1+t) ≤ (1+t)^(α-β) / ((α-β) * Real.log 2) := by
    rw [Real.logb, ← div_div]
    exact div_le_div_of_nonneg_right hlog hlog2.le
  calc
    _ ≤ ((1+t)^(α-β) + (1+t)^(α-β) / ((α-β) * Real.log 2)) * (1+t)^β :=
      mul_le_mul_of_nonneg_right (add_le_add hpow hf) (Real.rpow_nonneg hpos.le _)
    _ = (1 + 1 / ((α-β) * Real.log 2)) * ((1+t)^(α-β) * (1+t)^β) := by ring
    _ = _ := by rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Quantitative field descent for one group of small axes. If a monomial/shear
stage on the extension can be simulated within the single-stage budget, a word
of logarithmic depth gives the advertised bound over the base field on all
complementary fibers. The bound is independent of the extension degree. -/
theorem grid_group_descent (b : Module.Basis D K E) (T : Matrix I I K) {h depth monCost shearCost : ℕ}
    (he : 0 < Fintype.card D) (hcap : Fintype.card D ≤ h)
    (hw : LayerWord depth (T.map (algebraMap K E)))
    (hmon : ∀ M : Matrix I I E, LayerMatrix .monomial M → RealizableAtMost (restrictMatrix b M) monCost)
    (hshear : ∀ S : Matrix I I E, LayerMatrix .shear S → RealizableAtMost (restrictMatrix b S) shearCost)
    {B C D₀ t α β : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D₀) (ht : 0 ≤ t)
    (hβα : β < α) (hd : (depth : ℝ) ≤ D₀ * (1 + Real.logb 2 (1+t)))
    (hstage : ((monCost + shearCost : ℕ) : ℝ) ≤ C * Fintype.card D * B * (1+t)^β) :
    (complexity (Matrix.blockDiagonal (fun _ : Fin h => T)) : ℝ) ≤
      (2 * C * D₀ * (1 + 1 / ((α-β) * Real.log 2))) * ((h : ℝ) * B) * (1+t)^α := by
  let q := h ⌈/⌉ Fintype.card D
  have hr := realizable_from_packed T (realizable_packed_of_word b T hw hmon hshear) he h
  have hcost := (complexity_le_iff _ _).2 hr
  have hpad : (q : ℝ) * (Fintype.card D : ℝ) ≤ 2 * h := by
    exact_mod_cast paddedBatch_capacity h (Fintype.card D) hcap
  have hlog : 0 ≤ Real.logb 2 (1+t) := Real.logb_nonneg (by norm_num) (by linarith)
  push_cast at hstage
  calc
    _ ≤ (q : ℝ) * ((depth : ℝ) * (monCost + (shearCost : ℝ))) := by exact_mod_cast hcost
    _ ≤ (q : ℝ) * ((D₀ * (1+Real.logb 2 (1+t))) * (C * Fintype.card D * B * (1+t)^β)) := by
      gcongr
    _ = ((q : ℝ) * Fintype.card D) * (C * D₀ * B) * ((1+Real.logb 2 (1+t)) * (1+t)^β) := by ring
    _ ≤ (2 * h) * (C * D₀ * B) * ((1 + 1 / ((α-β) * Real.log 2)) * (1+t)^α) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hpad (by positivity))
        (absorb_grid_depth ht hβα) (by positivity) (by positivity)
    _ = _ := by ring

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_UpperWorkspace
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the data registers after a packed occupied-word computation -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Discard the workspace coordinates in every batch. -/
theorem complexity_data_of_batches {K I W D : Type*} [Field K] [Fintype I] [Fintype W]
    [DecidableEq W] [Fintype D] [DecidableEq D] (T : Matrix I I K) :
    complexity (Matrix.blockDiagonal (fun _ : D => T)) ≤
      complexity (Matrix.blockDiagonal (fun _ : D => Matrix.fromBlocks T 0 0 (1 : Matrix W W K))) := by
  classical
  let f : I × D ↪ (I ⊕ W) × D := Function.Embedding.inl.prodMap (Function.Embedding.refl _)
  apply (complexity_le_iff ..).2
  convert (realizableAtMost_complexity _).submatrix f f using 1
  all_goals try with_reducible_and_instances rfl
  ext ⟨i,d⟩ ⟨j,u⟩
  change (if d = u then T i j else 0) = (if d = u then T i j else 0)
  rfl

theorem real_clog_two_le (N : ℕ) (hN : 1 ≤ N) :
    (Nat.clog 2 N : ℝ) ≤ Real.logb 2 N + 1 := by
  rw [← Real.natCeil_logb_natCast]
  exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast hN))).le

/-- The rounded logarithmic depth remains within a factor two after conversion
from natural to real exponents. -/
theorem clog_depth_le (t : ℕ) :
    (1 + Nat.clog 2 (1+t) : ℕ) ≤ 2 * (1 + Real.logb 2 (1 + (t : ℝ))) := by
  have h := real_clog_two_le (1+t) (by omega)
  push_cast at h ⊢
  have ht : 0 ≤ Real.logb 2 (1 + (t : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) t])
  linarith

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PaddingWords
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Words for additive padding and truncation

An embedding pairs each short-array register with its image in a longer array.
Constant scalar shears on the pairs implement signed padding and truncation.
All remaining registers keep their initial contents.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix

variable {K : Type*} [CommRing K] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

private theorem layerWord_partialPairs (e : I ↪ J) (u v : K) {d : ℕ}
    (h : LayerWord d (fromBlocks (1 : Matrix I I K) (diagonal fun _ => u)
        (diagonal fun _ => v) 1)) :
    LayerWord d (fromBlocks (1 : Matrix I I K)
      (u • (1 : Matrix J J K).submatrix e (Equiv.refl J))
      (v • (1 : Matrix J J K).submatrix (Equiv.refl J) e) 1) := by
  classical
  let C := {j : J // j ∉ Set.range e}
  let split : I ⊕ C ≃ J :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  let q : (I ⊕ I) ⊕ C ≃ I ⊕ J :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr split)
  have h₀ (i : I) : q (.inl (.inl i)) = .inl i := rfl
  have h₁ (i : I) : q (.inl (.inr i)) = .inr (e i) := rfl
  have h₂ (j : C) : q (.inr j) = .inr j.val := rfl
  have hv (i : I) (j : C) : e i ≠ j.val := fun eq => j.prop ⟨i, eq⟩
  convert (layerWord_parallel h (layerWord_one (K := K) (I := C) d)).relabel q using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  obtain ⟨i, rfl⟩ := q.surjective i
  obtain ⟨j, rfl⟩ := q.surjective j
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [h₀, h₁, h₂, Matrix.fromBlocks, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.submatrix, e.injective.eq_iff, hv, Ne.symm (hv _ _), Subtype.val_injective.eq_iff, smul_eq_mul,
      mul_ite]

/-- Signed padding needs only the word for a single scalar transvection. -/
theorem layerWord_add_padding_of_pair (e : I ↪ J) (c : K) {d : ℕ}
    (hc : LayerWord d (transvection (0 : Fin 2) 1 c)) :
    LayerWord d (fromBlocks (1 : Matrix I I K) 0
      (c • (1 : Matrix J J K).submatrix (Equiv.refl J) e) 1) := by
  have h := layerWord_diagShear_upper_of_pairs (fun _ : I => c) (fun _ => hc)
  have h' : LayerWord d (fromBlocks 1 0 (diagonal fun _ : I => c) 1) := by
    convert h.relabel (Equiv.sumComm I I) using 1
    all_goals try with_reducible_and_instances rfl
    ext (i | i) (j | j) <;> rfl
  simpa using layerWord_partialPairs e 0 c (by simpa using h')

/-- Signed truncation needs only the word for a single scalar transvection. -/
theorem layerWord_add_truncation_of_pair (e : I ↪ J) (c : K) {d : ℕ}
    (hc : LayerWord d (transvection (0 : Fin 2) 1 c)) :
    LayerWord d (fromBlocks (1 : Matrix J J K) 0
      (c • (1 : Matrix J J K).submatrix e (Equiv.refl J)) 1) := by
  have h := layerWord_diagShear_upper_of_pairs (fun _ : I => c) (fun _ => hc)
  have hp := layerWord_partialPairs e c 0 (by simpa using h)
  have hw := hp.relabel (Equiv.sumComm I J)
  simp only [zero_smul] at hw
  convert hw using 1
  all_goals try with_reducible_and_instances rfl
  ext (i | i) (j | j) <;> rfl

/-- Add the short array, scaled by `c`, into its image in the larger array. -/
theorem layerWord_add_padding {K : Type*} [Field K] (e : I ↪ J) (c : K) :
    LayerWord 3 (fromBlocks (1 : Matrix I I K) 0
      (c • (1 : Matrix J J K).submatrix (Equiv.refl J) e) 1) := by
  exact layerWord_add_padding_of_pair e c (layerWord_transvection (by decide) c)

/-- Add the selected entries of the longer array, scaled by `c`, into the shorter array. -/
theorem layerWord_add_truncation {K : Type*} [Field K] (e : I ↪ J) (c : K) :
    LayerWord 3 (fromBlocks (1 : Matrix J J K) 0
      (c • (1 : Matrix J J K).submatrix e (Equiv.refl J)) 1) := by
  exact layerWord_add_truncation_of_pair e c (layerWord_transvection (by decide) c)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ToeplitzAdditiveWord
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adding a Toeplitz product with occupied workspace

Signed padding and truncation surround a circulant addition. Each of the two
compositions restores its length-`b` intermediate array, so all workspace starts
with arbitrary contents and can be reused after the word.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [Field K] {a b D : ℕ} [NeZero b] {u : K}
  {W : Type} [Fintype W] [DecidableEq W]

/-- Given an occupied-workspace word for the length-`b` Fourier transform, any
side-`a` Toeplitz addition takes at most `8 * D + 34` layer pairs. -/
theorem additiveWord_toeplitz_of_fourier (hab : 2 * a ≤ b) (hu : IsPrimitiveRoot u b)
    (c : ℤ → K) (hF : OccupiedWord W D (geometricMatrix b u)) :
    AdditiveWord (Fin b ⊕ (Fin b ⊕ (W ⊕ W))) (8 * D + 34) (toeplitzOfOffsets a c) := by
  let e := Fin.castLEEmb (by omega : a ≤ b)
  let J := (1 : Matrix (Fin b) (Fin b) K).submatrix (Equiv.refl _) e
  let R := (1 : Matrix (Fin b) (Fin b) K).submatrix e (Equiv.refl _)
  obtain ⟨v, hv⟩ := toeplitz_eq_compressed_circulant hab c
  change toeplitzOfOffsets a c = R * circulant v * J at hv
  have hJ (s : K) : AdditiveWord (W ⊕ W) 3 (s • J) :=
    (layerWord_add_padding e s).occupied
  have hR (s : K) : AdditiveWord (W ⊕ W) 3 (s • R) :=
    (layerWord_add_truncation e s).occupied
  have hL : AdditiveWord (W ⊕ W) (2 * D + 4) (circulant v) := layerWord_circulantShear hu v hF
  have hnL : AdditiveWord (W ⊕ W) (2 * D + 4) (-circulant v) := by
    rw [← circulant_neg]
    exact layerWord_circulantShear hu (-v) hF
  rw [hv, show 8 * D + 34 = 2 * (2 * (3 + (2 * D + 4)) + 3) by omega]
  exact AdditiveWord.mul_three (by simpa using hJ 1) (by simpa using hJ (-1))
    hL hnL (by simpa using hR 1) (by simpa using hR (-1))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ToeplitzWorkspace
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Borrowed registers for triangular Toeplitz multiplication

The coefficient recursion implements the diagonal commutator. A product of
three additive shears and one signed interchange implements a simultaneous
Toeplitz map and inverse on two occupied arrays.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Ring
variable {K : Type*} [CommRing K]

/-- The truncated equation f(uX)=h(X)f(X), solved coefficient by coefficient. -/
theorem exists_scaling_series_of_units {a : ℕ} {u : K}
    (hu : ∀ i, 0 < i → i < a → IsUnit (u ^ i - 1))
    (h : PowerSeries K) (hh : h.constantCoeff = 1) :
    ∃ f : PowerSeries K, f.constantCoeff = 1 ∧
      ∀ i < a, u^i * PowerSeries.coeff i f = PowerSeries.coeff i (h*f) := by
  let f := PowerSeries.mk (scalingCoeff u h)
  have hf0 : f.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [f, scalingCoeff]
  refine ⟨f,hf0,?_⟩
  intro i hi
  rcases eq_or_ne i 0 with rfl | hne
  · simp [hf0, hh]
  have hunit := hu i (Nat.pos_of_ne_zero hne) hi
  rw [mul_comm h f, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hh, mul_one,
    f, PowerSeries.coeff_mk]
  rw [← Fin.sum_univ_eq_sum_range]
  have hs : scalingCoeff u h i =
      (∑ j : Fin i, scalingCoeff u h j.val * PowerSeries.coeff (i-j.val) h) * (u^i-1)⁻¹ʳ := by
    rw [scalingCoeff, ite_eq_right hne]
  have hc := congrArg (· * (u^i-1)) hs
  rw [Ring.inverse_mul_cancel_right _ _ hunit] at hc
  linear_combination hc

open ExactFourier.CoefficientTime

/-- Unit differences of powers give a commutator expression without division
outside the coefficient ring. The two Toeplitz factors are mutual inverses. -/
theorem toeplitz_commutator_units {a : ℕ} (u : Kˣ)
    (hu : ∀ i, 0 < i → i < a → IsUnit ((u : K)^i - 1))
    (h : PowerSeries K) (hh : h.constantCoeff = 1) :
    ∃ f : (PowerSeries K)ˣ, truncMatrix a h =
      scalingDiagonal a (u : K) * truncMatrix a (f : PowerSeries K) *
        scalingDiagonal a (↑u⁻¹ : K) * truncMatrix a (↑f⁻¹ : PowerSeries K) := by
  obtain ⟨f, hf, he⟩ := exists_scaling_series_of_units hu h hh
  obtain ⟨F, hF⟩ : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)
  subst f
  refine ⟨F, ?_⟩
  have hDS : scalingDiagonal a (u : K) * truncMatrix a (F : PowerSeries K) =
      truncMatrix a (h*(F : PowerSeries K)) * scalingDiagonal a (u : K) := by
    ext i j
    simp only [scalingDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, truncMatrix]
    split_ifs with hij
    · rw [← he (i.val-j.val) (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)]
      rw [show (u : K) ^ i.val = u ^ (i.val - j.val) * u ^ j.val by rw [← pow_add, Nat.sub_add_cancel hij]]
      ring
    · simp
  have hinv : scalingDiagonal a (u : K) * scalingDiagonal a (↑u⁻¹ : K) = 1 := by
    rw [scalingDiagonal, scalingDiagonal, Matrix.diagonal_mul_diagonal]
    simp [← mul_pow, ← Matrix.diagonal_one]
  rw [hDS, Matrix.mul_assoc (truncMatrix a _), hinv, Matrix.mul_one, ← truncMatrix_mul,
    mul_assoc, Units.mul_inv, mul_one]

/-- On two occupied arrays, three additive updates and a signed interchange
implement a simultaneous map and inverse. -/
theorem paired_toeplitz_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι K) (hST : S * T = 1) (hTS : T * S = 1) :
    Matrix.fromBlocks 1 S 0 1 * Matrix.fromBlocks 1 0 (-T) 1 *
        Matrix.fromBlocks 1 S 0 1 * Matrix.fromBlocks 0 (-1) 1 0 =
      Matrix.fromBlocks S 0 0 T := by
  simp [Matrix.fromBlocks_multiply, hST, hTS]

/-- Conjugating the paired maps acts on the first array and restores the second,
including when the second array starts with arbitrary contents. -/
theorem paired_commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D' S T : Matrix ι ι K) (hTS : T * S = 1) :
    Matrix.fromBlocks D 0 0 (1 : Matrix ι ι K) * Matrix.fromBlocks S 0 0 T *
        Matrix.fromBlocks D' 0 0 1 * Matrix.fromBlocks T 0 0 S =
      Matrix.fromBlocks (D * S * D' * T) 0 0 1 := by
  simp [Matrix.fromBlocks_multiply, hTS]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TriangularToeplitzWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From additive Toeplitz operations to triangular Toeplitz factors

The commutator returns the partner array and every temporary register. The
bound on the number of slot pairs is uniform in the matrix size and field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open Matrix ExactFourier.CoefficientTime

variable {K : Type*} [CommRing K] {W I : Type} [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I]

private theorem additiveWord_upper {d : ℕ} {S : Matrix I I K} (h : AdditiveWord W d S) :
    OccupiedWord W d (fromBlocks 1 S 0 1) := by
  have h' := OccupiedWord.relabel h (Equiv.sumComm I I)
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  ext (i|i) (j|j) <;> rfl

private theorem occupiedWord_pair {d : ℕ} {S T : Matrix I I K}
    (hST : S*T = 1) (hTS : T*S = 1) (hS : AdditiveWord W d S) (hT : AdditiveWord W d (-T)) :
    OccupiedWord W (3*d+1) (fromBlocks S 0 0 T) := by
  rw [← paired_toeplitz_factorization S T hST hTS, show 3*d+1 = d+d+d+1 by omega]
  exact (((additiveWord_upper hS).mul hT).mul (additiveWord_upper hS)).mul
    (LayerWord.occupied layerWord_signedSwap)

private theorem trunc_eq_toeplitz (a : ℕ) (f : PowerSeries K) :
    truncMatrix a f = toeplitzOfOffsets a (seriesOffsets f) := by
  ext i j
  by_cases hi : j.val ≤ i.val
  · have he : ((i.val : ℤ) - j.val).toNat = i.val - j.val := by omega
    simp [truncMatrix, toeplitzOfOffsets, seriesOffsets, hi, he]
  · simp [truncMatrix, toeplitzOfOffsets, seriesOffsets, hi]

/-- A unitriangular Toeplitz factor acts on one occupied array, restoring
its partner array and the workspace of the additive Toeplitz updates. -/
theorem lowerUnitToeplitz_word_of_units {a d : ℕ} (u : Kˣ)
    (hu : ∀ i, 0 < i → i < a → IsUnit ((u : K)^i - 1))
    (hadd : ∀ c : ℤ → K, AdditiveWord W d (toeplitzOfOffsets a c))
    {h : PowerSeries K} (hh : h.constantCoeff = 1) :
    OccupiedWord (Fin a ⊕ W) (6*d+4) (truncMatrix a h) := by
  obtain ⟨f, hc⟩ := toeplitz_commutator_units u hu h hh
  let S := truncMatrix a (f : PowerSeries K)
  let T := truncMatrix a (↑f⁻¹ : PowerSeries K)
  have hST : S*T=1 := by simp [S, T, ← truncMatrix_mul]
  have hTS : T*S=1 := by simp [S, T, ← truncMatrix_mul]
  have hpos (g : PowerSeries K) : AdditiveWord W d (truncMatrix a g) := by
    rw [trunc_eq_toeplitz]
    apply hadd
  have hneg (g : PowerSeries K) : AdditiveWord W d (-(truncMatrix a g)) := by
    rw [trunc_eq_toeplitz]
    exact hadd (fun k ↦ -seriesOffsets g k)
  have hB := occupiedWord_pair hST hTS (hpos _) (hneg _)
  have hB' := occupiedWord_pair hTS hST (hpos _) (hneg _)
  have hdi (v : Kˣ) : OccupiedWord W 1
      (fromBlocks (scalingDiagonal a (v : K)) 0 0 (1 : Matrix (Fin a) (Fin a) K)) :=
    (layerWord_parallel (layerWord_of_layer (layerMatrix_diagonal_units
      (fun i : Fin a ↦ v.isUnit.pow i.val))) (layerWord_one (I := Fin a) (K := K) 1)).occupied
  let D := scalingDiagonal a (u : K)
  let D' := scalingDiagonal a (↑u⁻¹ : K)
  have hword : OccupiedWord W (1+(3*d+1)+1+(3*d+1))
      (fromBlocks D 0 0 (1 : Matrix (Fin a) (Fin a) K) * fromBlocks S 0 0 T *
       fromBlocks D' 0 0 1 * fromBlocks T 0 0 S) :=
    (((hdi u).mul hB).mul (hdi u⁻¹)).mul hB'
  rw [paired_commutator D D' S T hTS, show 1+(3*d+1)+1+(3*d+1) = 6*d+4 by omega] at hword
  rw [hc]
  exact OccupiedWord.assoc hword

private theorem lowerToeplitz_word {K : Type*} [Field K] {a b d : ℕ} (ha : 0 < a) (hab : a ≤ b) {u : K}
    (hu : IsPrimitiveRoot u b) (hadd : ∀ c : ℤ → K, AdditiveWord W d (toeplitzOfOffsets a c))
    {f : PowerSeries K} (hf : f.constantCoeff ≠ 0) :
    OccupiedWord (Fin a ⊕ W) (6*d+5) (truncMatrix a f) := by
  let g := PowerSeries.C (f.constantCoeff)⁻¹ * f
  have hg : g.constantCoeff = 1 := by simp [g, hf]
  have h := lowerUnitToeplitz_word_of_units (hu.isUnit (ha.trans_le hab).ne').unit
    (fun i hi hi' => by
      simpa only [IsUnit.unit_spec] using isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (hu.pow_ne_one_of_pos_of_lt hi.ne' (hi'.trans_le hab)))) hadd hg
  have hd : LayerWord 1 (diagonal (fun _ : Fin a ↦ f.constantCoeff)) :=
    layerWord_of_layer (layerMatrix_diagonal (fun _ ↦ hf))
  have heq : truncMatrix a f = diagonal (fun _ : Fin a ↦ f.constantCoeff) * truncMatrix a g := by
    ext i j
    rw [diagonal_mul]
    by_cases hij : j.val ≤ i.val <;> simp [truncMatrix, g, hij, PowerSeries.coeff_C_mul, hf]
  rw [heq, show 6*d+5 = 1+(6*d+4) by omega]
  exact hd.occupied.mul h

/-- Diagonals and lower or upper triangular Toeplitz factors all have depth
at most `6d+5` when an additive Toeplitz update has depth `d`. -/
theorem gridFactor_word_of_additive {K : Type*} [Field K] {a b d : ℕ} (ha : 0 < a) (hab : a ≤ b) {u : K}
    (hu : IsPrimitiveRoot u b) (hadd : ∀ c : ℤ → K, AdditiveWord W d (toeplitzOfOffsets a c))
    {A : Matrix (Fin a) (Fin a) K} (hA : IsGridDiagonalOrToeplitz A) :
    OccupiedWord (Fin a ⊕ W) (6*d+5) A := by
  cases hA with
  | diagonal v hv =>
    exact LayerWord.pad (by omega) ((layerWord_of_layer (layerMatrix_diagonal hv)).occupied)
  | lower f hf => exact lowerToeplitz_word ha hab hu hadd hf
  | upper f hf =>
    have he : (truncMatrix a f)ᵀ = (truncMatrix a f).submatrix
        (Fin.revPerm (n := a)).symm (Fin.revPerm (n := a)).symm := by
      ext i j
      change (if i.val ≤ j.val then PowerSeries.coeff (j.val-i.val) f else 0) =
        (if a-(j.val+1) ≤ a-(i.val+1) then PowerSeries.coeff (a-(i.val+1)-(a-(j.val+1))) f else 0)
      have hi := i.isLt
      have hj := j.isLt
      have h₁ : a - (i.val + 1) + (i.val + 1) = a := Nat.sub_add_cancel (by omega)
      have h₂ : a - (j.val + 1) + (j.val + 1) = a := Nat.sub_add_cancel (by omega)
      by_cases hij : i.val ≤ j.val
      · rw [ite_eq_left hij, ite_eq_left (by omega : a-(j.val+1) ≤ a-(i.val+1))]
        rw [show a-(i.val+1)-(a-(j.val+1)) = j.val-i.val by omega]
      · rw [ite_eq_right hij, ite_eq_right (by omega : ¬ a-(j.val+1) ≤ a-(i.val+1))]
    rw [he]
    exact OccupiedWord.relabel (lowerToeplitz_word ha hab hu hadd hf) Fin.revPerm

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridFactorWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometric-grid and triangular Toeplitz words with occupied workspace

This is the one-factor lemma `up:toeplitz`. The data, partner array, two
cyclic convolution arrays, and both Fourier workspaces have an explicit
linear bound on the total register count.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [Field K] {W : Type} [Fintype W] [DecidableEq W]
  {a b D : ℕ} {u : K}

/-- The single-factor word has depth linear in that of the auxiliary Fourier
transform and restores all five auxiliary arrays. -/
theorem gridFactor_word_of_fourier (ha : 0 < a) (hab : 2 * a ≤ b) (hu : IsPrimitiveRoot u b)
    (hF : OccupiedWord W D (geometricMatrix b u)) {A : Matrix (Fin a) (Fin a) K}
    (hA : GridFactor A) :
    OccupiedWord (Fin a ⊕ (Fin b ⊕ (Fin b ⊕ (W ⊕ W)))) (336*D+1463) A := by
  let : NeZero b := ⟨by omega⟩
  have hadd (c : ℤ → K) := additiveWord_toeplitz_of_fourier hab hu c hF
  obtain ⟨l, hl, hfac, rfl⟩ := hA.factor_list
  have h := occupiedWord_list_prod l (fun B hB ↦ gridFactor_word_of_additive ha (by omega)
    hu hadd (hfac B hB))
  apply LayerWord.pad _ h
  calc
    _ ≤ 7 * (6 * (8*D+34) + 5) := Nat.mul_le_mul_right _ hl
    _ = _ := by ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingGroup_WorkingAxisWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The second application of the occupied-workspace Toeplitz word

A working-length Fourier transform uses at most fourteen registers per data
coordinate. The word for one original axis therefore fits in one hundred
and seventy registers per coordinate, uniformly in the side length.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace WorkingGroup

variable {K E : Type*} [Field K] [Field E] {ι : Type*}
  {a : ι → ℕ} {t d : ℕ} (w : WorkingGroup K a t)

/-- Convert the working-length Fourier word into the requested axis factor. -/
theorem axis_word_of_length_word (i : ι) {u : E} (hu : IsPrimitiveRoot u (w.length i))
    (hF : OccupiedWord (Fin (13*w.length i)) d (geometricMatrix (w.length i) u))
    {A : Matrix (Fin (a i)) (Fin (a i)) E} (hA : GridFactor A) :
    OccupiedWord (Fin (169*a i)) (336*d+1463) A := by
  have hlo : 2*a i ≤ w.length i := (w.axes i).lower
  have hhi : w.length i < 6*a i := (w.axes i).upper
  have h := gridFactor_word_of_fourier (by omega : 0 < a i) hlo hu hF hA
  apply LayerWord.enlargeWorkspace h
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

end WorkingGroup

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FewFibers
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parallel axis calls on a common occupied workspace

Each fiber receives its own share of the workspace during an axis call.
The workspace is restored at the end of the call and reused on the next axis.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped Kronecker

variable {K : Type*} [CommSemiring K] {I W J V : Type}
  [Fintype I] [Fintype W] [Fintype J] [Fintype V]
  [DecidableEq I] [DecidableEq W] [DecidableEq J] [DecidableEq V]

/-- Apply one copy of the word on each fiber and enlarge the union of the
individual workspaces to any common workspace that can accommodate it. -/
theorem LayerWord.parallelOccupiedCopies {d : ℕ} {A : Matrix I I K}
    (h : LayerWord d (fromBlocks A 0 0 (1 : Matrix W W K)))
    (hV : Fintype.card (W × J) ≤ Fintype.card V) :
    LayerWord d (fromBlocks (blockDiagonal fun _ : J => A) 0 0 (1 : Matrix V V K)) := by
  apply LayerWord.enlargeWorkspace (W := W × J) _ hV
  have hc := (layerWord_tensor h (layerWord_one (I := J) d)).relabel
    (Equiv.sumProdDistrib I W J)
  convert hc using 1
  all_goals try with_reducible_and_instances rfl
  ext x y
  rcases x with ⟨i, j⟩ | ⟨w, j⟩ <;> rcases y with ⟨l, t⟩ | ⟨v, t⟩ <;>
    by_cases hj : j = t <;>
    simp [hj, Matrix.submatrix, Matrix.fromBlocks, Matrix.blockDiagonal_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P U : ι → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

/-- A single extra array of at most a constant multiple of the grid suffices
to process the axes in succession, at the cost of one word per axis. -/
theorem layerWord_grid_few {d c : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (hw : ∀ i, Fintype.card (U i) ≤ Fintype.card (P i) * (c - 1))
    (hV : Fintype.card (∀ i, P i) * (c - 1) ≤ Fintype.card V)
    (h : ∀ i, LayerWord d (fromBlocks (A i) 0 0 (1 : Matrix (U i) (U i) K))) :
    LayerWord (Fintype.card ι * d) (fromBlocks (gridTensor A) 0 0 (1 : Matrix V V K)) := by
  apply layerWord_grid_traverse_workspace
  intro i
  rw [axisMatrix_eq_blockDiagonal]
  apply OccupiedWord.relabel (e := (Equiv.piSplitAt i P).symm)
  apply (h i).parallelOccupiedCopies
  refine le_trans ?_ hV
  rw [Fintype.card_congr (Equiv.piSplitAt i P), Fintype.card_prod, Fintype.card_prod]
  calc
    _ ≤ (Fintype.card (P i) * (c - 1)) * _ := Nat.mul_le_mul_right _ (hw i)
    _ = _ := by ac_rfl

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FiberGrouping
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping the axes of a large tensor product

Partition the axes into groups of comparable size. A tensor product of the
group words has the same depth as any one group, after padding.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators

variable {K : Type*} [CommSemiring K] {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

/-- Tensor words for the groups of any partition of the axes. -/
theorem layerWord_grid_regroup {B : Type} [Fintype B] [DecidableEq B]
    {F : B → Type} [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    (e : (Σ j, F j) ≃ ι) {d : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (h : ∀ j, LayerWord d (gridTensor fun u : F j => A (e ⟨j, u⟩))) :
    LayerWord d (gridTensor A) := by
  let rearrange := (Equiv.piCongrLeft P e).symm.trans
    (Equiv.piCurry fun j (u : F j) => P (e ⟨j, u⟩))
  have hword := (layerWord_grid h).relabel rearrange.symm
  convert hword using 1
  all_goals try with_reducible_and_instances rfl
  ext x y
  change (∏ i, A i (x i) (y i)) =
    ∏ j, ∏ u : F j, A (e ⟨j, u⟩) (x (e ⟨j, u⟩)) (y (e ⟨j, u⟩))
  rw [← e.prod_comp fun i => A i (x i) (y i)]
  exact Fintype.prod_sigma _

/-- When there are at least `k` axes, partitioning the axes keeps the tensor
depth independent of their total number and restores all borrowed registers. -/
theorem layerWord_grid_many {W : ι → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {d c k : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (hk : 0 < k) (hki : k ≤ Fintype.card ι) (hc : 0 < c) (hck : c ≤ 2 ^ (k - 1))
    (ha : ∀ i, 2 ≤ Fintype.card (P i))
    (hw : ∀ i, Fintype.card (W i) ≤ Fintype.card (P i) * (c - 1))
    (h : ∀ i, LayerWord d (Matrix.fromBlocks (A i) 0 0 (1 : Matrix (W i) (W i) K))) :
    LayerWord ((2 * k - 1) * ((2 * c - 1) * d)) (gridTensor A) := by
  obtain ⟨b, size, hs, ⟨e⟩⟩ := exists_fiber_partition ι hk hki
  apply layerWord_grid_regroup e.symm
  intro j
  let idx (u : Fin (size j)) := e.symm ⟨j, u⟩
  apply layerWord_grid_block (W := fun u => W (idx u)) hc hck
  · simpa using (hs j).1
  · rw [Fintype.card_fin]
    have := (hs j).2
    omega
  · exact fun u => ha (idx u)
  · exact fun u => hw (idx u)
  · exact fun u => h (idx u)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FiberSynchronization
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The occupied-fibers synchronization lemma

A constant-factor workspace overhead for each individual axis suffices for
the entire tensor product, with a depth multiplier depending only on that
overhead. Discarding spare registers is unnecessary because the algorithm
restores their arbitrarily prescribed values.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators

variable {K : Type*} [CommSemiring K] {ι : Type} [Fintype ι] [DecidableEq ι] {P W : ι → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]

/-- Lemma `up:fibers` with an explicit constant: each input word restores its
workspace, and the tensor word restores a workspace of at most `(c-1)*B`
registers for data volume `B`. Its number of slot pairs is `fiberDepthFactor c * d`. -/
theorem occupiedWord_gridTensor {c d : ℕ} {A : ∀ i, Matrix (P i) (P i) K} (hc : 0 < c)
    (ha : ∀ i, 2 ≤ Fintype.card (P i))
    (hw : ∀ i, Fintype.card (W i) ≤ Fintype.card (P i) * (c - 1))
    (h : ∀ i, OccupiedWord (W i) d (A i)) :
    OccupiedWord (Fin (Fintype.card (∀ i, P i) * (c-1))) (fiberDepthFactor c * d) (gridTensor A) := by
  let k := Nat.clog 2 c + 1
  have hk : 0 < k := Nat.succ_pos _
  by_cases hr : k ≤ Fintype.card ι
  · have hck : c ≤ 2 ^ (k-1) := by simpa [k] using Nat.le_pow_clog (by decide : 1 < 2) c
    simpa only [fiberDepthFactor, k, Nat.mul_assoc] using
      (layerWord_grid_many hk hr hc hck ha hw h).occupied
        (W := Fin (Fintype.card (∀ i, P i) * (c-1)))
  · have hV' := layerWord_grid_few (V := Fin (Fintype.card (∀ i, P i) * (c-1)))
        hw (by simp) h
    apply LayerWord.pad (hA := hV')
    apply Nat.mul_le_mul_right
    change Fintype.card ι ≤ (2 * k - 1) * (2 * c - 1)
    calc
      Fintype.card ι ≤ 2*k-1 := by omega
      _ ≤ (2*k-1) * (2*c-1) := Nat.le_mul_of_pos_right _ (by omega)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GoodGrid
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Good's prime-factor factorization on a finite grid

Pairwise coprime cyclic lengths admit simultaneous CRT indexing. In these indices the
Fourier matrix is the grid tensor at the primitive factor roots. A common layer-word
depth for all factors therefore suffices for the full transform.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Finset
open scoped Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

variable {K : Type*} [Field K] {q : K}

/-- After CRT indexing, a Fourier matrix of product order is a single grid tensor. -/
theorem good_fourier_grid (hn : ∀ i, 0 < n i) (hc : Pairwise (Nat.Coprime on n))
    (hq : IsPrimitiveRoot q (∏ i, n i)) :
    ∃ w : ι → K, (∀ i, IsPrimitiveRoot (w i) (n i)) ∧ geometricMatrix (∏ i, n i) q =
      (gridTensor (fun i => geometricMatrix (n i) (w i))).submatrix
        (goodGridCRT hn hc) (goodGridCRT hn hc) := by
  let e (i : ι) := Nat.chineseRemainderOfFinset (fun j => if i = j then 1 else 0) n
    univ (fun j _ => (hn j).ne') (hc.set_pairwise _)
  have he (i j : ι) : (e i).val ≡ (if i = j then 1 else 0) [MOD n j] :=
    (e i).property j (mem_univ _)
  refine ⟨fun i => q ^ (e i).val, ?_, ?_⟩
  · intro i
    constructor
    · rw [← pow_mul, hq.pow_eq_one_iff_dvd, ← Nat.modEq_zero_iff_dvd]
      apply modEq_gridProduct hc
      intro j
      by_cases hij : i = j
      · subst j
        exact (dvd_mul_left _ _).modEq_zero_nat
      · simpa [hij] using (he i j).mul_right (n i)
    · intro k hk
      rw [← pow_mul, hq.pow_eq_one_iff_dvd] at hk
      have hk' := ((dvd_prod_of_mem n (mem_univ i)).trans hk).modEq_zero_nat
      apply Nat.modEq_zero_iff_dvd.mp
      simpa using ((he i i).mul_right k).symm.trans hk'
  · ext x y
    simp only [Matrix.submatrix_apply, gridTensor, geometricMatrix_apply, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    apply pow_eq_pow_of_modEq _ hq.pow_eq_one
    apply modEq_gridProduct hc
    intro j
    let p (i : ι) := (x.val % n i) * (y.val % n i)
    change x.val * y.val ≡ ∑ i, (e i).val * p i [MOD n j]
    have hsum : (∑ i, (e i).val * p i) ≡ ∑ i, (if i = j then 1 else 0) * p i [MOD n j] :=
      Nat.ModEq.sum fun i _ => (he i j).mul_right (p i)
    exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).symm.trans
      (by simpa [ite_mul, p] using hsum.symm)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingLengthWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier words on products of coprime working factors

Good's CRT factorization equips the factors with primitive roots of the
individual orders. The synchronized tensor construction combines their
occupied words using workspace proportional to the full transform length.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators Function

/-- An occupied word for a cyclic transform of pairwise coprime factor lengths. -/
theorem occupiedWord_geometricMatrix_goodGrid {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {K : Type*} [Field K] {q : K} {c d : ℕ} (hc : 0 < c)
    (hn : ∀ i, 2 ≤ n i) (hcop : Pairwise (Nat.Coprime on n))
    (hq : IsPrimitiveRoot q (∏ i, n i))
    (hsmall : ∀ i (z : K), IsPrimitiveRoot z (n i) →
      OccupiedWord (Fin ((c-1) * n i)) d (geometricMatrix (n i) z)) :
    OccupiedWord (Fin ((c-1) * (∏ i, n i))) (fiberDepthFactor c * d)
      (geometricMatrix (∏ i, n i) q) := by
  have hn' (i : ι) : 0 < n i := (by decide : 0 < 2).trans_le (hn i)
  obtain ⟨w, hw, he⟩ := good_fourier_grid hn' hcop hq
  rw [he]
  apply OccupiedWord.relabel (e := (goodGridCRT hn' hcop).symm)
  have ht := occupiedWord_gridTensor hc (P := fun i => Fin (n i))
    (fun i => by simpa using hn i) (W := fun i => Fin ((c-1) * n i))
    (fun i => by simp [Nat.mul_comm]) (fun i => hsmall i _ (hw i))
  have hcard := (Fintype.card_congr (goodGridCRT hn' hcop)).symm
  simp only [Fintype.card_fin] at hcard
  rw [hcard, Nat.mul_comm _ (c-1)] at ht
  exact ht

/-- The long transform for one axis of a working group, built from its short
factor transforms over any field carrying the required roots. -/
theorem WorkingGroup.length_fourier_word {K E : Type*} [Field K] [Field E]
    {ι : Type*} [Fintype ι] {a : ι → ℕ} {t d : ℕ} (w : WorkingGroup K a t) (i : ι)
    {q : E} (hq : IsPrimitiveRoot q (w.length i))
    (hshort : ∀ m ∈ (w.axes i).factors, ∀ z : E, IsPrimitiveRoot z m →
      OccupiedWord (Fin (13 * m)) d (geometricMatrix m z)) :
    OccupiedWord (Fin (13 * w.length i)) (fiberDepthFactor 14 * d)
      (geometricMatrix (w.length i) q) := by
  let F := (w.axes i).factors
  have hlen : (∏ f : F, f.val) = w.length i := Finset.prod_coe_sort F id
  rw [← hlen] at hq ⊢
  apply occupiedWord_geometricMatrix_goodGrid (c := 14) (n := fun f : F => f.val) (by decide)
    (fun f => (w.axes i).factor_ge f.val f.property) _ hq
  · exact fun f z hz => hshort f.val f.property z hz
  · intro f g hfg
    exact (w.axes i).pairwise f.property g.property (fun he => hfg (Subtype.ext he))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_RadixFourier
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mixed-radix Fourier factorization

A Cooley–Tukey stage applies the smaller transforms on the two digit axes, with a
diagonal twiddle between the stages. The input packs the first digit at the low end,
and the output packs the second digit at the low end.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Kronecker

private theorem radixPhase {K : Type*} [Monoid K] {q : K} {a b : ℕ}
    (h : q ^ (a * b) = 1) (u v w z : ℕ) :
    q ^ ((v + b * u) * (w + a * z)) =
      (q ^ b) ^ (u * w) * q ^ (v * w) * (q ^ a) ^ (v * z) := by
  rw [show (v + b * u) * (w + a * z) =
    (b * (u * w) + v * w + a * (v * z)) + (a * b) * (u * z) by ring,
    pow_add, pow_mul q (a * b), h, one_pow, mul_one, pow_add, pow_add,
    pow_mul q b, pow_mul q a]

/-- One Cooley–Tukey stage, including both digit permutations and the twiddle diagonal. -/
theorem geometricMatrix_radix {K : Type*} [CommRing K] (a b : ℕ) (q : K)
    (h : q ^ (a * b) = 1) :
    (geometricMatrix (a * b) q).submatrix finProdFinEquiv (radixInputIndex a b) =
      (geometricMatrix a (q ^ b) ⊗ₖ (1 : Matrix (Fin b) (Fin b) K)) *
      Matrix.diagonal (fun i : Fin a × Fin b => q ^ (i.1.val * i.2.val)) *
      ((1 : Matrix (Fin a) (Fin a) K) ⊗ₖ geometricMatrix b (q ^ a)) := by
  ext ⟨u, v⟩ ⟨w, z⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_diagonal, Matrix.kronecker_apply, Matrix.one_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, one_mul, mul_one]
  simp only [Matrix.submatrix_apply, geometricMatrix_apply]
  change q ^ ((v.val + b * u.val) * (w.val + a * z.val)) = _
  simpa [Nat.mul_comm w.val v.val] using radixPhase h u.val v.val w.val z.val

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_RadixWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Layer words for radix-power Fourier transforms

Each Cooley–Tukey stage adds the small transform, one diagonal twiddle and one
permutation for its independent input and output digit orderings.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped Kronecker

variable {K : Type*} [CommRing K] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- Independent row and column relabelings cost one extra permutation. -/
theorem LayerWord.submatrixEquivs {d : ℕ} {A : Matrix I I K} (hA : LayerWord d A)
    (e f : J ≃ I) : LayerWord (d + 1) (A.submatrix e f) := by
  let P : Matrix J J K := fun i j => if (e.trans f.symm) i = j then 1 else 0
  have hP : LayerMatrix .monomial P := LayerMatrix.monomial (e.trans f.symm) (fun _ => 1)
  have heq : A.submatrix e f = P * A.submatrix f f := by
    ext i j
    rw [Matrix.mul_apply]
    change A (e i) (f j) = ∑ t, (if f.symm (e i) = t then (1 : K) else 0) * A (f t) (f j)
    simp [ite_mul]
  rw [heq, Nat.add_comm d 1]
  exact layerWord_mul (layerWord_of_layer hP) (hA.relabel f.symm)

/-- Sampling every `b`th node preserves separation by units. -/
private theorem separated_pow {a b : ℕ} {q : K} (hb : 0 < b)
    (hsep : Pairwise fun i j : Fin (a*b) => IsUnit (q^i.val - q^j.val)) :
    Pairwise fun i j : Fin a => IsUnit ((q^b)^i.val - (q^b)^j.val) := by
  intro i j hij
  let f (t : Fin a) : Fin (a*b) := ⟨t.val*b, Nat.mul_lt_mul_of_pos_right t.isLt hb⟩
  have hne : f i ≠ f j := by
    intro he
    exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_right hb (congrArg Fin.val he)))
  simpa only [f, ← pow_mul, Nat.mul_comm b] using hsep hne

/-- Cooley–Tukey recursion with unit twiddles and distinct nodes modulo every
maximal ideal. Each stage contributes one twiddle and one digit permutation. -/
theorem layerWord_geometricMatrix_radixPow_of_separated {r C : ℕ} (hr : 0 < r)
    (hsmall : ∀ q : K, q^r = 1 →
      (Pairwise fun i j : Fin r => IsUnit (q^i.val - q^j.val)) →
      LayerWord C (geometricMatrix r q))
    (j : ℕ) {q : K} (hq : q^(r^j) = 1)
    (hs : Pairwise fun i k : Fin (r^j) => IsUnit (q^i.val - q^k.val)) :
    LayerWord ((C + 2) * j) (geometricMatrix (r ^ j) q) := by
  induction j generalizing q with
  | zero =>
    simp only [Nat.mul_zero]
    change geometricMatrix 1 q = 1
    ext i j
    fin_cases i
    fin_cases j
    simp
  | succ j ih =>
    rw [pow_succ] at hq hs ⊢
    have hpos := Nat.mul_pos (pow_pos hr j) hr
    have h₁ := ih (q := q^r) (by rwa [← pow_mul, Nat.mul_comm]) (separated_pow hr hs)
    have hs' : Pairwise fun i k : Fin (r*(r^j)) => IsUnit (q^i.val - q^k.val) := by
      rwa [Nat.mul_comm r]
    have h₂ := hsmall (q^(r^j)) (by rwa [← pow_mul]) (separated_pow (pow_pos hr j) hs')
    have hleft := layerWord_tensor h₁ (layerWord_one (K := K) (I := Fin r) _)
    have hright := layerWord_tensor (layerWord_one (K := K) (I := Fin (r ^ j)) _) h₂
    have htwiddle : LayerWord 1
        (diagonal (fun i : Fin (r ^ j) × Fin r => q ^ (i.1.val * i.2.val))) :=
      layerWord_of_layer (layerMatrix_diagonal_units fun _ => (IsUnit.of_pow_eq_one hq hpos.ne').pow _)
    have h := layerWord_mul (layerWord_mul hleft htwiddle) hright
    rw [← geometricMatrix_radix _ _ q hq] at h
    have hout := h.submatrixEquivs finProdFinEquiv.symm (radixInputIndex _ _).symm
    rw [show (C + 2) * (j + 1) = (C + 2) * j + 1 + C + 1 by ring]
    simpa using hout

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_RadixButterfly
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two radix butterflies

The Fourier transforms on two and three coordinates factor into, respectively, two
and six transvections around an explicit diagonal. The identities even hold for
geometric evaluation at an arbitrary element of a commutative ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*}

section Ring

variable [CommRing K]

theorem geometricMatrix_two_transvections (q : K) :
    geometricMatrix 2 q =
      transvection 1 0 1 * diagonal (radixTwoDiagonal q) * transvection 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [geometricMatrix_apply, radixTwoDiagonal, Matrix.diagonal_apply] <;>
    (first | (simp [transvection, Matrix.one_apply, Matrix.single_apply]; all_goals first | (norm_num [transvection, Matrix.one_apply, Matrix.single_apply]; done) | rfl | decide) | (norm_num [transvection, Matrix.one_apply, Matrix.single_apply]; done) | norm_num [transvection, Matrix.one_apply, Matrix.single_apply])

theorem geometricMatrix_three_transvections (q : K) :
    geometricMatrix 3 q =
      transvection 1 0 1 * (transvection 2 0 1 * (transvection 2 1 (1 + q) *
      diagonal (radixThreeDiagonal q))) *
      transvection 1 2 (1 + q) * transvection 0 2 1 * transvection 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [geometricMatrix_apply, radixThreeDiagonal, Matrix.diagonal_apply] <;>
    norm_num [transvection, Matrix.one_apply, Matrix.single_apply] <;> first | ring1 | (intro h; exact absurd h (by decide))

private theorem unitTransvectionWord {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    LayerWord 1 (transvection a b (1 : K)) :=
  layerWord_of_layer (LayerMatrix.unitTransvection h)

/-- A two-point evaluation butterfly needs one diagonal pivot, the difference of its nodes. -/
theorem layerWord_radixTwo_of_separated {q : K}
    (hsep : Pairwise fun i j : Fin 2 => IsUnit (q ^ i.val - q ^ j.val)) :
    LayerWord 3 (geometricMatrix 2 q) := by
  have h₁ : IsUnit (q - 1) := by
    simpa using hsep (show (1 : Fin 2) ≠ 0 by decide)
  have hD : ∀ i, IsUnit (radixTwoDiagonal q i) := by
    intro i
    fin_cases i <;> simp [radixTwoDiagonal, h₁]
  rw [geometricMatrix_two_transvections]
  exact layerWord_mul (layerWord_mul (unitTransvectionWord 1 0 (by decide))
    (layerWord_of_layer (layerMatrix_diagonal_units hD))) (unitTransvectionWord 0 1 (by decide))

/-- Unit separation makes both the three-point pivots and the multiplier `1 + q` units. -/
theorem layerWord_radixThree_of_separated {q : K}
    (hsep : Pairwise fun i j : Fin 3 => IsUnit (q ^ i.val - q ^ j.val)) :
    LayerWord 11 (geometricMatrix 3 q) := by
  have h₁ : IsUnit (q - 1) := by
    simpa using hsep (show (1 : Fin 3) ≠ 0 by decide)
  have h₂ : IsUnit (q ^ 2 - 1) := by
    simpa using hsep (show (2 : Fin 3) ≠ 0 by decide)
  have h₃ : IsUnit (q ^ 2 - q) := by
    simpa using hsep (show (2 : Fin 3) ≠ 1 by decide)
  have hsum : IsUnit (1 + q) := by
    apply isUnit_of_mul_isUnit_left (y := q - 1)
    rwa [show (1 + q) * (q - 1) = q ^ 2 - 1 by ring]
  have hD : ∀ i, IsUnit (radixThreeDiagonal q i) := by
    intro i
    fin_cases i <;> simp [radixThreeDiagonal, h₁, h₂, h₃]
  rw [geometricMatrix_three_transvections]
  have hL := layerWord_mul (unitTransvectionWord (1 : Fin 3) 0 (by decide))
    (layerWord_mul (unitTransvectionWord (2 : Fin 3) 0 (by decide))
      (layerWord_mul (layerWord_transvection_unit (i := (2 : Fin 3)) (j := 1) (by decide) hsum.unit)
        (layerWord_of_layer (layerMatrix_diagonal_units hD))))
  exact layerWord_mul (layerWord_mul (layerWord_mul hL
    (layerWord_transvection_unit (i := (1 : Fin 3)) (j := 2) (by decide) hsum.unit))
    (unitTransvectionWord 0 2 (by decide))) (unitTransvectionWord 0 1 (by decide))

/-- Each radix-power stage costs at most thirteen synchronized pairs over a
commutative ring containing a unit-separated root of unity. -/
theorem layerWord_smallRadixPow_of_separated {r : ℕ} (hr : r = 2 ∨ r = 3) (j : ℕ) {q : K}
    (hpow : q ^ (r ^ j) = 1)
    (hsep : Pairwise fun i k : Fin (r ^ j) => IsUnit (q ^ i.val - q ^ k.val)) :
    LayerWord (13 * j) (geometricMatrix (r ^ j) q) := by
  apply layerWord_geometricMatrix_radixPow_of_separated (C := 11)
    (by rcases hr with rfl | rfl <;> decide) _ j hpow hsep
  intro ζ _ hζ
  rcases hr with rfl | rfl
  · exact (layerWord_radixTwo_of_separated hζ).pad (by decide)
  · exact layerWord_radixThree_of_separated hζ

end Ring

variable [Field K]

private theorem primitiveRoot_separated {q : K} {n : ℕ} (hq : IsPrimitiveRoot q n) :
    Pairwise fun i j : Fin n => IsUnit (q ^ i.val - q ^ j.val) :=
  fun i j hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
    (fun h => hij (Fin.ext (hq.pow_inj i.isLt j.isLt h))))

/-- Over every field admitting a primitive root, Fourier transforms of length
`2 ^ j` and `3 ^ j` take at most `13 * j` synchronized layer pairs. -/
theorem layerWord_smallRadixPow {r : ℕ} (hr : r = 2 ∨ r = 3) (j : ℕ) {q : K}
    (hq : IsPrimitiveRoot q (r ^ j)) : LayerWord (13 * j) (geometricMatrix (r ^ j) q) :=
  layerWord_smallRadixPow_of_separated hr j hq.pow_eq_one (primitiveRoot_separated hq)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingShortWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier words on the short coprime factors

Pad each factor of length at most `3 * t ^ 2` to the common radix. The
intermediate FFT uses its own coordinates, and the reduction to geometric
evaluation restores the borrowed registers.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace WorkingGroup

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {a : ι → ℕ} {t : ℕ}
  (w : WorkingGroup K a t)

omit [Fintype ι] in
theorem shortExponent_le (i : ι) {d : ℕ} (hd : d ∈ (w.axes i).factors) :
    w.shortExponent d ≤ 5 + 2 * Nat.clog 2 (1+t) := by
  have h₁ := (w.axes i).factor_le d hd
  have h₂ := w.short_upper i d hd
  have hbase := (fourierRadix_prime K).two_le
  let l := Nat.clog 2 (1+t)
  have ht : t ≤ 2 ^ l := (Nat.le_add_left t 1).trans (Nat.le_pow_clog (by decide) _)
  have hs : 2 ^ w.shortExponent d ≤ 2 ^ (5 + 2*l) := by
    calc
      _ ≤ fourierRadix K ^ w.shortExponent d := Nat.pow_le_pow_left hbase _
      _ ≤ 18 * t ^ 2 := by omega
      _ ≤ 32 * (2 ^ l) ^ 2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left ht _)
      _ = _ := by rw [pow_add, Nat.mul_comm 2 l, pow_mul]; norm_num
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hs

/-- Every primitive root at a short coprime working length admits the
same depth and workspace bound throughout the group. -/
theorem short_fourier_word (i : ι) {d : ℕ} (hd : d ∈ (w.axes i).factors)
    {z : CyclotomicField w.order K} (hz : IsPrimitiveRoot z d) :
    OccupiedWord (Fin (13*d)) (shortWordDepth t) (geometricMatrix d z) := by
  have hs := w.short_upper i d hd
  have hd₂ := (w.axes i).factor_ge d hd
  have hdpos : 0 < d := by omega
  obtain ⟨ζ, _, _, hζ⟩ := w.exists_roots
  have hroot := hζ i d hd
  have hr : fourierRadix K = 2 ∨ fourierRadix K = 3 := by
    unfold fourierRadix
    split <;> simp
  have hF := layerWord_smallRadixPow hr (w.shortExponent d) hroot
  have hV : GridFactor (geometricMatrix d z) :=
    .geometric z (hz.ne_zero hdpos.ne') (fun i j e => Fin.ext (hz.pow_inj i.isLt j.isLt e))
  have h := gridFactor_word_of_fourier hdpos (w.short_lower i d hd) hroot
    (hF.occupied (W := Fin 0)) hV
  apply LayerWord.pad _ (h.enlargeWorkspace (V := Fin (13*d)) (by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega))
  have := w.shortExponent_le i hd
  unfold shortWordDepth
  omega

end WorkingGroup

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingGridWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two-scale Fourier words for a group of small axes

The short radix-power transforms give occupied words for the small coprime
factors of each working length. Good's permutation and the occupied-fibers
lemma give a transform at that length. Applying the one-factor lemma again
realizes the prescribed grid factor. Finally the occupied-fibers lemma
synchronizes these words across all axes of the group.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators

namespace WorkingGroup

variable {K : Type*} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
  {a : ι → ℕ} {t : ℕ} (w : WorkingGroup K a t)

/-- Every group with the prescribed working lengths has an extension-field word
on `170*B` registers of depth bounded by an absolute multiple of `1+log₂(1+t)`.
The data transform is exactly the base matrix embedded in the cyclotomic field. -/
theorem grid_word (ha : ∀ i, 2 ≤ a i) {A : ∀ i, Matrix (Fin (a i)) (Fin (a i)) K}
    (hA : ∀ i, GridFactor (A i)) :
    OccupiedWord (Fin (169 * ∏ i, a i))
      (workingGridDepthConstant * (1 + Nat.clog 2 (1+t)))
      ((gridTensor A).map (algebraMap K (CyclotomicField w.order K))) := by
  let E := CyclotomicField w.order K
  obtain ⟨ζ, -, hroot, -⟩ := w.exists_roots
  let u i := ζ ^ (w.order / w.length i)
  have hF i : OccupiedWord (Fin (13 * w.length i)) (fiberDepthFactor 14 * shortWordDepth t)
      (geometricMatrix (w.length i) (u i)) :=
    w.length_fourier_word i (hroot i) (fun m hm z hz => w.short_fourier_word i hm hz)
  have haxis (i : ι) : OccupiedWord (Fin (169*a i)) (336*(fiberDepthFactor 14 * shortWordDepth t)+1463)
      ((A i).map (algebraMap K E)) := by
    exact w.axis_word_of_length_word i (hroot i) (hF i) ((hA i).map (algebraMap K E))
  have hsync := occupiedWord_gridTensor (c := 170) (by decide)
    (P := fun i => Fin (a i)) (by simpa using ha) (W := fun i => Fin (169 * a i))
    (fun i => by simp [Nat.mul_comm]) haxis
  rw [map_gridTensor]
  have haux : Fintype.card (∀ i, Fin (a i)) * (170-1) = 169 * ∏ i, a i := by
    simp [Fintype.card_pi, Nat.mul_comm]
  rw [haux] at hsync
  apply LayerWord.pad (hA := hsync)
  dsimp only [workingGridDepthConstant, shortWordDepth]
  rw [Nat.mul_assoc (fiberDepthFactor 170)]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul, Nat.mul_assoc (336 * fiberDepthFactor 14), Nat.mul_assoc 336]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _

end WorkingGroup

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_SmallGridCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Small-group complexity of geometric grids over arbitrary fields

The common cyclotomic extension accommodates every auxiliary root of unity.
Its degree fits within the number of complementary fibers. The occupied word
acts on at most 170 times the group volume, yielding uniform bounds over the
ground field after the packed descent.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter
open scoped BigOperators

universe v

private lemma workingRegisters_le_total {B N : ℕ} (hN : 170 ^ 2 ≤ N) (hB : B^12 ≤ N) :
    170 * B ≤ N := by
  by_cases h : B < 170
  · exact (Nat.mul_le_mul_left _ h.le).trans hN
  have h' : 170 ≤ B := by omega
  calc
    _ ≤ B * B := Nat.mul_le_mul_right B h'
    _ = B^2 := (sq B).symm
    _ ≤ B^12 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ N := hB

/-- Every sufficiently large global size admits the uniform small-group
estimate, including groups whose order shares factors with the characteristic. -/
theorem eventually_smallGridCost {β α C : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hβα : β < α) (hC : 0 < C) :
    ∃ D > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ (K : Type v) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι]
        (a : ι → ℕ) (A : ∀ i, Matrix (Fin (a i)) (Fin (a i)) K),
        FixedConvolutionBound K β C → ShearTensorBound K β C →
        (∀ i, 2 ≤ a i) → (∀ i, GridFactor (A i)) → (∏ i, a i)^12 ≤ N →
        (complexity (Matrix.blockDiagonal (fun _ : Fin (N / (∏ i, a i)) => gridTensor A)) : ℝ) ≤
          D * N * (1 + Real.logb 2 N)^α := by
  let C₁ := (7*C + 1) * 170
  let D₁ := 2 * ((workingGridDepthConstant : ℝ) + 1)
  let Q := 2 * C₁ * D₁ * (1 + 1 / ((α-β) * Real.log 2))
  have hC₁ : 0 < C₁ := by dsimp [C₁] <;> positivity
  have hD₁ : 0 < D₁ := by dsimp [D₁] <;> positivity
  have hQ : 0 < Q := by dsimp [Q]; have := sub_pos.mpr hβα; positivity
  refine ⟨Q * (2 : ℝ)^α, by positivity, ?_⟩
  filter_upwards [eventually_exists_workingGroup, eventually_ge_atTop (170^2 : ℕ)] with N hroot hN
  intro K _ ι _ _ a A hconv hshear ha hA hsize
  classical
  let B := ∏ i, a i
  let t := Nat.clog 2 N
  let X := ∀ i, Fin (a i)
  let W := Fin (169 * B)
  let h := N / B
  have hB : 0 < B := Finset.prod_pos (fun i _ => lt_of_lt_of_le (by decide) (ha i))
  have hNpos : 0 < N := by omega
  have hX : Fintype.card X = B := by simp [X, B, Fintype.card_pi]
  have hJ : Fintype.card (X ⊕ W) = 170 * B := by simp [W, hX]; omega
  obtain ⟨w, hdeg, horder, hcapacity⟩ := hroot K ι a ha hsize
  let E := CyclotomicField w.order K
  let : NeZero (w.order : K) := ⟨w.order_cast_ne_zero⟩
  let : NeZero w.order := NeZero.of_neZero_natCast K
  obtain ⟨ζ, hζ, -, -⟩ := w.exists_roots
  let pb : PowerBasis K E := hζ.powerBasis K
  have hcap : pb.dim ≤ h := pb.finrank ▸ hdeg.trans (horder.trans hcapacity)
  have hlogN : Real.logb 2 N ≤ t := by
    rw [show t = ⌈Real.logb (2 : ℕ) N⌉₊ by exact (Real.natCeil_logb_natCast 2 N).symm]
    exact Nat.le_ceil _
  have hlog {k : ℕ} (hk : 0 < k) (hkn : k ≤ N) : Real.logb 2 k ≤ t :=
    (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hk) (by exact_mod_cast hkn)).trans hlogN
  have he := hlog pb.dim_pos (hcap.trans (Nat.div_le_self ..))
  have hsp := hlog (hJ ▸ Nat.mul_pos (by decide) hB)
    (hJ ▸ workingRegisters_le_total hN hsize)
  obtain ⟨mc, sc, hm, hs, hstage⟩ := grid_stage_cost (I := X ⊕ W) pb hβ hβ' hC.le hconv hshear
    (hJ ▸ Nat.mul_pos (by decide) hB) he hsp
  rw [hJ, Nat.cast_mul, Nat.cast_ofNat] at hstage
  have hstage' : ((mc+sc : ℕ) : ℝ) ≤ C₁ * pb.dim * B * (1+(t : ℝ))^β := by
    dsimp [C₁]
    linarith only [hstage]
  let T := gridTensor A
  let T' : Matrix (X ⊕ W) (X ⊕ W) K := Matrix.fromBlocks T 0 0 1
  let d := workingGridDepthConstant * (1 + Nat.clog 2 (1+t))
  have hw : LayerWord d (T'.map (algebraMap K E)) := by
    simpa [T', T, Matrix.fromBlocks_map] using w.grid_word ha hA
  have hlogt : 0 ≤ Real.logb 2 (1 + (t : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hdepth : (d : ℝ) ≤ D₁ * (1+Real.logb 2 (1+(t : ℝ))) := by
    rw [show (d : ℝ) = (workingGridDepthConstant : ℝ) * (↑(1+Nat.clog 2 (1+t)) : ℝ) by
      simp [d]]
    have hd := mul_le_mul_of_nonneg_left (clog_depth_le t) (Nat.cast_nonneg workingGridDepthConstant (α := ℝ))
    dsimp [D₁]
    linarith only [hd, hlogt]
  have hcost := grid_group_descent pb.basis T' (h := h) (by simpa using pb.dim_pos)
    (by simpa using hcap) hw hm hs (B := (B : ℝ)) (Nat.cast_nonneg _) hC₁.le hD₁.le
    (Nat.cast_nonneg t) hβα hdepth (by simpa only [Fintype.card_fin] using hstage')
  change (complexity (Matrix.blockDiagonal fun _ : Fin h => T') : ℝ) ≤
    Q * ((h : ℝ) * B) * (1+(t : ℝ))^α at hcost
  have hdata := complexity_data_of_batches (W := W) (D := Fin h) T
  have hNlog : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) (by exact_mod_cast hNpos)
  have ht : (1+(t : ℝ))^α ≤ (2 : ℝ)^α * (1 + Real.logb 2 N)^α := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    apply Real.rpow_le_rpow (by positivity) _ (hβ.trans hβα.le)
    linarith [real_clog_two_le N hNpos]
  have hhB : (h : ℝ) * B ≤ N := by exact_mod_cast Nat.div_mul_le_self N B
  calc
    _ ≤ (complexity (Matrix.blockDiagonal (fun _ : Fin h => T')) : ℝ) := by exact_mod_cast hdata
    _ ≤ _ := hcost
    _ ≤ Q * N * ((2 : ℝ)^α * (1+Real.logb 2 N)^α) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hhB hQ.le) ht (by positivity) (by positivity)
    _ = _ := by ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GridUpper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The geometric-grid upper bound from the two companion estimates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter
universe u v

/-- The geometric grid theorem, conditional only on the two field-uniform
companion circuit estimates. Its constant depends on the target exponent. -/
theorem UniformGridInputs.gridUpper (h : UniformGridInputs.{v}) : UniformGridUpper.{v} := by
  apply uniformGridUpper_of_eventually
  intro α hα
  obtain ⟨β, hhalf, hmin⟩ := exists_between (lt_min hα (by norm_num : (1/2 : ℝ) < 1))
  obtain ⟨hβα, hβ₁⟩ := lt_min_iff.mp hmin
  have hβ : 0 ≤ β := by linarith
  obtain ⟨C, hC, hK⟩ := h β hhalf hβ₁
  obtain ⟨D, hD, hsmall⟩ := eventually_smallGridCost.{v} hβ hβ₁.le hβα hC
  let M := max (7 * C) D
  have hM : 0 < M := hD.trans_le (le_max_right ..)
  refine ⟨25 * M, by positivity, ?_⟩
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℕ)] with N hsmall hN
  intro K _ ι _ _ a A ha hA hvol
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn
  have hbase : 1 ≤ 1 + Real.logb 2 N := by linarith
  have hp : 0 ≤ (1 + Real.logb 2 N) ^ α := Real.rpow_nonneg (by linarith) _
  let B := M * N * (1 + Real.logb 2 N) ^ α
  have hlarge (i : ι) : (Fintype.card (∀ j : {j // j ≠ i}, Fin (a j.val)) : ℝ) *
      complexity (A i) ≤ B := by
    have h₁ := axis_fiber_cost_of_convolution A hβ hC.le (hK K).1
      (fun j ↦ (ha j).trans_lt' (by decide : 0 < 2)) i (hA i)
    rw [Nat.cast_mul, hvol] at h₁
    apply h₁.trans
    dsimp [B]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg N)
    · exact Real.rpow_le_rpow_of_exponent_le hbase hβα.le
    · exact Real.rpow_nonneg (by linarith) _
    · positivity
  have hsmall' (S : Finset ι)
      (hB : (∏ i : S, a i.val) ^ 12 ≤ N) :
      (complexity (Matrix.blockDiagonal (fun _ : Fin (N / (∏ i : S, a i.val)) ↦
        gridTensor (fun i : S ↦ A i.val))) : ℝ) ≤ B := by
    have h₁ := hsmall K S (fun i ↦ a i.val) (fun i ↦ A i.val) (hK K).1 (hK K).2
      (fun i ↦ ha i.val) (fun i ↦ hA i.val) hB
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg N)) hp)
  have hgrid := complexity_gridTensor_of_batch_bounds A hN (show 0 ≤ B by dsimp [B] <;> positivity)
    (by simpa only [Fintype.card_fin] using hvol)
    (fun i ↦ by simpa only [Fintype.card_fin] using (show 0 < a i by have := ha i; omega))
    (fun i _ ↦ hlarge i)
    (fun S _ hb ↦ by
      have heq : (∏ i : S, Fintype.card (Fin (a i.val))) = ∏ i : S, a i.val := by simp
      have replace (d : ℕ) (hd : d = ∏ i : S, a i.val) :
          (complexity (Matrix.blockDiagonal (fun _ : Fin (N / d) ↦
            gridTensor (fun i : S ↦ A i.val))) : ℝ) ≤ B := by
        subst d
        exact hsmall' S (heq ▸ hb)
      exact replace _ heq)
  exact hgrid.trans_eq (by dsimp [B] <;> ring)

/-- Character transforms over arbitrary admissible fields satisfy the uniform
upper estimate whenever the two field-uniform companion estimates hold. -/
theorem UniformGridInputs.fourierUpper (h : UniformGridInputs.{v}) : UniformFourierUpper.{u,v} :=
  uniformFourierUpper_of_grid h.gridUpper

/-- The integral convolution and tensor-shear circuits of the companion article
give the Fourier upper bound simultaneously in every characteristic. -/
theorem uniformFourierUpper_of_integral_bounds
    (h : ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ C > (0 : ℝ),
      IntegralConvolutionBound β C ∧ IntegralShearBound β C) : UniformFourierUpper.{u,v} :=
  (uniformGridInputs_of_integral_bounds h).fourierUpper

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CompanionUpper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unconditional upper bounds for finite abelian Fourier transforms

The integer convolution and shear circuits can be specialized in any
characteristic. Their constants precede the choices of group, field and roots.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u v

/-- The upper estimate of Theorem 1.1, uniformly in the group and field.
`uniformFourierUpper.both` gives both directions with the same constant and
`uniformFourierUpper.cyclic` gives the positive- and negative-phase DFTs. -/
theorem uniformFourierUpper : UniformFourierUpper.{u,v} :=
  uniformFourierUpper_of_integral_bounds integralCircuitInputs

/-- The upper bound of Theorem 1.1 for both transform directions. -/
theorem fourierComplexity_upper_oai {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (G : Type u) (K : Type v) [AddCommGroup G] [Fintype G] [Field K],
      Admissible G K → 2 ≤ Fintype.card G →
      let N : ℝ := Fintype.card G
      let U := C * N * (1 + Real.logb 2 N) ^ ((1 : ℝ)/2 + ε)
      (complexity (fourierMatrix G K) : ℝ) ≤ U ∧
        (complexity (inverseFourierMatrix G K) : ℝ) ≤ U := uniformFourierUpper.both hε

end FiniteFourier
end LinearAlgebra
end OAI
end

theorem solution.{u, v} : type_of% @OAI.LinearAlgebra.FiniteFourier.fourierComplexity_upper_oai.{u, v} := @OAI.LinearAlgebra.FiniteFourier.fourierComplexity_upper_oai.{u, v}
