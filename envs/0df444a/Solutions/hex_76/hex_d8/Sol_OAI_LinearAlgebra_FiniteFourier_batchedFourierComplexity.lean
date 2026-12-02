-- Prove2me | solution 1 for OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:47:17.184396+00:00
-- url     : https://prove2.me/submissions/8537721b-7594-400d-94e7-dfbeb98c68b5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Shrink
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimeField
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_5e.hex_70.Def_FiniteFourierExponent
import Definitions.hex_3b.hex_58.Def_OAIQ556S000
import Theorems.hex_1b.hex_88.Thm_AGT_brouwer_fixed_point
import Theorems.hex_6c.hex_cf.Thm_OAI_LinearAlgebra_FiniteFourier_fourierComplexity_upper
import Theorems.hex_1a.hex_81.Thm_OAI_LinearAlgebra_SpectralBooks_matrix_spectral_plane

section
-- module Solutions.OAIQ556.Compat
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- d13f23b's `ProbabilityTheory.charFun_map_eq_charFun_map_inner_one` (InvariantIsing CavityPrecisionTiltLaw, q251). -/
theorem _root_.ProbabilityTheory.charFun_map_eq_charFun_map_inner_one {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : MeasureTheory.Measure Ω} {Y : Ω → E} (hY : AEMeasurable Y μ) (t : E) :
    MeasureTheory.charFun (μ.map Y) t = MeasureTheory.charFun (μ.map fun ω => inner ℝ (Y ω) t) 1 := by
  have h2 : AEMeasurable (fun ω => inner ℝ (Y ω) t) μ := by fun_prop
  rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map hY (by fun_prop), MeasureTheory.integral_map h2 (by fun_prop)]
  simp
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Circuit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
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
-- module Solutions.OAIQ556.FiniteFourier_CircuitLinearity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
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
-- module Solutions.OAIQ556.FiniteFourier_CircuitComposition
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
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

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CircuitReindex
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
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

theorem complexity_reindex [Fintype I] [Fintype O] [Fintype I'] [Fintype O']
    (M : Matrix O I K) (eo : O ≃ O') (ei : I ≃ I') :
    complexity (Matrix.reindex eo ei M) = complexity M := by
  apply le_antisymm
  · exact (complexity_le_iff ..).2 ((realizableAtMost_complexity M).reindex eo ei)
  · apply (complexity_le_iff ..).2
    simpa using (realizableAtMost_complexity (Matrix.reindex eo ei M)).reindex eo.symm ei.symm

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CircuitParallel
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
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

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Feedback
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.Feedback.signalSeries_input
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary feedback systems

Each state reads two wires from the disjoint union of the inputs and all states.
Repeated wires and zero coefficients are allowed. The inverse matrix formula
agrees with the unique solution of the simultaneous scalar equations.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
noncomputable section

namespace Feedback

variable {K I O : Type*} [Field K] {s : ℕ}

theorem gateRow_dotProduct {W : Type*} [Fintype W] (g : BinaryGate K W) (v : W → K) :
    gateRow g ⬝ᵥ v = g.leftCoeff * v g.left + g.rightCoeff * v g.right := by
  classical
  simp [gateRow, add_dotProduct, single_dotProduct]

variable (F : Feedback K I O s)

variable [Fintype I]

theorem isState_iff (x : I → K) (v : Fin s → K) :
    F.IsState x v ↔ (1 - F.stateMatrix) *ᵥ v = F.inputMatrix *ᵥ x := by
  rw [IsState, sub_mulVec, one_mulVec, sub_eq_iff_eq_add']

theorem isState_iff_eq_state (h : F.Regular) (x : I → K) (v : Fin s → K) :
    F.IsState x v ↔ v = F.state x := by
  have hu : IsUnit (1 - F.stateMatrix).det := isUnit_iff_ne_zero.mpr h
  rw [F.isState_iff]
  constructor
  · intro hv
    rw [state, ← hv, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  · rintro rfl
    rw [state, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]

/-- Regularity is equivalent to unique solvability for every input,
including when there are no states or no inputs. -/
theorem regular_iff_existsUnique_state :
    F.Regular ↔ ∀ x, ∃! v, F.IsState x v := by
  constructor
  · intro h x
    exact ⟨F.state x, (F.isState_iff_eq_state h x _).2 rfl,
      fun v hv => (F.isState_iff_eq_state h x v).1 hv⟩
  · intro h
    obtain ⟨v, _, hv⟩ := h 0
    have hzero : F.IsState 0 0 := by simp [IsState]
    apply IsUnit.ne_zero
    apply (isUnit_iff_isUnit_det _).mp
    apply mulVec_injective_iff_isUnit.mp
    intro a b hab
    apply sub_eq_zero.mp
    have hz : F.IsState 0 (a - b) :=
      (F.isState_iff _ _).2 (by simp [mulVec_sub, hab])
    exact (hv _ hz).trans (hv _ hzero).symm

/-- The matrix readout agrees with the weighted wires selected by the outputs. -/
theorem matrix_mulVec (x : I → K) :
    F.matrix *ᵥ x = F.readInput *ᵥ x + F.readState *ᵥ F.state x := by
  simp only [matrix, state, add_mulVec, ← mulVec_mulVec]

private theorem splitWireRow (r : I ⊕ Fin s → K) (x : I → K) (v : Fin s → K) :
    r ⬝ᵥ Sum.elim x v = (fun j => r (.inl j)) ⬝ᵥ x + (fun j => r (.inr j)) ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Matrix semantics agrees with the two scalar reads in each equation. -/
theorem isState_iff_wire_equations (x : I → K) (v : Fin s → K) :
    F.IsState x v ↔ ∀ i, v i =
      (F.equation i).leftCoeff * Sum.elim x v (F.equation i).left +
      (F.equation i).rightCoeff * Sum.elim x v (F.equation i).right := by
  classical
  rw [IsState, funext_iff]
  refine forall_congr' fun i => ?_
  change (v i = (fun j => gateRow (F.equation i) (.inr j)) ⬝ᵥ v +
    (fun j => gateRow (F.equation i) (.inl j)) ⬝ᵥ x) ↔ _
  rw [add_comm, ← splitWireRow, gateRow_dotProduct]

/-- The selected scaled wire evaluates to the corresponding row of the
realized matrix on the input. -/
theorem matrix_mulVec_apply (x : I → K) (o : O) :
    (F.matrix *ᵥ x) o = match F.output o with
      | .zero => 0
      | .scaled a w => a * Sum.elim x (F.state x) w := by
  rw [F.matrix_mulVec]
  change (fun j => readRow (F.output o) (.inl j)) ⬝ᵥ x +
      (fun j => readRow (F.output o) (.inr j)) ⬝ᵥ F.state x = _
  rw [← splitWireRow]
  cases F.output o <;> simp [readRow, single_dotProduct]

end Feedback
end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_FeedbackBorder
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.Feedback.signalSeries_input
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometric border of binary feedback systems

We take the affine Zariski closure of all regular binary feedback systems of bounded
size over the algebraic closure. Equivalently, every polynomial that vanishes on
the locus of their transfer matrices must also vanish on the candidate matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

variable {K L I O : Type*} [Field K] [Field L] {s : ℕ}

namespace Feedback

private theorem gateRow_map {W : Type*} (g : BinaryGate K W) (f : K →+* L) (w : W) :
    gateRow (⟨g.left, g.right, f g.leftCoeff, f g.rightCoeff⟩ : BinaryGate L W) w =
      f (gateRow g w) := by
  classical
  simp only [gateRow, Pi.add_apply, Pi.single_apply, map_add]
  split_ifs <;> simp

private theorem readRow_map {W : Type*} (g : Readout K W) (f : K →+* L) (w : W) :
    readRow (mapReadout f g) w =
      f (readRow g w) := by
  classical
  cases g with
  | zero => simp [mapReadout, readRow]
  | scaled c z => by_cases h : w = z <;> simp [mapReadout, readRow, h]

private theorem stateDifference_map (F : Feedback K I O s) (f : K →+* L) :
    1 - (F.mapCoeffs f).stateMatrix = (1 - F.stateMatrix).map f := by
  ext i j
  simp [stateMatrix, mapCoeffs, Matrix.one_apply, apply_ite, gateRow_map]

theorem regular_mapCoeffs {F : Feedback K I O s} (h : F.Regular) (f : K →+* L) :
    (F.mapCoeffs f).Regular := by
  unfold Regular at *
  rw [stateDifference_map]
  intro hz
  apply h
  apply f.injective
  exact (f.map_det _).trans (hz.trans (map_zero f).symm)

theorem matrix_mapCoeffs {F : Feedback K I O s} (h : F.Regular) (f : K →+* L) :
    (F.mapCoeffs f).matrix = F.matrix.map f := by
  have hInv : ((1 - F.stateMatrix).map f)⁻¹ = (1 - F.stateMatrix)⁻¹.map f := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
    exact Matrix.map_one _ (map_zero f) (map_one f)
  have hInput : (F.mapCoeffs f).inputMatrix = F.inputMatrix.map f := by
    ext i j
    exact gateRow_map _ _ _
  have hRead : (F.mapCoeffs f).readState = F.readState.map f := by
    ext o j
    exact readRow_map (F.output o) f (.inr j)
  have hDirect : (F.mapCoeffs f).readInput = F.readInput.map f := by
    ext o j
    exact readRow_map (F.output o) f (.inl j)
  simp [Matrix.map_add f (map_add f), matrix, stateDifference_map, hInv, hInput, hRead, hDirect]

end Feedback

theorem FeedbackAtMost.map {M : Matrix O I K} {S : ℕ} (h : FeedbackAtMost M S)
    (f : K →+* L) : FeedbackAtMost (M.map f) S := by
  obtain ⟨s, hs, F, hF, rfl⟩ := h
  exact ⟨s, hs, F.mapCoeffs f, F.regular_mapCoeffs hF f, F.matrix_mapCoeffs hF f⟩

theorem FeedbackAtMost.geometricBorder {M : Matrix O I K} {S : ℕ} (h : FeedbackAtMost M S) :
    GeometricBorderAtMost M S := by
  intro p hp
  exact hp (M.map (algebraMap K (AlgebraicClosure K))) (h.map _)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Batched
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent finite abelian Fourier transforms

Enumeration by `Fin n` lets different groups and different transform directions share
one matrix format. Gates of a circuit for the resulting matrix may mix all copies.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u v
noncomputable section
open scoped BigOperators

attribute [instance] FourierBlock.group FourierBlock.finiteGroup

variable {K : Type v} [Field K] {n J : ℕ}

namespace FourierBlock

theorem card_group (B : FourierBlock K n) : Fintype.card B.G = n := by
  simpa using Fintype.card_congr B.points.symm

end FourierBlock

theorem complexity_batchMatrix_le_sum (B : Fin J → FourierBlock K n) :
    complexity (batchMatrix B) ≤ ∑ j, complexity (B j).matrix :=
  (complexity_le_iff _ _).2 <|
    RealizableAtMost.blockDiagonal_family (fun j => realizableAtMost_complexity (B j).matrix)

/-- Enlarging either global budget preserves joint-border membership. -/
theorem JointErrorBorderAtMost.mono {I O : Type*} [Fintype I] [Fintype O]
    {M : Matrix O I K} {S : ℕ} {r r' t t' : ℝ} (h : JointErrorBorderAtMost M S r t)
    (hr : r ≤ r') (ht : t ≤ t') : JointErrorBorderAtMost M S r' t' := by
  intro p hp
  exact h p fun A B Z hA hB hZ => hp A B Z hA (hB.trans hr) (hZ.trans ht)

theorem GeometricBorderAtMost.jointError {I O : Type*} [Fintype I] [Fintype O]
    {M : Matrix O I K} {S : ℕ} (h : GeometricBorderAtMost M S)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : JointErrorBorderAtMost M S r t := by
  classical
  intro p hp
  apply h p
  intro A hA
  simpa using hp A 0 0 hA (by simpa using hr) (by simpa [matrixEntryCount] using ht)

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedGram
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Gram matrix of the doubled Fourier list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Matrix

variable {K : Type*} [Field K] {R C : Type*} [Fintype R] [DecidableEq R]

/-- Fourier orthogonality gives a permutation of the point labels in the lower
diagonal block. The bilinear pairing works in any admissible characteristic. -/
theorem fourier_gram_entry (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : Admissible G K) (x y : G) :
    ((fourierMatrix G K)ᵀ * fourierMatrix G K) x y =
      if -x = y then (Fintype.card G : K) else 0 := by
  have h := congrFun (congrFun (inverse_mul_fourier G K a) (-x)) y
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [inverseFourierMatrix, fourierMatrix, Matrix.of_apply, neg_neg, mul_assoc,
    ← Finset.mul_sum] at h
  rw [Matrix.mul_apply]
  change (∑ χ : Character G K, (χ (.ofAdd x) : K) * (χ (.ofAdd y) : K)) = _
  have hn := a.1
  split_ifs at h ⊢ with heq
  · calc
      _ = (Fintype.card G : K) * ((Fintype.card G : K)⁻¹ *
        ∑ χ : Character G K, (χ (.ofAdd x) : K) * (χ (.ofAdd y) : K)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
      _ = _ := by rw [h, mul_one]
  · exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hn)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CharacterBasis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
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

/-- All translations are diagonal in Fourier coordinates, with nonzero character eigenvalues. -/
theorem fourierEquiv_translate (h : Admissible G K) (x : G) (v : G → K) (χ : Character G K) :
    fourierEquiv G K h (translate G K x v) χ =
      (χ (Multiplicative.ofAdd x) : K) * fourierEquiv G K h v χ := by
  change (∑ g : G, (χ (Multiplicative.ofAdd g) : K) * v (g - x)) = _ * ∑ g : G, _ * v g
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun g : G => (χ (Multiplicative.ofAdd g) : K) * v (g - x))]
  simp [fourierMatrix, Finset.mul_sum, mul_left_comm, mul_comm]

private theorem primitiveRoot_of_separates (hsep : ∀ x y : Multiplicative G,
    (∀ χ : Character G K, χ x = χ y) → x = y) :
    ∃ ζ : K, IsPrimitiveRoot ζ (AddMonoid.exponent G) := by
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent
    (G := Multiplicative G) Monoid.ExponentExists.of_finite
  let E : Character G K →* Kˣ := MonoidHom.eval g
  have : Finite E.range := Finite.of_surjective E.rangeRestrict E.rangeRestrict_surjective
  obtain ⟨z, hz⟩ := Monoid.exists_orderOf_eq_exponent
    (G := E.range) Monoid.ExponentExists.of_finite
  refine ⟨((z : Kˣ) : K), IsPrimitiveRoot.coe_units_iff.mpr
    (IsPrimitiveRoot.coe_submonoidClass_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr ?_))⟩
  change orderOf z = Monoid.exponent (Multiplicative G)
  rw [← hg, hz]
  apply Nat.dvd_antisymm
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun a => Subtype.ext ?_
    obtain ⟨χ, hχ⟩ := MonoidHom.mem_range.mp a.2
    change (a : Kˣ) ^ orderOf g = 1
    change χ g = (a : Kˣ) at hχ
    rw [← hχ, ← map_pow, pow_orderOf_eq_one, map_one]
  · apply orderOf_dvd_of_pow_eq_one
    refine hsep _ _ fun χ => ?_
    rw [map_pow, map_one]
    exact congrArg Subtype.val (Monoid.pow_exponent_eq_one (E.rangeRestrict χ))

/-- The splitting-field condition of the paper's introduction is equivalent to the exact
hypotheses of the two-phase lemma: the group order is invertible and the field affords every
character. An invertible Fourier matrix separates group elements. Evaluating all characters
at an element of maximal order then gives a group of values having that same exponent. -/
theorem admissible_iff_card_character : Admissible G K ↔
    (Fintype.card G : K) ≠ 0 ∧ Fintype.card (Character G K) = Fintype.card G := by
  classical
  refine ⟨fun h => ⟨h.1, card_character G K h⟩, ?_⟩
  rintro ⟨hN, hcard⟩
  refine ⟨hN, primitiveRoot_of_separates G K ?_⟩
  have hright : inverseFourierMatrix G K * fourierMatrix G K = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mp
      (fourier_mul_inverse_of_card_ne_zero G K hN)
  have hinj : Function.Injective (fourierMatrix G K).mulVec := by
    intro u v huv
    have heq := congrArg (inverseFourierMatrix G K).mulVec huv
    simpa only [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec] using heq
  intro x y hxy
  apply (Matrix.mulVec_injective_iff.mp hinj).injective (a₁ := x.toAdd) (a₂ := y.toAdd)
  exact funext fun χ => congrArg Units.val (hxy χ)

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
-- module Solutions.OAIQ556.FiniteFourier_Swap
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two character-table phases implement a weighted swap

A state is its coefficient function on the ordered pair of register labels.
Each local map below is a product of two invertible changes of coordinates.
The controlled phase acts diagonally by the entries of its matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable {G K : Type*} [Field K]

variable [Fintype G]

/-- Product maps acting on different registers commute. -/
theorem onSecond_onFirst (A B : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) :
    onSecond B (onFirst A v) = onFirst A (onSecond B v) := by
  classical
  have applyMatrix (Q : (G → K) ≃ₗ[K] (G → K)) (u : G → K) (i : G) :
      Q u i = ∑ j, Q.toLinearMap.toMatrix' i j * u j :=
    congrFun (LinearMap.toMatrix'_mulVec Q.toLinearMap u).symm i
  funext p
  simp only [onFirst, onSecond, applyMatrix A, applyMatrix B, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

variable [AddCommGroup G]

omit [Fintype G] in
private theorem controlledAddition (Q : (G → K) ≃ₗ[K] (G → K)) (M : Matrix G G K)
    (hQ : ∀ (s : G) (u : G → K) y, Q (translate G K s u) y = M s y * Q u y)
    (v : G × G → K) :
    onSecond Q.symm (controlledPhase M (onSecond Q v)) = fun p ↦ v (p.1, p.2 - p.1) := by
  funext p
  have he := funext (hQ p.1 (fun y ↦ v (p.1, y)))
  change Q.symm (fun y ↦ M p.1 y * Q _ y) p.2 = _
  rw [← he, Q.symm_apply_apply]
  rfl

omit [Fintype G] in
private theorem controlledAddition_left (Q : (G → K) ≃ₗ[K] (G → K)) (M : Matrix G G K)
    (hM : ∀ x y, M x y = M y x)
    (hQ : ∀ (s : G) (u : G → K) y, Q (translate G K s u) y = M s y * Q u y)
    (v : G × G → K) :
    onFirst Q.symm (controlledPhase M (onFirst Q v)) = fun p ↦ v (p.1 - p.2, p.2) := by
  funext p
  have he := funext (hQ p.2 (fun x ↦ v (x, p.2)))
  change Q.symm (fun x ↦ M x p.2 * Q _ x) p.1 = _
  simp_rw [hM _ p.2]
  rw [← he, Q.symm_apply_apply]
  rfl

omit [AddCommGroup G] in
/-- Composition of two register products acts by composing the two maps on each register. -/
theorem localProduct_trans (A B C D : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) :
    localProduct (A.trans C) (B.trans D) v = localProduct C D (localProduct A B v) := by
  unfold localProduct
  rw [← onSecond_onFirst C B (onFirst A v)]
  rfl

omit [AddCommGroup G] in
/-- Independent row and column permutations can be absorbed in the neighboring
local changes of coordinates of both phases. -/
theorem TwoPhasesGiveWeightedSwap.reindex {M : Matrix G G K}
    (hM : TwoPhasesGiveWeightedSwap M) (a b : G ≃ G) :
    TwoPhasesGiveWeightedSwap (M.submatrix a b) := by
  obtain ⟨A₀, B₀, A₁, B₁, A₂, B₂, w, hw⟩ := hM
  let R := LinearEquiv.funCongrLeft K K a
  let S := LinearEquiv.funCongrLeft K K b
  have hconj (v : G × G → K) :
      controlledPhase (M.submatrix a b) (localProduct R S v) = localProduct R S (controlledPhase M v) := rfl
  have hinv (v : G × G → K) : localProduct R.symm S.symm (localProduct R S v) = v := by
    funext p
    change v (a (a.symm p.1), b (b.symm p.2)) = v p
    simp
  refine ⟨A₀.trans R, B₀.trans S, (R.symm.trans A₁).trans R, (S.symm.trans B₁).trans S,
    R.symm.trans A₂, S.symm.trans B₂, w, ?_⟩
  intro v p
  simp only [localProduct_trans, hconj, hinv, hw]

/-- A finite abelian character table, with its rows enumerated by a symmetric
identification with the dual, implements a weighted swap in exactly two phases.
This is Lemma `geo:swap`. -/
theorem twoPhases_fourier_weightedSwap (h : Admissible G K) :
    ∃ e : G ≃ Character G K, TwoPhasesGiveWeightedSwap ((fourierMatrix G K).submatrix e id) := by
  obtain ⟨e₀, hsymm⟩ := exists_symmetric_character_equiv G K h
  let e := Multiplicative.ofAdd.trans e₀.toEquiv
  let M := (fourierMatrix G K).submatrix e id
  let Q := (fourierEquiv G K h).trans (LinearEquiv.funCongrLeft K K e)
  let negR := LinearEquiv.funCongrLeft K K (Equiv.neg G)
  have hM : ∀ x y, M x y = M y x := fun x y ↦ congrArg (Units.val) (hsymm x y)
  have hQ (s : G) (u : G → K) (y : G) : Q (translate G K s u) y = M s y * Q u y := by
    change fourierEquiv G K h (translate G K s u) (e y) = M s y * fourierEquiv G K h u (e y)
    rw [fourierEquiv_translate, hM s y]
    rfl
  refine ⟨e, Q.symm, Q, negR.trans Q, Q.symm, Q.symm, Q,
    fun p ↦ e p.1 (Multiplicative.ofAdd p.2), ?_⟩
  intro v p
  let u := onFirst Q.symm v
  have hmid (w : G × G → K) :
      localProduct (negR.trans Q) Q.symm w = onFirst Q (onFirst negR (onSecond Q.symm w)) := by
    rw [localProduct, onSecond_onFirst]
    rfl
  change onSecond Q (onFirst Q.symm (controlledPhase M
    (localProduct (negR.trans Q) Q.symm (controlledPhase M (onSecond Q u))))) p =
    M p.1 p.2 * v p.swap
  rw [hmid, controlledAddition Q M hQ u, controlledAddition_left Q M hM hQ]
  have hperm : (fun y ↦ (onFirst negR (fun a : G × G ↦ u (a.1, a.2 - a.1)))
      (p.1 - y, y)) = translate G K p.1 (Q.symm (fun x ↦ v (x, p.1))) := by
    funext y
    change u (-(p.1 - y), y - -(p.1 - y)) = Q.symm (fun x ↦ v (x, p.1)) (y - p.1)
    rw [neg_sub, sub_sub_cancel]
    rfl
  change Q _ p.2 = _
  rw [hperm, hQ, Q.apply_symm_apply]
  rfl

/-- For every enumeration of a full character table the two phases give a
weighted swap, under the cardinal and invertibility hypotheses of the lemma. -/
theorem twoPhases_characterTable_weightedSwap
    (horder : (Fintype.card G : K) ≠ 0)
    (hfull : Fintype.card (Character G K) = Fintype.card G) (e : G ≃ Character G K) :
    TwoPhasesGiveWeightedSwap ((fourierMatrix G K).submatrix e id) := by
  obtain ⟨c, hc⟩ := twoPhases_fourier_weightedSwap ((admissible_iff_card_character G K).mpr ⟨horder, hfull⟩)
  have h := hc.reindex (e.trans c.symm) (Equiv.refl G)
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  simp [Matrix.submatrix_apply]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Endpoint
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two collapsed rectangles of a controlled phase

At height zero the two copies of each register are at the same site, so
its flattening is the original matrix on the two diagonal subspaces. At
width zero it is a diagonal matrix indexed by pairs of register values.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {O I K : Type*} [Field K]

theorem phaseWidthZero_eq_diagonal (M : Matrix O I K) :
    phaseWidthZero M = Matrix.diagonal (fun p ↦ M p.1 p.2) := by
  ext p q
  simp [phaseWidthZero, phaseEntry, Matrix.diagonal, Prod.ext_iff]

/-- The grouped phase matrix acts as the controlled phase used in the
weighted-swap construction. -/
theorem phaseWidthZero_mulVec [Fintype O] (M : Matrix O O K) (v : O × O → K) :
    (phaseWidthZero M).mulVec v = controlledPhase M v := by
  funext p
  rw [phaseWidthZero_eq_diagonal, Matrix.mulVec_diagonal]
  rfl

variable [Fintype O] [Fintype I]

/-- Sharing one row label and one column label on their respective triangles
and applying the functional `M` at the common center gives the phase entries. -/
theorem phaseEntry_common_labels (M : Matrix O I K) (x : O) (y : I) (x' : O) (y' : I) :
    (∑ a : O, ∑ b : I, (if x = a then 1 else 0 : K) * (if x' = a then 1 else 0) *
      (if y = b then 1 else 0) * (if y' = b then 1 else 0) * M a b) = phaseEntry M x y x' y' := by
  by_cases hx : x = x' <;> by_cases hy : y = y' <;>
    simp [phaseEntry, hx, hy, ite_mul, mul_ite]

open MatrixMultiplication.Foundation

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Geometry
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral prices at rectangle placements

The four sites are the top left, top right, bottom left and bottom right
corners. The row label joins the two left corners and the column label joins
the two right corners. The two-triangle upper bound and the four-leg
first-phase lower bound coincide on every rectangle. Splitting a rectangle
at a collapsed width or height gives the rank and sparsity estimates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical

private theorem plane_dist (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a,b] : Plane) (WithLp.toLp 2 ![c,d]) =
      Real.sqrt ((a-c)^2 + (b-d)^2) := by
  simp [PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.dist_eq]

private theorem plane_norm (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a,b] : Plane)‖ = Real.sqrt (a^2 + b^2) := by
  simp [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs]

private theorem rectangle_vertical {L : ℝ} (hL : 0 ≤ L) (W : ℝ) :
    dist (rectangleSites L W 0) (rectangleSites L W 2) = L ∧
    dist (rectangleSites L W 1) (rectangleSites L W 3) = L := by
  constructor <;> simp [rectangleSites, plane_dist, show L/2 - -L/2 = L by ring, Real.sqrt_sq hL]

private theorem rectangle_cross (L W : ℝ) :
    dist (rectangleSites L W 0) (rectangleSites L W 3) = rectangleDiagonal L W ∧
    dist (rectangleSites L W 1) (rectangleSites L W 2) = rectangleDiagonal L W := by
  constructor <;> simp [rectangleSites, plane_dist, rectangleDiagonal] <;> congr 1 <;> ring

private theorem rectangle_norm (L W : ℝ) (i : Fin 4) :
    ‖rectangleSites L W i‖ = rectangleDiagonal L W / 2 := by
  have hs : Real.sqrt ((L^2 + W^2) / 4) = rectangleDiagonal L W / 2 := by
    rw [Real.sqrt_div (by positivity)]
    norm_num [rectangleDiagonal]
  rw [← hs]
  fin_cases i
  · exact (plane_norm (-W/2) (L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_norm (W/2) (L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_norm (-W/2) (-L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_norm (W/2) (-L/2)).trans (congrArg Real.sqrt (by ring))

/-- The geometric cost of the two common labels, one on each triangle with
third vertex at the center, gives the common rectangle upper bound. -/
theorem rectanglePrice_le_of_common_labels {T : Type*} {P : PhasePrice T} {M : T} {m L W : ℝ}
    (hL : 0 ≤ L)
    (hcommon : ∀ x : Fin 4 → Plane, P M x ≤ m / 2 *
      (dist (x 0) (x 2) + ‖x 0‖ + ‖x 2‖ + dist (x 1) (x 3) + ‖x 1‖ + ‖x 3‖)) :
    rectanglePrice P M L W ≤ (L + Real.sqrt (L^2 + W^2)) * m := by
  have h := hcommon (rectangleSites L W)
  rw [(rectangle_vertical hL W).1, (rectangle_vertical hL W).2] at h
  simp only [rectangle_norm, rectangleDiagonal] at h
  exact h.trans_eq (by ring)

/-- Equality on every rectangle from the four-leg lower bound and the two
label triangle construction. Degenerate rectangles are included. -/
theorem rectanglePrice_eq_of_four_legs {T : Type*} {P : PhasePrice T} {M : T} {m L W : ℝ}
    (hL : 0 ≤ L)
    (hupper : rectanglePrice P M L W ≤ (L + Real.sqrt (L^2 + W^2)) * m)
    (hfour : ∀ x : Fin 4 → Plane, m / 2 *
      (dist (x 0) (x 2) + dist (x 1) (x 3) + dist (x 0) (x 3) + dist (x 1) (x 2)) ≤ P M x) :
    rectanglePrice P M L W = (L + Real.sqrt (L^2 + W^2)) * m := by
  have h := hfour (rectangleSites L W)
  rw [(rectangle_vertical hL W).1, (rectangle_vertical hL W).2,
    (rectangle_cross L W).1, (rectangle_cross L W).2] at h
  exact le_antisymm hupper (le_of_eq_of_le (by unfold rectangleDiagonal; ring) h)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PolynomialOverhead
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing polynomial overheads from tensor-power inequalities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology NNReal

/-- A fixed polynomial overhead in a comparison of all positive powers
disappears at the level of exponential growth rates. -/
theorem le_of_pow_le_polynomial_mul_pow {x y : ℝ} (hy : 0 ≤ y) (L : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → x ^ m ≤ ((m : ℝ) + 1) ^ L * y ^ m) : x ≤ y := by
  by_contra! hxy
  have hx := hy.trans_lt hxy
  have hr := tendsto_pow_const_mul_const_pow_of_lt_one L (div_nonneg hy hx.le)
    ((div_lt_one hx).2 hxy)
  have hlim : Tendsto (fun m : ℕ => (2 : ℝ) ^ L * ((m : ℝ) ^ L * (y / x) ^ m))
      atTop (𝓝 0) := by simpa using hr.const_mul ((2 : ℝ) ^ L)
  have hone : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : ((m : ℝ) + 1) ^ L ≤ (2 * (m : ℝ)) ^ L :=
      pow_le_pow_left₀ (by positivity) (by linarith) L
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (pow_pos hx _), one_mul,
      ← mul_assoc, ← mul_pow]
    exact (h m hm).trans (mul_le_mul_of_nonneg_right hp (pow_nonneg hy _)))
  norm_num at hone

/-- The growth-rate comparison in nonnegative reals. -/
theorem nnreal_le_of_pow_le_polynomial_mul_pow {x y : ℝ≥0} (L : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → x ^ m ≤ ((m : ℝ≥0) + 1) ^ L * y ^ m) : x ≤ y := by
  apply NNReal.coe_le_coe.mp
  apply le_of_pow_le_polynomial_mul_pow y.2 L
  intro m hm
  exact_mod_cast h m hm

/-- A uniformly bounded error between all natural multiples forces equality. -/
theorem eq_of_nat_mul_close {a b C : ℝ}
    (h : ∀ m : ℕ, |(m : ℝ) * (a - b)| ≤ C) : a = b := by
  by_contra hab
  obtain ⟨m, hm⟩ := exists_lt_nsmul (abs_pos.mpr (sub_ne_zero.mpr hab)) C
  rw [nsmul_eq_mul] at hm
  have hbound := h m
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hbound
  exact hm.not_ge hbound

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_DimensionLaw
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Logarithmic dependence on wire dimension

Restricting a wire to fewer labels is monotone, and tensoring wires multiplies
the number of labels. Comparing powers with consecutive powers of two then
determines every positive-dimensional value from the binary wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Every nondecreasing wire price that adds on products of positive dimensions
equals its binary price times the logarithm of the dimension. -/
theorem dimension_price_eq_logb {p : ℕ → ℝ} (hmono : ∀ i j, 0 < i → i ≤ j → p i ≤ p j)
    (hone : p 1 = 0) (hmul : ∀ i j, 0 < i → 0 < j → p (i * j) = p i + p j)
    {q : ℕ} (hq : 0 < q) : p q = p 2 * Real.logb 2 q := by
  have hp (i : ℕ) (hi : 0 < i) (n : ℕ) : p (i ^ n) = n * p i := by
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hmul _ _ (pow_pos hi _) hi, ih, Nat.cast_succ, add_mul, one_mul]
  have hp2 : 0 ≤ p 2 := by simpa [hone] using hmono 1 2 (by decide) (by decide)
  have happrox (k : ℕ) : k * p q ≤ k * (p 2 * Real.logb 2 q) + p 2 ∧
      k * (p 2 * Real.logb 2 q) ≤ k * p q + p 2 := by
    let b := Nat.log 2 (q ^ k)
    have hlo : 2 ^ b ≤ q ^ k := Nat.pow_log_le_self _ (pow_pos hq _).ne'
    have hhi : q ^ k ≤ 2 ^ (b + 1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    have hplo := hmono _ _ (pow_pos (by decide : 0 < 2) _) hlo
    have hphi := hmono _ _ (pow_pos hq _) hhi
    rw [hp _ (by decide) _, hp _ hq _] at hplo
    rw [hp _ hq _, hp _ (by decide) _, Nat.cast_add_one] at hphi
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (2 : ℝ) ^ b) (by exact_mod_cast hlo : (2 : ℝ)^b ≤ (q : ℝ)^k)
    have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (q : ℝ)^k) (by exact_mod_cast hhi : (q : ℝ)^k ≤ (2 : ℝ)^(b+1))
    simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Nat.cast_add_one, mul_one] at hl hu
    constructor <;> nlinarith only [hphi, hplo, mul_le_mul_of_nonneg_left hl hp2,
      mul_le_mul_of_nonneg_left hu hp2]
  apply eq_of_nat_mul_close (C := p 2)
  intro k
  rw [abs_le, mul_sub]
  obtain ⟨hu, hl⟩ := happrox k
  constructor <;> linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_NatSpectralExponent
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural diagonal evaluations

Monotonicity on positive integer diagonals and multiplicativity force their
evaluation to be a single power, determined by the binary diagonal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real
open scoped NNReal

variable {A : Type*} [Semiring A] (v : A →* ℝ≥0)
  (hmono : ∀ {a b : ℕ}, 0 < a → a ≤ b → v (a : A) ≤ v (b : A))

include hmono in
theorem spectral_natCast_one_le (n : ℕ) (hn : 0 < n) : 1 ≤ v (n : A) := by
  simpa using hmono (a := 1) (b := n) (by decide) hn

include hmono in
private theorem spectral_natCast_logb_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    logb 2 (v (a : A)) ≤ logb 2 (v (b : A)) :=
  logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast zero_lt_one.trans_le (spectral_natCast_one_le v hmono a ha))
    (by exact_mod_cast hmono ha hab)

include hmono in
/-- The logarithmic price of the `n`-diagonal is the binary price times
`log₂ n`. -/
theorem spectral_natCast_logb (n : ℕ) (hn : 0 < n) :
    logb 2 (v (n : A)) = logb 2 (v (2 : A)) * logb 2 n := by
  refine dimension_price_eq_logb (p := fun i => logb 2 (v (i : A)))
    (fun _ _ => spectral_natCast_logb_mono v hmono) (by simp) ?_ hn
  intro i j hi hj
  have hpos {k : ℕ} (hk : 0 < k) : (v (k : A) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (spectral_natCast_one_le v hmono k hk)).ne'
  rw [Nat.cast_mul, map_mul, NNReal.coe_mul, logb_mul (hpos hi) (hpos hj)]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorSemiring
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The semiring of tensors up to mutual restriction

The sites, coefficient semiring, and finite coordinate spaces at each site
are arbitrary. Addition is the block direct sum and multiplication is the
tensor product grouped at each site. Both operations preserve local restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

noncomputable section

variable [Nonempty I]

omit [Nonempty I] in
/-- Both arguments of block direct sum are monotone under restriction. -/
theorem add_mono {X Y U V : TensorClass.{v} I K} (h : X ≤ Y) (g : U ≤ V) :
    X + U ≤ Y + V := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  induction U using Quotient.inductionOn
  induction V using Quotient.inductionOn
  exact restrict_sum h g

omit [Nonempty I] in
/-- Both arguments of tensor product are monotone under restriction. -/
theorem mul_mono {X Y U V : TensorClass.{v} I K} (h : X ≤ Y) (g : U ≤ V) :
    X * U ≤ Y * V := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  induction U using Quotient.inductionOn
  induction V using Quotient.inductionOn
  exact Raw.mul_restricts h g

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Nonzero
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Nonzero tensors up to restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} [Fintype I] {K : Type w}

section Semiring

variable [CommSemiring K]

/-- The zero tensor is a restriction of every tensor. -/
theorem zero_le_tensor [Nonempty I] (X : TensorClass.{v} I K) : 0 ≤ X := by
  induction X using Quotient.inductionOn with
  | h x =>
    change (Raw.zero I K).Restricts x
    refine ⟨fun _ _ _ => 0, fun y => ?_⟩
    exact (y (Classical.arbitrary I)).elim

end Semiring

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_RawLogPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scaled logarithmic prices on finite-site tensor classes

A nonzero field tensor restricts to the scalar unit, so every normalized point takes
values in `{0} ∪ [1,∞)`. Lean's convention `log 0 = 0` therefore extends a log
price monotonically to the zero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))

/-- The positivity needed when taking the logarithm of a nonzero tensor. -/
theorem one_le_raw_spectralValue (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ φ.val (ofRaw X) :=
  one_le_spectral_value φ (X.one_restricts_of_nonzero h)

/-- The zero tensor has price zero. -/
theorem rawLogPrice_zero (c : ℝ) (X : Raw.{v} I K) (h : X.coeff = 0) :
    rawLogPrice φ c X = 0 := by
  simp [rawLogPrice, (ofRaw_eq_zero_iff X).mpr h, φ.property.1]

/-- At a nonnegative scale every tensor has nonnegative price. -/
theorem rawLogPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (X : Raw.{v} I K) :
    0 ≤ rawLogPrice φ c X := by
  by_cases h : X.coeff = 0
  · rw [rawLogPrice_zero φ c X h]
  · apply mul_nonneg hc (Real.logb_nonneg (by norm_num) _)
    exact_mod_cast one_le_raw_spectralValue φ X h

/-- Scaled log price respects the actual local-matrix restriction preorder,
including when a restriction annihilates the input. -/
theorem rawLogPrice_mono {c : ℝ} (hc : 0 ≤ c) {X Y : Raw.{v} I K}
    (h : X.Restricts Y) : rawLogPrice φ c X ≤ rawLogPrice φ c Y := by
  by_cases hX : X.coeff = 0
  · rw [rawLogPrice_zero φ c X hX]
    exact rawLogPrice_nonneg φ hc _
  · apply mul_le_mul_of_nonneg_left _ hc
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X hX)
    · exact_mod_cast φ.property.2.2.2.2 (ofRaw X) (ofRaw Y) h

/-- Multiplicativity of a normalized point gives additivity of price on nonzero
tensor factors. -/
theorem rawLogPrice_mul (c : ℝ) (X Y : Raw.{v} I K)
    (hX : X.coeff ≠ 0) (hY : Y.coeff ≠ 0) :
    rawLogPrice φ c (X.mul Y) = rawLogPrice φ c X + rawLogPrice φ c Y := by
  have pos (T : Raw.{v} I K) (h : T.coeff ≠ 0) : (φ.val (ofRaw T) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (one_le_raw_spectralValue φ T h)).ne'
  simp only [rawLogPrice, ofRaw_mul, φ.property.2.2.2.1, NNReal.coe_mul,
    Real.logb_mul (pos X hX) (pos Y hY), mul_add]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_DiagonalEmbedding
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Embedding the labels of a diagonal tensor -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe u v w

variable (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [CommSemiring K]
variable {α β : Type v} [Fintype α] [Fintype β]

/-- Coordinate projections at every site restrict a diagonal to an embedded label set. -/
theorem diagonal_restricts_of_embedding (e : α ↪ β) :
    (diagonal I K α).Restricts (diagonal I K β) := by
  classical
  unfold Restricts diagonal
  refine ⟨fun _ a b => if b = e a then 1 else 0, fun x => ?_⟩
  simp_rw [Fintype.prod_boole]
  have heq (y : I → β) : (∀ i, y i = e (x i)) ↔ y = fun i => e (x i) :=
    funext_iff.symm
  simp only [heq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, if_true]
  let i₀ : I := Classical.choice inferInstance
  rw [Finset.sum_eq_single (x i₀), Finset.sum_eq_single (e (x i₀))]
  · simp [funext_iff]
  · intro b _ hb
    exact ite_eq_right fun h => (hb (congrFun h i₀).symm).elim
  · simp
  · intro a _ ha
    exact ite_eq_right fun h => (ha (congrFun h i₀).symm).elim
  · simp

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralSpace
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices of tensors placed in a metric space

Each tensor has one finite-dimensional coordinate space per index. A map of the
indices groups all factors in each fiber at one site, including the scalar slot
of an empty fiber. Thus prices indexed by arbitrary lists of sites also handle
collisions, relabelings and insertion of trivial slots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
section

open SiteTensor

namespace SpectralPlacementPrices

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

/-- On an injective placement with at least two sites the diagonal normalization
is strictly positive. -/
theorem diagonal_pos {Y : Type*} [MetricSpace Y] (P : SpectralPlacementPrices K Y)
    {I : Type} [Fintype I] [Nontrivial I] (x : I ↪ Y) :
    0 < P.price (Raw.diagonal I K (Fin 2)) x := by
  obtain ⟨i, j, hne⟩ := exists_pair_ne I
  exact (dist_pos.mpr (x.injective.ne hne)).trans_le (P.dist_le_diagonal x i j)

/-- For any map to a fixed finite set of distinct sites, a single spectral
point computes the prices of every tensor after its indices are grouped at
those sites. The number of tensor indices and their multiplicities can vary. -/
theorem normalized_group {Y : Type*} [MetricSpace Y] (P : SpectralPlacementPrices K Y)
    {J : Type} [Fintype J] [Nontrivial J] (y : J ↪ Y) :
    ∃ φ : normalizedSpectrum (fun a b : TensorClass.{0} J K => a ≤ b),
      0 < P.price (Raw.diagonal J K (Fin 2)) y ∧
      ∀ {I : Type} [Fintype I] (σ : I → J) (T : Raw.{0} I K), T.coeff ≠ 0 →
        P.price T (y ∘ σ) = P.price (Raw.diagonal J K (Fin 2)) y *
          Real.logb 2 (φ.val (ofRaw (T.group σ)) : ℝ) := by
  obtain ⟨φ, hφ⟩ := P.normalized y
  refine ⟨φ, P.diagonal_pos y, ?_⟩
  intro I _ σ T hT
  exact (P.group T σ y).trans (hφ _ ((T.group_ne_zero_iff σ).2 hT))

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_TensorGrouping
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping placed tensors on restriction classes

Even with unoccupied sites, grouping commutes with tensor products and is
monotone for restriction. Applied to a diagonal of arbitrary label dimension,
any normalized spectral point therefore evaluates a power of that dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

universe v u u' w
variable {I : Type u} {J : Type u'} {K : Type w} [Fintype I] [Fintype J] [CommSemiring K]

section Logarithms

variable {A B : Type} {F : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} B F → _ → Prop))

/-- A grouped diagonal, including a wire with arbitrary endpoints, has log price
equal to its binary price times the base-two logarithm of its dimension. -/
theorem rawLogPrice_group_diagonal (σ : A → B) (c : ℝ) {α : Type} [Fintype α] [Nonempty α] :
    rawLogPrice φ c ((Raw.diagonal A F α).group σ) =
      rawLogPrice φ c ((Raw.diagonal A F (Fin 2)).group σ) * Real.logb 2 (Fintype.card α) := by
  let v : TensorClass.{0} A F →* ℝ≥0 := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (groupMulHom σ)
  have hv : ∀ {m n : ℕ}, 0 < m → m ≤ n → v m ≤ v n := by
    intro m n _ h
    apply φ.property.2.2.2.2
    apply groupClass_mono σ
    rw [← ofRaw_diagonal_fin_eq_natCast A F m, ← ofRaw_diagonal_fin_eq_natCast A F n]
    exact Raw.diagonal_restricts_of_embedding A F (Fin.castLEEmb h)
  have h := spectral_natCast_logb v hv (Fintype.card α) Fintype.card_pos
  have eval (β : Type) [Fintype β] : φ.val (ofRaw ((Raw.diagonal A F β).group σ)) =
      v (Fintype.card β : TensorClass.{0} A F) := by
    rw [← ofRaw_diagonal_eq_natCast A F β]
    rfl
  rw [rawLogPrice, rawLogPrice, eval α, eval (Fin 2), Fintype.card_fin, Nat.cast_ofNat, h, mul_assoc]

end Logarithms
end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhasePrice
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_empty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral placement of a controlled phase

The input and output copies of the row label occupy legs 0 and 2.
The two copies of the column label occupy legs 1 and 3. At coincident
positions the spectral placement groups the corresponding coordinate spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {R C S D : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype D]

omit [Fintype R] [Fintype C] in
private theorem phaseEntry_flip (M : Matrix R C K) (r r' : R) (c c' : C) :
    phaseEntry M r' c' r c = phaseEntry M r c r' c' := by
  by_cases hr : r = r' <;> by_cases hc : c = c' <;> simp_all [phaseEntry, eq_comm]

theorem phaseRaw_coeff (M : Matrix R C K) (z : ∀ i, phaseLeg R C i) :
    (phaseRaw M).coeff z = phaseEntry M (z 0) (z 1) (z 2) (z 3) := by
  exact phaseEntry_flip M _ _ _ _

theorem phaseRaw_coeff_ne_zero {M : Matrix R C K} : (phaseRaw M).coeff ≠ 0 ↔ M ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    ext r c
    change M r c = (0 : K)
    have he := congrFun h (phaseCoordinates r c r c)
    change phaseEntry M r c r c = 0 at he
    simpa only [phaseEntry, eq_self, and_self, ite_true, if_true] using he
  · rintro rfl
    funext z
    change (phaseRaw (0 : Matrix R C K)).coeff (show ∀ i, phaseLeg R C i from z) = 0
    rw [phaseRaw_coeff]
    change (if z 0 = z 2 ∧ z 1 = z 3 then (0 : K) else 0) = 0
    exact ite_self _

section Placement

variable {I X : Type} [Fintype I] [Nonempty I] [MetricSpace X]

/-- Either all legs are at a single site or one normalized spectral point
on the original labels computes every tensor after identifying co-located sites. -/
theorem placed_price_normalized_or_collapsed (P : SpectralPlacementPrices K X) (x : I → X) :
    (∀ T : Raw.{0} I K, P.price T x = 0) ∨
      ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ), 0 < c ∧
        ∀ T : Raw.{0} I K, P.price T x = rawLogPrice φ c T := by
  classical
  let J := Set.range x
  let σ : I → J := Set.rangeFactorization x
  let y : J ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  cases subsingleton_or_nontrivial J with
  | inl h =>
    left
    let i₀ : I := Classical.arbitrary I
    have he : x = fun _ ↦ x i₀ := funext fun i ↦ congrArg y (h.elim (σ i) (σ i₀))
    exact fun T ↦ he ▸ P.collapsed T (x i₀)
  | inr h =>
    right
    let : Fintype J := Fintype.ofFinite _
    obtain ⟨φ, hpos, hφ⟩ := P.normalized_group y
    refine ⟨groupSpectralPoint σ Set.rangeFactorization_surjective φ, _, hpos, ?_⟩
    intro T
    by_cases hT : T.coeff = 0
    · rw [P.zero_tensor T hT, rawLogPrice_zero _ _ _ hT]
    · exact hφ σ T hT

theorem placed_price_mono (P : SpectralPlacementPrices K X) (x : I → X)
    {T S : Raw.{0} I K} (h : T.Restricts S) : P.price T x ≤ P.price S x := by
  rcases placed_price_normalized_or_collapsed P x with hc | ⟨φ, c, hc, he⟩
  · simp only [hc, le_refl]
  · rw [he, he]; exact rawLogPrice_mono φ hc.le h

theorem placed_price_class_eq (P : SpectralPlacementPrices K X) (x : I → X)
    {T S : Raw.{0} I K} (h : ofRaw T = ofRaw S) : P.price T x = P.price S x :=
  le_antisymm (placed_price_mono P x (ofRaw_eq_iff.mp h).1)
    (placed_price_mono P x (ofRaw_eq_iff.mp h).2)

theorem placed_price_mul (P : SpectralPlacementPrices K X) (x : I → X)
    (T S : Raw.{0} I K) (hT : T.coeff ≠ 0) (hS : S.coeff ≠ 0) :
    P.price (T.mul S) x = P.price T x + P.price S x := by
  rcases placed_price_normalized_or_collapsed P x with hc | ⟨φ, c, _, he⟩
  · simp [hc]
  · rw [he, he, he, rawLogPrice_mul φ c T S hT hS]

end Placement

omit [Fintype R] [Fintype C] [Fintype S] [Fintype D] in
private theorem phaseEntry_submatrix (M : Matrix R C K) (r : S ≃ R) (c : D ≃ C)
    (s t : S) (d e : D) :
    phaseEntry (M.submatrix r c) s d t e = phaseEntry M (r s) (c d) (r t) (c e) := by
  simp [phaseEntry]

/-- Independent permutations or reindexings of each of the two matrix labels
act by basis changes at all four sites. -/
theorem ofRaw_phaseRaw_submatrix (M : Matrix R C K) (r : S ≃ R) (c : D ≃ C) :
    ofRaw (phaseRaw (M.submatrix r c)) = ofRaw (phaseRaw M) := by
  let e := fourLegs (F := fun i ↦ phaseLeg S D i ≃ phaseLeg R C i) r c r c
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro z
  change phaseEntry (M.submatrix r c) (z 2) (z 3) (z 0) (z 1) =
    phaseEntry M (r (z 2)) (c (z 3)) (r (z 0)) (c (z 1))
  exact phaseEntry_submatrix M r c _ _ _ _

open scoped Kronecker

omit [Fintype R] [Fintype C] [Fintype S] [Fintype D] in
private theorem phaseEntry_kronecker (M : Matrix R C K) (N : Matrix S D K)
    (r r' : R × S) (c c' : C × D) :
    phaseEntry (M ⊗ₖ N) r c r' c' = phaseEntry M r.1 c.1 r'.1 c'.1 * phaseEntry N r.2 c.2 r'.2 c'.2 := by
  simp only [phaseEntry, Prod.ext_iff, Matrix.kroneckerMap_apply]
  split_ifs <;> simp_all

/-- The phase of a Kronecker product is the sitewise tensor product, with
paired coordinate labels in each of the four local spaces. -/
theorem ofRaw_phaseRaw_kronecker (M : Matrix R C K) (N : Matrix S D K) :
    ofRaw (phaseRaw (M ⊗ₖ N)) = ofRaw (phaseRaw M) * ofRaw (phaseRaw N) := by
  rw [← ofRaw_mul]
  let e := fourLegs (F := fun i ↦ phaseLeg (R × S) (C × D) i ≃
    phaseLeg R C i × phaseLeg S D i) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro z
  change phaseEntry (M ⊗ₖ N) (z 2) (z 3) (z 0) (z 1) =
    phaseEntry M (z 2).1 (z 3).1 (z 0).1 (z 1).1 * phaseEntry N (z 2).2 (z 3).2 (z 0).2 (z 1).2
  exact phaseEntry_kronecker M N _ _ _ _

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ZariskiCurve
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specialization of polynomial tensor coordinates

Each polynomial equation vanishing on a punctured affine polynomial curve
over an infinite field also vanishes at its specialization to zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {K ι : Type*} [Field K]

theorem subset_affineZariskiClosure (S : Set (ι → K)) : S ⊆ affineZariskiClosure S :=
  fun x hx _ hp ↦ hp x hx

@[simp] theorem affineZariskiClosure_idem (S : Set (ι → K)) :
    affineZariskiClosure (affineZariskiClosure S) = affineZariskiClosure S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_affineZariskiClosure _)

/-- Substitution into a polynomial equation transports vanishing along any
polynomial map of affine coordinate spaces. -/
theorem mapsTo_affineZariskiClosure_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (affineZariskiClosure S)
      (affineZariskiClosure T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)

/-- Fixed coordinate scalings preserving a set also preserve its closure. -/
theorem mapsTo_affineZariskiClosure_of_mul (s : ι → K) {S : Set (ι → K)}
    (hs : Set.MapsTo (fun x i ↦ s i * x i) S S) :
    Set.MapsTo (fun x i ↦ s i * x i) (affineZariskiClosure S) (affineZariskiClosure S) := by
  let f (i : ι) : MvPolynomial ι K := MvPolynomial.C (s i) * MvPolynomial.X i
  have heval (x : ι → K) (i : ι) : MvPolynomial.eval x (f i) = s i * x i := by simp [f]
  simpa only [heval] using mapsTo_affineZariskiClosure_of_polynomial f (S := S) (T := S)
    (by simpa only [heval] using hs)

/-- A polynomial curve contained in `S` away from zero specializes to a point
of its Zariski closure. This also applies to curves arising from local Laurent
weights when their total exponents on the support are nonnegative. -/
theorem polynomialCurve_zero_mem_affineZariskiClosure [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ affineZariskiClosure S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PowerSpan
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Powers of tensors in an affine Zariski closure

A linear functional of the coefficients of an `n`th tensor power is a
polynomial in the original coefficients. The powers of points of a Zariski
closure therefore lie in the span of the powers of the original points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {K ι : Type*} [Field K]

/-- Every linear subspace of a finite-dimensional coordinate space is affine
Zariski closed. -/
theorem affineZariskiClosure_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    affineZariskiClosure (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_affineZariskiClosure _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy

/-- Membership in the affine Zariski closure preserves linear-span constraints
on the coordinates of each tensor power. -/
theorem coordinatePower_mem_span_of_closure [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ affineZariskiClosure S) (n : ℕ) :
    coordinatePower n x ∈ Submodule.span K (coordinatePower n '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K (coordinatePower n '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = coordinatePower n y w := by
    simp [f, coordinatePower]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_affineZariskiClosure_of_polynomial f hm hx
  simp only [affineZariskiClosure_submodule, heval] at hh
  exact hh

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PowerSpanDimension
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A polynomial dimension bound for the span of coordinate powers

Each tensor power is constant on words with the same histogram. Pullback
from the space of functions of the histogram consequently bounds the
dimension of the power span over any field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {K ι : Type*} [Field K] [Fintype ι]

/-- The powers of a set of tensors span a space of dimension polynomial in
the degree; the number of coordinate indices is fixed. -/
theorem coordinatePower_span_finrank_le (n : ℕ) (S : Set (ι → K)) :
    Module.finrank K (Submodule.span K (coordinatePower n '' S)) ≤ (n+1) ^ Fintype.card ι := by
  classical
  let W := Fin n → ι
  let H := ι → Fin (n+1)
  let hist (w : W) (i : ι) : Fin (n+1) := ⟨(Finset.univ.filter (w · = i)).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le Finset.univ (w · = i))⟩
  let pull : (H → K) →ₗ[K] W → K :=
    { toFun := fun f w ↦ f (hist w)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : Submodule.span K (coordinatePower n '' S) ≤ LinearMap.range pull := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    refine ⟨fun a ↦ ∏ i, x i ^ (a i : ℕ), ?_⟩
    ext w
    simpa only [pull, hist, coordinatePower, LinearMap.coe_mk, AddHom.coe_mk, Finset.prod_const]
      using Finset.prod_fiberwise' Finset.univ w x
  calc
    _ ≤ Module.finrank K (LinearMap.range pull) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K (H → K) := pull.finrank_range_le
    _ = _ := by simp [H]

/-- One bounded family of tensors from the original set spans all of its
coordinate powers of a prescribed degree. -/
theorem exists_finset_coordinatePower_span (n : ℕ) (S : Set (ι → K)) :
    ∃ s : Finset (ι → K), (s : Set (ι → K)) ⊆ S ∧ s.card ≤ (n+1) ^ Fintype.card ι ∧
      Submodule.span K (coordinatePower n '' (s : Set (ι → K))) =
        Submodule.span K (coordinatePower n '' S) := by
  classical
  obtain ⟨v, hv, hsp, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (coordinatePower n '' S)
  choose f hf heq using hv
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rintro _ hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hf i
  · apply (Finset.card_image_le).trans
    simpa using coordinatePower_span_finrank_le n S
  · refine Eq.trans ?_ hsp
    congr 1
    ext p
    simp [heq]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GroupedPower
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor powers in a fixed coordinate representation

Grouping the `n` copies of each local leg identifies a coordinate tensor
power with the `n`th power in the tensor semiring of finite-site tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]

/-- The value of the grouped tensor power in the tensor semiring. -/
theorem ofRaw_groupedPower (n : ℕ) (T : (∀ i, A i) → K) :
    ofRaw (I := I) (K := K) ⟨fun i ↦ Fin n → A i, fun _ ↦ inferInstance, groupedPower n T⟩ =
      ofRaw (⟨A, inferInstance, T⟩ : Raw I K) ^ n := by
  classical
  induction n with
  | zero =>
    rw [pow_zero]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i ↦ Equiv.equivPUnit (Fin 0 → A i))
    intro x
    change ∏ j : Fin 0, T (fun i ↦ x i j) = 1
    simp
  | succ n ih =>
    rw [pow_succ', ← ih, ← ofRaw_mul]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i ↦ (Fin.consEquiv (fun _ : Fin (n + 1) ↦ A i)).symm)
    intro x
    exact Fin.prod_univ_succ (fun j ↦ T (fun i ↦ x i j))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PriceOrdinary
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral price of an ordinary sum

For a normalized spectral point on the occupied sites, restriction
monotonicity and direct-sum additivity bound the value of the sum by the
sum of the values. Taking logarithms selects one nonzero summand.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal

namespace SiteTensor

/-- The local map at each site adds its two direct-sum blocks. Applying all
these maps to a tensor direct sum gives ordinary addition in the fixed format. -/
theorem ordinary_add_restricts {I K : Type*} [Fintype I] [CommSemiring K]
    {A : I → Type*} [∀ i, Fintype (A i)] (T U : (∀ i, A i) → K) :
    Crossing.IsRestriction (T + U) (sumCoeff T U) := by
  classical
  let fold (i : I) (a : A i) (s : A i ⊕ A i) : K := if Sum.elim id id s = a then 1 else 0
  refine ⟨fold, fun x => ?_⟩
  simp only [sumCoeff, add_mul, Finset.sum_add_distrib, Pi.add_apply]
  rw [sum_pushCoeff_mul, sum_pushCoeff_mul]
  have elim (V : (∀ i, A i) → K) :
      (∑ a, V a * ∏ i, (if a i = x i then (1 : K) else 0)) = V x := by
    simp_rw [Fintype.prod_boole]
    simp [← funext_iff, mul_ite]
  exact congrArg₂ (· + ·) (elim T).symm (elim U).symm

universe v
noncomputable section

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {A : I → Type v} [∀ i, Fintype (A i)]

/-- Local block addition also gives a restriction from a finite direct sum. -/
theorem ordinary_sum_le {J : Type*} [Fintype J] (T : J → (∀ i, A i) → K) :
    ofCoeffs (∑ j, T j) ≤ ∑ j, ofCoeffs (T j) := by
  classical
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (ofRaw_le_iff.mpr (ordinary_add_restricts _ _)).trans (add_mono le_rfl ih)

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

theorem coeffValue_one_le {T : (∀ i, A i) → K} (h : T ≠ 0) : 1 ≤ coeffValue φ T := by
  have hle : (1 : TensorClass.{v} I K) ≤ ofCoeffs T :=
    ofRaw_le_iff.mpr (Crossing.unit_restricts_of_nonzero h)
  simpa [coeffValue, φ.2.2.1] using φ.2.2.2.2.2 _ _ hle

theorem ordinary_sum_value_le {J : Type*} [Fintype J] (T : J → (∀ i, A i) → K) :
    coeffValue φ (∑ j, T j) ≤ ∑ j, coeffValue φ (T j) := by
  have h := φ.2.2.2.2.2 _ _ (ordinary_sum_le T)
  change coeffValue φ (∑ j, T j) ≤ normalizedSpectrum.toRingHom φ (∑ j, ofCoeffs (T j)) at h
  rw [map_sum] at h
  exact h

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ScalarRestriction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absorbing a scalar in one tensor leg -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {I K : Type*} [Fintype I] [Nonempty I] [CommSemiring K]
  {A : I → Type*} [∀ i, Fintype (A i)]

/-- Scaling the identity matrix at one site realizes a scalar multiple as a
restriction. The scalar may be zero. -/
theorem scalar_mul_restricts (c : K) (T : (∀ i, A i) → K) :
    Crossing.IsRestriction (c • T) T := by
  classical
  let i₀ := Classical.arbitrary I
  refine ⟨fun i y x ↦ if x = y then (if i = i₀ then c else 1) else 0, fun x ↦ ?_⟩
  simp_rw [Fintype.prod_ite_zero]
  simp [← funext_iff, mul_ite, mul_comm]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpanValue
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral evaluation on finite linear spans and tensor powers

A scalar coefficient can be absorbed at one site. Thus a linear combination
has spectral value at most the sum of the spectral values of its generators,
independently of the field coefficients. Powers evaluate multiplicatively.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

open scoped NNReal

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

theorem coeffValue_smul_le (c : K) (T : (∀ i, A i) → K) :
    coeffValue φ (c • T) ≤ coeffValue φ T :=
  φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (scalar_mul_restricts c T))

/-- The number of generators controls the spectral cost of any point in their span. -/
theorem coeffValue_span_le {J : Type*} [Fintype J] (U : J → (∀ i, A i) → K)
    {T : (∀ i, A i) → K} (hT : T ∈ Submodule.span K (Set.range U))
    {B : ℝ≥0} (hB : ∀ j, coeffValue φ (U j) ≤ B) :
    coeffValue φ T ≤ Fintype.card J * B := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hT
  calc
    _ ≤ ∑ j, coeffValue φ (c j • U j) := ordinary_sum_value_le φ _
    _ ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ ↦ (coeffValue_smul_le φ _ _).trans (hB j)
    _ = _ := by simp

/-- Grouped powers evaluate as powers at every point of the tensor spectrum. -/
theorem coeffValue_groupedPower (n : ℕ) (T : (∀ i, A i) → K) :
    coeffValue φ (groupedPower n T) = coeffValue φ T ^ n := by
  change normalizedSpectrum.toRingHom φ (ofRaw _) = normalizedSpectrum.toRingHom φ (ofRaw _) ^ n
  rw [ofRaw_groupedPower, map_pow]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralSublevels
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Zariski closed sublevels of finite-site spectral values

For finitely many sites in a fixed format, the degree-`n` powers of points
of a set lie in the span of a polynomial number of powers of its members.
The span includes the powers of all points in its Zariski closure. Taking
`n`th roots eliminates the polynomial factor in the spectral evaluation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- A fixed-format spectral value bound on a set persists on its Zariski
closure. This holds for the points of the actual restriction-class semiring. -/
theorem coeffValue_le_of_mem_closure {S : Set ((∀ i, A i) → K)} {T : (∀ i, A i) → K}
    (hT : T ∈ affineZariskiClosure S) {b : ℝ≥0} (hb : ∀ Y ∈ S, coeffValue φ Y ≤ b) :
    coeffValue φ T ≤ b := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card (∀ i, A i))
  intro n _
  obtain ⟨s, hs, hcard, hspan⟩ := exists_finset_coordinatePower_span n S
  have hmem := coordinatePower_mem_span_of_closure hT n
  rw [← hspan] at hmem
  let U (y : s) := groupedPower n y.val
  let regroup : ((Fin n → ∀ i, A i) → K) →ₗ[K] ((∀ i, Fin n → A i) → K) :=
    { toFun := fun f x ↦ f (fun j i ↦ x i j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : Submodule.span K (coordinatePower n '' (s : Set _)) ≤
      (Submodule.span K (Set.range U)).comap regroup := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
  have hgroup : groupedPower n T ∈ Submodule.span K (Set.range U) := hle hmem
  calc
    _ = coeffValue φ (groupedPower n T) := (coeffValue_groupedPower φ n T).symm
    _ ≤ (s.card : ℝ≥0) * b ^ n := by
      have hv (y : s) : coeffValue φ (U y) ≤ b ^ n := by
        rw [show U y = groupedPower n y.val from rfl, coeffValue_groupedPower]
        exact pow_le_pow_left' (hb y (hs y.property)) _
      simpa only [Fintype.card_coe] using coeffValue_span_le φ U hgroup hv
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Closure of scaled base-two log-price sublevels at nonzero tensors,
including the collapsed price of scale zero. -/
theorem logPrice_le_of_mem_closure {S : Set ((∀ i, A i) → K)} {T : (∀ i, A i) → K}
    (hT : T ∈ affineZariskiClosure S) (hne : T ≠ 0) {c b : ℝ} (hc : 0 ≤ c)
    (hb : ∀ Y ∈ S, Y ≠ 0 → c * Real.logb 2 (coeffValue φ Y : ℝ) ≤ b) :
    c * Real.logb 2 (coeffValue φ T : ℝ) ≤ b := by
  have hpos {Y : (∀ i, A i) → K} (hY : Y ≠ 0) : 0 < (coeffValue φ Y : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le (coeffValue_one_le φ hY)
  rcases hc.eq_or_lt with rfl | hc
  · simp only [zero_mul] at hb ⊢
    by_contra! h
    have hz : coeffValue φ T ≤ 0 := coeffValue_le_of_mem_closure φ hT (by
      intro Y hY
      by_cases h0 : Y = 0
      · simp [h0]
      · exact False.elim (h.not_ge (hb Y hY h0)))
    exact (not_lt_of_ge hz) (zero_lt_one.trans_le (coeffValue_one_le φ hne))
  · let B : ℝ≥0 := ⟨(2 : ℝ) ^ (b / c), Real.rpow_nonneg (by norm_num) _⟩
    have bound (Y : (∀ i, A i) → K) (hY : Y ≠ 0) :
        c * Real.logb 2 (coeffValue φ Y : ℝ) ≤ b ↔ coeffValue φ Y ≤ B := by
      rw [mul_comm, ← le_div_iff₀ hc, Real.logb_le_iff_le_rpow (by norm_num) (hpos hY)]
      rfl
    apply (bound T hne).mpr (coeffValue_le_of_mem_closure φ hT ?_)
    intro Y hY
    by_cases h0 : Y = 0
    · simp [h0]
    · exact (bound Y h0).mp (hb Y hY h0)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralDiagonal
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The binary diagonal price on occupied sites

A finite site set is enumerated by `Fin S.card` to allow arbitrary ambient
universes. Grouping repeated labels onto their occupied sites preserves its
binary diagonal class because surjective grouping is a semiring homomorphism.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SpectralPlacementPrices

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X)

/-- On an injective placement equivalent nonzero tensors have equal prices. -/
theorem price_eq_of_class_eq {I : Type} [Fintype I] [Nonempty I] (p : I ↪ X)
    {T V : Raw.{0} I K} (he : ofRaw T = ofRaw V) : P.price T p = P.price V p := by
  cases subsingleton_or_nontrivial I with
  | inl hs =>
    let i : I := Classical.choice inferInstance
    have e : (p : I → X) = fun _ ↦ p i := funext (fun j ↦ congrArg p (Subsingleton.elim j i))
    rw [e, P.collapsed, P.collapsed]
  | inr ht =>
    by_cases hT : T.coeff = 0
    · have hV := (ofRaw_eq_zero_iff V).mp (he.symm.trans ((ofRaw_eq_zero_iff T).mpr hT))
      rw [P.zero_tensor T hT, P.zero_tensor V hV]
    · have hV : V.coeff ≠ 0 := fun h ↦ hT ((ofRaw_eq_zero_iff T).mp
        (he.trans ((ofRaw_eq_zero_iff V).mpr h)))
      obtain ⟨φ, hφ⟩ := P.normalized p
      rw [hφ T hT, hφ V hV, he]

/-- The price of the binary full diagonal on any nonempty list of labels
depends only on the occupied set. This includes all collisions. -/
theorem price_binaryDiagonal_eq {I : Type} [Fintype I] [Nonempty I] (p : I → X) :
    P.price (Raw.diagonal I K (Fin 2)) p = P.diagonal (Finset.univ.image p) := by
  let S := Finset.univ.image p
  have hS : S.Nonempty := Finset.univ_nonempty.image p
  let x : Fin S.card ↪ X := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let σ (i : I) := S.equivFin ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
  have hσ : Function.Surjective σ := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.equivFin.symm j).property
    refine ⟨i, S.equivFin.symm.injective ?_⟩
    exact Subtype.ext (by simpa only [σ, Equiv.symm_apply_apply] using hi)
  have hp : p = x ∘ σ := funext (fun i ↦ by simp [x, σ])
  have : Nonempty (Fin S.card) := ⟨σ (Classical.choice inferInstance)⟩
  change P.price _ p = P.diagonal S
  rw [diagonal, ite_eq_left hS, hp, P.group]
  apply P.price_eq_of_class_eq x
  change groupClass σ (ofRaw (Raw.diagonal I K (Fin 2))) = _
  rw [ofRaw_diagonal_fin_eq_natCast, ofRaw_diagonal_fin_eq_natCast]
  exact map_natCast (groupRingHom σ hσ) 2

@[simp] theorem diagonal_singleton (x : X) : P.diagonal {x} = 0 := by
  have h := P.price_binaryDiagonal_eq (fun _ : Unit ↦ x)
  rw [P.collapsed, Finset.image_const Finset.univ_nonempty] at h
  exact h.symm

theorem diagonal_pair (x y : X) : P.diagonal {x, y} = dist x y := by
  have h := P.price_binaryDiagonal_eq ![x, y]
  rw [P.wire] at h
  simpa [Finset.univ_fin2] using h.symm

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedListTensor
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral tests on the doubled list

The two column-index legs are distinct tensor sites with the same label. Pairing
the vector legs of two lists gives the four-terminal phase tensor of their Gram
matrix. The list value is subadditive, bounded by the number of columns, and has
Zariski-closed sublevels.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical BigOperators Matrix NNReal
noncomputable section

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

/-- Contracting the vector index is exactly the phase lift of the bilinear pairing. -/
theorem listRaw_pair (U : Matrix R C K) (V : Matrix R D K) (z : ∀ i, phaseLeg C D i) :
    (phaseRaw (Uᵀ * V)).coeff z =
      ∑ r, (listRaw U).coeff (listCoordinates r (z 0 : C) (z 2 : C)) *
        (listRaw V).coeff (listCoordinates r (z 1 : D) (z 3 : D)) := by
  rw [phaseRaw_coeff]
  change (if (z 0 : C) = z 2 ∧ (z 1 : D) = z 3 then (Uᵀ * V) (z 0) (z 1) else 0) =
    ∑ r, (if (z 0 : C) = z 2 then U r (z 0) else 0) *
      (if (z 1 : D) = z 3 then V r (z 1) else 0)
  generalize (z 0 : C) = a, (z 2 : C) = b, (z 1 : D) = c, (z 3 : D) = d
  change C at a b
  change D at c d
  split_ifs with h h' h'' <;> simp_all [Matrix.mul_apply]
  exact (h rfl rfl).elim

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

theorem listValue_add_le (U V : Matrix R C K) :
    listValue φ (U + V) ≤ listValue φ U + listValue φ V := by
  have hc : listCoeffs (U + V) = listCoeffs U + listCoeffs V := by
    funext z
    change (if (z 1 : C) = z 2 then U (z 0) (z 1) + V (z 0) (z 1) else 0) =
      (if (z 1 : C) = z 2 then U (z 0) (z 1) else 0) +
      (if (z 1 : C) = z 2 then V (z 0) (z 1) else 0)
    generalize (z 1 : C) = c, (z 2 : C) = d
    change C at c d
    split_ifs <;> simp
  have hr : (listRaw (U + V)).Restricts ((listRaw U).add (listRaw V)) := by
    change Crossing.IsRestriction (listCoeffs (U + V)) (sumCoeff (listCoeffs U) (listCoeffs V))
    rw [hc]
    exact ordinary_add_restricts _ _
  simpa only [listValue, ofRaw_add, φ.2.2.2.1] using φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr hr)

omit [Fintype R] in
private theorem column_sum (U : Matrix R C K) (r : R) (a b : C) :
    (if a = b then U r a else 0) =
      ∑ c : C, U r c * (if a = c then 1 else 0) * (if b = c then 1 else 0) := by
  rw [Finset.sum_eq_single b]
  · by_cases h : a = b <;> simp_all
  · intro c _ hc
    simp [hc.symm]
  · simp

omit [Fintype R] in
private theorem supported_column_sum (U : Matrix R C K) (s : Finset C)
    (hs : ∀ r c, c ∉ s → U r c = 0) (r : R) (a b : C) :
    (if a = b then U r a else 0) =
      ∑ c : s, U r c.val * (if a = c.val then 1 else 0) * (if b = c.val then 1 else 0) := by
  let f (c : C) := U r c * (if a = c then 1 else 0) * (if b = c then 1 else 0)
  rw [column_sum]
  exact (Finset.sum_subset (Finset.subset_univ s)
    (f := f) (fun c _ hc => by simp [f, hs r c hc])).symm.trans (Finset.sum_attach s f).symm

/-- Only the labels of nonzero columns have to be supplied to the three legs. -/
theorem listRaw_restricts_supported (U : Matrix R C K) (s : Finset C)
    (hs : ∀ r c, c ∉ s → U r c = 0) :
    (listRaw U).Restricts (Raw.diagonal (Fin 3) K s) := by
  let term (c : s) (_ : Fin 3) := c
  have hd : (Raw.diagonal (Fin 3) K s).coeff =
      Crossing.basisTensor (A := fun _ : Fin 3 => s) term := by
    funext x
    simp only [Raw.diagonal, Crossing.basisTensor, term]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> rfl
  change Crossing.IsRestriction (listCoeffs U) (Raw.diagonal (Fin 3) K s).coeff
  rw [hd]
  apply (Crossing.restriction_basisTensor_iff term _).mpr
  let eqLabel : C → s → K := fun i j => if i = j.val then 1 else 0
  refine ⟨triple (F := fun j => listLeg R C j → s → K)
    (fun r c => U r c.val) eqLabel eqLabel, ?_⟩
  intro z
  simp only [Fin.prod_univ_three]
  change (if (z 1 : C) = z 2 then U (z 0) (z 1) else 0) =
    ∑ c : s, U (z 0) c.val * (if (z 1 : C) = c.val then 1 else 0) *
      (if (z 2 : C) = c.val then 1 else 0)
  exact supported_column_sum U s hs (z 0) (z 1) (z 2)

/-- Sending the column index to each leg supplies the whole list at cost at most
its number of columns, independently of the number of vector coordinates. -/
theorem listValue_le_columns (U : Matrix R C K) : listValue φ U ≤ Fintype.card C := by
  have hr := listRaw_restricts_supported U Finset.univ (by simp)
  have h := φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr hr)
  rw [ofRaw_diagonal_eq_natCast, Fintype.card_coe, Finset.card_univ,
    show φ.val (Fintype.card C : TensorClass (Fin 3) K) =
    Fintype.card C from map_natCast (normalizedSpectrum.toRingHom φ) _] at h
  exact h

omit [Fintype D] in
private theorem sum_list_project (Q : Matrix D R K) (U : Matrix R C K) (d : D) (a b : C) :
    (if a = b then (Q * U) d a else 0) =
      ∑ r, ∑ i : C, ∑ j : C, (if i = j then U r i else 0) *
        (Q d r * (if a = i then 1 else 0) * (if b = j then 1 else 0)) := by
  by_cases eq : a = b
  · subst b
    simp [Matrix.mul_apply, mul_ite, mul_comm]
  · simp [mul_ite, ite_mul, eq]

theorem listRaw_mul_restricts (Q : Matrix D R K) (U : Matrix R C K) :
    (listRaw (Q * U)).Restricts (listRaw U) := by
  change Crossing.IsRestriction (listCoeffs (Q * U)) (listCoeffs U)
  let eqLabel (i j : C) : K := if i = j then 1 else 0
  refine ⟨triple (F := fun i => listLeg D C i → listLeg R C i → K) Q eqLabel eqLabel, ?_⟩
  intro z
  let : DecidableEq (Fin 3) := Classical.decEq _
  let localMaps := triple (F := fun i => listLeg D C i → listLeg R C i → K) Q eqLabel eqLabel
  let summand (a : ∀ i, listLeg R C i) := listCoeffs U a * ∏ i, localMaps i (z i) (a i)
  apply Eq.trans _ ((listCoordinatesEquiv R C).symm.sum_comp summand)
  simp only [Fintype.sum_prod_type]
  simp only [summand, Fin.prod_univ_three]
  exact sum_list_project Q U (z 0) (z 1) (z 2)

/-- A row quotient acts locally on the vector leg and cannot increase list value. -/
theorem listValue_mul_le (Q : Matrix D R K) (U : Matrix R C K) :
    listValue φ (Q * U) ≤ listValue φ U :=
  φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (listRaw_mul_restricts Q U))

/-- Sublevel sets remain closed when the two label legs are constrained to coincide. -/
theorem listValue_le_of_mem_closure {S : Set (Matrix R C K)} {M : Matrix R C K}
    (h : matrixPoint M ∈ affineZariskiClosure (matrixPoint '' S)) {b : ℝ≥0}
    (hb : ∀ A ∈ S, listValue φ A ≤ b) : listValue φ M ≤ b := by
  let f (z : ∀ i, listLeg R C i) : MvPolynomial (R × C) K :=
    if (z 1 : C) = z 2 then MvPolynomial.X (z 0, z 1) else 0
  have he (A : Matrix R C K) :
      (fun z => MvPolynomial.eval (matrixPoint A) (f z)) = listCoeffs A := by
    funext z
    change MvPolynomial.eval (matrixPoint A) (if (z 1 : C) = z 2 then MvPolynomial.X (z 0, z 1) else 0) =
      (if (z 1 : C) = z 2 then A (z 0) (z 1) else 0)
    generalize (z 1 : C) = a, (z 2 : C) = c
    change C at a c
    split_ifs <;> simp [matrixPoint]
  apply coeffValue_le_of_mem_closure (A := listLeg R C) φ (T := listCoeffs M) (S := listCoeffs '' S)
  · rw [← he M]
    apply mapsTo_affineZariskiClosure_of_polynomial f _ h
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨A, hA, (he A).symm⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact hb A hA

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedProjectedList
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rank lost by projecting the vector leg of a list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped NNReal

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

/-- Extend a right inverse on the image to a matrix on the whole target space. -/
theorem exists_matrix_inner_inverse (Q : Matrix D R K) :
    ∃ E : Matrix R D K, Q * E * Q = Q := by
  classical
  let f := Matrix.toLin' Q
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let e := g.comp ((LinearMap.range f).projectionOnto p hp)
  refine ⟨LinearMap.toMatrix' e, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  change (f.comp e).comp f = f
  apply LinearMap.ext
  intro x
  change f (g ((LinearMap.range f).projectionOnto p hp (f x))) = f x
  rw [Submodule.projectionOnto_apply_of_mem_left hp (LinearMap.mem_range_self f x)]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

/-- The unrecovered part of the list fits in the lost rank. Its spectral value
pays for the entire difference between the original and projected list values. -/
theorem exists_low_rank_list_remainder
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (Q : Matrix D R K) (U : Matrix R C K) :
    ∃ W : Matrix R C K, Q * W = 0 ∧ Q.rank + W.rank ≤ Fintype.card R ∧
      listValue φ U ≤ listValue φ (Q * U) + listValue φ W := by
  obtain ⟨E, hE⟩ := exists_matrix_inner_inverse Q
  let W := U - E * (Q * U)
  have hW : Q * W = 0 := by
    simp only [W, Matrix.mul_sub, ← Matrix.mul_assoc, hE, sub_self]
  refine ⟨W, hW, Matrix.rank_add_rank_le_card_of_mul_eq_zero hW, ?_⟩
  calc
    listValue φ U = listValue φ (E * (Q * U) + W) := by rw [show E * (Q * U) + W = U by dsimp [W]; abel]
    _ ≤ listValue φ (E * (Q * U)) + listValue φ W := listValue_add_le φ _ _
    _ ≤ _ := add_le_add_left (listValue_mul_le φ E (Q * U)) _

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_MatrixWire
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A two-site matrix tensor is equivalent to the wire of its rank -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {K O I : Type*} [Field K] [Fintype O] [Fintype I]

/-- The rank factorization and its reverse, given by a projection to the image
and a section from it. Both use the same wire dimension. -/
theorem matrix_wire_factors (M : Matrix O I K) :
    ∃ (P : Matrix O (Fin M.rank) K) (Q : Matrix (Fin M.rank) I K)
      (P' : Matrix (Fin M.rank) O K) (Q' : Matrix I (Fin M.rank) K),
      M = P * Q ∧ (1 : Matrix (Fin M.rank) (Fin M.rank) K) = P' * M * Q' := by
  classical
  let f := M.mulVecLin
  let e : LinearMap.range f ≃ₗ[K] (Fin M.rank → K) :=
    (Module.finBasis K (LinearMap.range f)).equivFun
  let p := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let q := e.toLinearMap.comp f.rangeRestrict
  have hcomp : p.comp q = f := by ext v i; simp [p, q]
  obtain ⟨p', hp'⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (Subtype.val_injective.comp e.symm.injective))
  obtain ⟨q', hq'⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (e.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)))
  have hM : LinearMap.toMatrix' f = M := by
    change LinearMap.toMatrix' M.mulVecLin = M
    rw [← Matrix.toLin'_apply']
    exact LinearMap.toMatrix'.apply_symm_apply M
  refine ⟨LinearMap.toMatrix' p, LinearMap.toMatrix' q, LinearMap.toMatrix' p',
    LinearMap.toMatrix' q', ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hcomp, hM]
  · have h : (p'.comp f).comp q' = LinearMap.id := by
      rw [← hcomp]
      change ((p'.comp p).comp q).comp q' = LinearMap.id
      rw [hp', LinearMap.id_comp, hq']
    simpa only [LinearMap.toMatrix'_comp, hM, LinearMap.toMatrix'_id] using
      congrArg (fun g ↦ LinearMap.toMatrix' g) h.symm


end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GaussianAbsolute
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolute first moment of the standard Gaussian -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Real Set

section

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Width
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem support_insert (S : Finset E) (hS : S.Nonempty) (v u : E) :
    support (insert v S) (Finset.insert_nonempty v S) u =
      max ⟪u, v⟫ (support S hS u) :=
  Finset.sup'_insert hS _

theorem support_smul (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support (S.image (a • ·)) (hS.image _) u = a * support S hS u := by
  unfold support
  rw [Finset.sup'_image]
  simpa only [Function.comp_apply, real_inner_smul_right] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

theorem support_nonneg_of_zero_mem {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    0 ≤ support S ⟨0, h0⟩ u := by
  simpa only [support, inner_zero_right] using S.le_sup' (fun x ↦ ⟪u, x⟫) h0

theorem mem_normalConeAtZero_iff {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    u ∈ normalConeAtZero S ↔ support S ⟨0, h0⟩ u = 0 := by
  change (∀ x ∈ S, ⟪u, x⟫ ≤ 0) ↔ _
  rw [← Finset.sup'_le_iff ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)]
  exact ⟨(le_antisymm · (support_nonneg_of_zero_mem h0 u)), Eq.le⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_normalConeAtZero (S : Finset E) : MeasurableSet (normalConeAtZero S) := by
  have heq : normalConeAtZero S = ⋂ x ∈ (S : Set E), {u : E | ⟪u, x⟫ ≤ 0} := by
    ext
    simp [normalConeAtZero]
  rw [heq]
  exact .biInter S.countable_toSet fun x _ ↦
    measurableSet_le (f := fun u : E ↦ ⟪u, x⟫) (by fun_prop) measurable_const

theorem integrable_support (S : Finset E) (hS : S.Nonempty) :
    Integrable (support S hS) (stdGaussian E) := by
  have heq : support S hS = S.sup' hS (fun x u ↦ ⟪u, x⟫) := by
    funext u
    exact (Finset.sup'_apply hS (fun (x u : E) ↦ ⟪u, x⟫) u).symm
  rw [heq]
  refine Finset.sup'_induction hS _ (p := fun f : E → ℝ ↦ Integrable f (stdGaussian E))
    (fun _ hf _ hg ↦ hf.sup hg) (fun x _ ↦ ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const x

/-- The exact width increment upon adjoining a site to a dilation. -/
theorem meanWidth_insert_smul_sub (S : Finset E) (hS : S.Nonempty) (v : E)
    {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
      meanWidth (S.image (a • ·)) (hS.image _) =
    Real.sqrt (2 * Real.pi) *
      ∫ u, max (⟪u, v⟫ - a * support S hS u) 0 ∂stdGaussian E := by
  unfold meanWidth
  rw [← mul_sub, ← integral_sub (integrable_support _ _) (integrable_support _ _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [support_insert _ (hS.image _), support_smul S hS u ha]
  rcases le_total ⟪u, v⟫ (a * support S hS u) with h | h
  · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  · simp [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]

private theorem tendsto_max_sub_mul (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun a : ℝ ↦ max (b - a * s) 0) atTop
      (𝓝 (if s = 0 then max b 0 else 0)) := by
  by_cases h : s = 0
  · simp [h]
  · simp only [h, ite_false, if_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (b / s)] with a ha
    exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h))).mp ha))).symm

/-- The large-dilation limit in the width-marginal formula, using the equivalent
Gaussian integral of the support function. -/
theorem tendsto_meanWidth_insert_smul_sub {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    Tendsto (fun a : ℝ ↦
      meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
        meanWidth (S.image (a • ·)) (Finset.Nonempty.image ⟨0, h0⟩ _)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E)) := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have hv : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  rw [← integral_indicator (measurableSet_normalConeAtZero S)]
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (fun u : E ↦ max ⟪u, v⟫ 0)
      (μ := stdGaussian E) (F := fun (a : ℝ) u ↦ max (⟪u, v⟫ - a * support S hS u) 0)
      ?_ ?_ (hv.sup (integrable_const 0)) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact (meanWidth_insert_smul_sub S hS v ha).symm
  · exact .of_forall fun a ↦
      ((hv.sub ((integrable_support S hS).const_mul a)).sup (integrable_const 0)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (mul_nonneg ha (support_nonneg_of_zero_mem h0 u))) le_rfl
  · refine ae_of_all _ fun u ↦ ?_
    simpa only [Set.indicator_apply, mem_normalConeAtZero_iff h0] using
      tendsto_max_sub_mul ⟪u, v⟫ (support_nonneg_of_zero_mem h0 u)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleWidth
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian mean width of segments and triangles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalized_integral_abs_inner (x : E) :
    Real.sqrt (2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian E) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian E)) =
      ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

private theorem twice_range_of_three (a b c : ℝ) :
    2 * (max a (max b c) + max (-a) (max (-b) (-c))) =
      |a - b| + |b - c| + |c - a| := by
  grind [abs_eq_max_neg]

private theorem integral_precomp_neg (f : E → ℝ) (hf : AEStronglyMeasurable f (stdGaussian E)) :
    (∫ u, f (-u) ∂(stdGaussian E)) = ∫ u, f u ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian E).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]

/-- The Gaussian mean width of three vertices equals their half-perimeter, allowing
repeated or collinear vertices. -/
theorem meanWidth_triangle [DecidableEq E] (a b c : E) :
    meanWidth {a, b, c} (Finset.insert_nonempty _ _) =
      (dist a b + dist b c + dist c a) / 2 := by
  let f (u : E) := max ⟪u, a⟫ (max ⟪u, b⟫ ⟪u, c⟫)
  have hproj (v : E) : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  have hf : Integrable f (stdGaussian E) := (hproj a).sup ((hproj b).sup (hproj c))
  have hf' : Integrable (fun u ↦ f (-u)) (stdGaussian E) := by
    simp only [f, inner_neg_left]
    exact (hproj a).neg.sup ((hproj b).neg.sup (hproj c).neg)
  have hwidth (u : E) :
      2 * (f u + f (-u)) = |⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫| := by
    simpa only [f, inner_neg_left, inner_sub_right] using
      twice_range_of_three ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫
  have heq := congrArg (fun g : E → ℝ ↦ ∫ u, g u ∂(stdGaussian E)) (funext hwidth)
  rw [integral_const_mul, integral_add hf hf', integral_precomp_neg f hf.aestronglyMeasurable,
    integral_add ((hproj (a - b)).abs.fun_add (hproj (b - c)).abs) (hproj (c - a)).abs,
    integral_add (hproj (a - b)).abs (hproj (b - c)).abs] at heq
  have hs : support {a, b, c} (Finset.insert_nonempty _ _) = f := by
    funext u
    simp only [support, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, f]
  unfold meanWidth
  rw [hs]
  simp only [dist_eq_norm]
  linarith only [congrArg (Real.sqrt (2 * Real.pi) * ·) heq,
    normalized_integral_abs_inner (a - b), normalized_integral_abs_inner (b - c),
    normalized_integral_abs_inner (c - a)]

/-- A segment has normalized mean width equal to its length. -/
theorem meanWidth_pair [DecidableEq E] (a b : E) :
    meanWidth {a, b} (Finset.insert_nonempty _ _) = dist a b := by
  simpa [dist_comm b a] using meanWidth_triangle a b b

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_TriangleLabelPrice
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A common label on a triangle

The price of an arbitrary finite label is the binary price multiplied by
its base-two logarithmic dimension. This computation applies when sites coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} {X : Type} [Field K] [MetricSpace X]

/-- A common label on any finite placement, whose sites may coincide. -/
theorem placed_diagonal_log_card (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] [Nonempty I] (x : I → X) (O : Type) [Fintype O] :
    P.price (Raw.diagonal I K O) x =
      P.price (Raw.diagonal I K (Fin 2)) x * Real.logb 2 (Fintype.card O) := by
  rcases placed_price_normalized_or_collapsed P x with hc | ⟨φ, c, _, he⟩
  · simp only [hc, zero_mul]
  · have eval (A : Type) [Fintype A] : φ.val (ofRaw (Raw.diagonal I K A)) =
        (Fintype.card A : ℝ≥0) := by
      rw [ofRaw_diagonal_eq_natCast]
      exact map_natCast (normalizedSpectrum.toRingHom φ) _
    simp only [he, rawLogPrice, eval, NNReal.coe_natCast, Fintype.card_fin,
      Nat.cast_ofNat, NNReal.coe_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

attribute [local instance] OAI.LinearAlgebra.FiniteFourier.triangleLabelPriceDecidableEq
private theorem triangle_range (a b z : Plane) :
    Finset.univ.image (![a,b,z] : Fin 3 → Plane) = {a,b,z} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The three-site price in the common-label construction is logarithmic
dimension times Euclidean semiperimeter. -/
theorem triangle_label_price (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (S : Finset Plane) (hS : S.Nonempty), P.diagonal S = meanWidth S hS)
    (O : Type) [Fintype O] (a b z : Plane) :
    P.price (Raw.diagonal (Fin 3) K O) ![a,b,z] =
      (dist a b + dist a z + dist b z) / 2 * Real.logb 2 (Fintype.card O) := by
  rw [placed_diagonal_log_card, P.price_binaryDiagonal_eq, triangle_range,
    hflat _ (Finset.insert_nonempty _ _), meanWidth_triangle, dist_comm z a]
  ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedListPrice
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport of the vector leg of a list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]
variable (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)

include hflat in
theorem listPrice_factor_le (A : Matrix R D K) (U : Matrix D C K)
    (s : Finset C) (hs : ∀ r c, c ∉ s → U r c = 0) (x a b hub : Plane) :
    P.price (listRaw (A * U)) ![x,a,b] ≤
      (dist hub a + dist hub b + dist a b) / 2 * Real.logb 2 s.card +
      dist x hub * Real.logb 2 (Fintype.card D) := by
  have ht := P.transport (listRaw U) ![x,a,b] ![hub,a,b]
  rw [Real.dist_eq, Fin.sum_univ_three] at ht
  change |P.price (listRaw U) ![x,a,b] - P.price (listRaw U) ![hub,a,b]| ≤
    dist x hub * Real.logb 2 (Fintype.card D) + dist a a * Real.logb 2 (Fintype.card C) +
    dist b b * Real.logb 2 (Fintype.card C) at ht
  simp only [dist_self, zero_mul, add_zero] at ht
  have hl := placed_price_mono P ![hub,a,b] (listRaw_restricts_supported U s hs)
  rw [triangle_label_price P hflat, Fintype.card_coe] at hl
  apply (placed_price_mono P ![x,a,b] (listRaw_mul_restricts A U)).trans
  linarith [le_abs_self (P.price (listRaw U) ![x,a,b] - P.price (listRaw U) ![hub,a,b])]

include hflat in
theorem listPrice_rank_le (W : Matrix R C K) (x a b hub : Plane) :
    P.price (listRaw W) ![x,a,b] ≤
      (dist hub a + dist hub b + dist a b) / 2 * Real.logb 2 (Fintype.card C) +
      dist x hub * Real.logb 2 W.rank := by
  obtain ⟨A, U, _, _, hfac, _⟩ := matrix_wire_factors W
  have ht := listPrice_factor_le P hflat A U Finset.univ (by simp) x a b hub
  simpa only [← hfac, Finset.card_univ, Fintype.card_fin] using ht

include hflat in
theorem listPrice_single_le (A : Matrix R (Fin 1) K) (U : Matrix (Fin 1) C K)
    (s : Finset C) (hs : ∀ r c, c ∉ s → U r c = 0) (x a b : Plane) :
    P.price (listRaw (A * U)) ![x,a,b] ≤ dist a b * Real.logb 2 s.card := by
  have ht := listPrice_factor_le P hflat A U s hs x a b a
  simpa only [dist_self, zero_add, add_self_div_two, Fintype.card_fin, Nat.cast_one,
    Real.logb_one, mul_zero, add_zero] using ht

variable {x a b : Plane} {δ : ℝ}
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

include hflat in
theorem exists_list_triangle_point (x a b : Plane) (hab : 0 < dist a b) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop),
      PricesListsAt P ψ x a b ((dist x a + dist x b + dist a b) / 2) := by
  let diag := Raw.diagonal (Fin 3) K (Fin 2)
  have hd : P.price diag ![x,a,b] = (dist x a + dist x b + dist a b) / 2 := by
    simp [diag, triangle_label_price P hflat]
  rcases placed_price_normalized_or_collapsed P ![x,a,b] with hc | ⟨ψ, c, _, he⟩
  · linarith [hc diag, dist_nonneg (x := x) (y := a), dist_nonneg (x := x) (y := b)]
  have hc : P.price diag ![x,a,b] = c := by
    rw [he, rawLogPrice]
    unfold diag
    rw [ofRaw_diagonal_eq_natCast, show ψ.val (Fintype.card (Fin 2) : TensorClass (Fin 3) K) =
      Fintype.card (Fin 2) from map_natCast (normalizedSpectrum.toRingHom ψ) _]
    simp
  refine ⟨ψ, ?_⟩
  intro R C _ _ U
  rw [← hd, hc, he]
  rfl

theorem listValue_zero : listValue φ (0 : Matrix R C K) = 0 := by
  have hz : (listRaw (0 : Matrix R C K)).coeff = 0 := by
    funext z
    change (if (z 1 : C) = z 2 then (0 : K) else 0) = 0
    exact ite_self _
  exact (congrArg φ.val ((ofRaw_eq_zero_iff _).mpr hz)).trans φ.2.1

theorem listValue_le_of_price_le (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (U : Matrix R C K) {t : ℝ} (ht : 0 < t)
    (h : P.price (listRaw U) ![x,a,b] ≤ δ * Real.logb 2 t) :
    (listValue φ U : ℝ) ≤ t := by
  rcases (listValue φ U).coe_nonneg.eq_or_lt with hz | hu
  · exact hz.symm.trans_le ht.le
  rw [hp R C U] at h
  by_contra! hlt
  exact (not_lt_of_ge (le_of_mul_le_mul_left h hd))
    ((Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) ht hu).mpr hlt)

include hflat in
theorem listValue_single_le (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (A : Matrix R (Fin 1) K) (U : Matrix (Fin 1) C K)
    (s : Finset C) (hs : ∀ r c, c ∉ s → U r c = 0) :
    (listValue φ (A * U) : ℝ) ≤ (s.card : ℝ) ^ (dist a b / δ) := by
  by_cases hempty : s = ∅
  · have hU : U = 0 := Matrix.ext (fun r c => hs r c (by simp [hempty]))
    rw [hU, Matrix.mul_zero, listValue_zero, NNReal.coe_zero]
    positivity
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
  apply listValue_le_of_price_le P φ hp hd _ (by positivity)
  apply (listPrice_single_le P hflat A U s hs x a b).trans
  rw [Real.logb_rpow_eq_mul_logb_of_pos hpos]
  exact le_of_eq (by field_simp)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedDictionary
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A sparse dictionary after an arbitrary row quotient -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

theorem matrixEntryCount_eq_sum (U : Matrix R C K) :
    matrixEntryCount U = ∑ r, (Finset.univ.filter (fun c => U r c ≠ 0)).card := by
  simp only [matrixEntryCount, Finset.card_filter, Fintype.sum_prod_type]

theorem sum_rpow_le_card_mul_mean [Nonempty R] (f : R → ℝ) (hf : ∀ r, 0 ≤ f r)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∑ r, f r ^ p ≤ (Fintype.card R : ℝ) * ((∑ r, f r) / Fintype.card R) ^ p := by
  have hR : 0 < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := (Real.concaveOn_rpow hp hp').le_map_sum (t := Finset.univ)
    (w := fun _ : R => (Fintype.card R : ℝ)⁻¹) (p := f)
    (fun _ _ => by positivity) (by simp [hR.ne']) (fun r _ => hf r)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [← div_eq_inv_mul] at h
  rw [mul_comm (Fintype.card R : ℝ)]
  apply (div_le_iff₀ hR).mp
  simpa only [div_eq_inv_mul] using h

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

theorem listValue_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix R C K) :
    (listValue φ (∑ i ∈ s, f i) : ℝ) ≤ ∑ i ∈ s, (listValue φ (f i) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp [listValue_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (NNReal.coe_le_coe.mpr (listValue_add_le φ _ _)).trans (add_le_add le_rfl ih)

theorem listValue_dictionary_le [Nonempty R] (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {x a b : Plane} {δ : ℝ} (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (hlen : dist a b ≤ δ) (Q : Matrix D R K) (U : Matrix R C K) :
    (listValue φ (Q * U) : ℝ) ≤ (Fintype.card R : ℝ) *
      ((matrixEntryCount U : ℝ) / Fintype.card R) ^ (dist a b / δ) := by
  let A (r : R) : Matrix D (Fin 1) K := fun i _ => Q i r
  let V (r : R) : Matrix (Fin 1) C K := fun _ j => U r j
  let s (r : R) := Finset.univ.filter (fun c => U r c ≠ 0)
  have hsum : Q * U = ∑ r, A r * V r := by
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    rw [Matrix.mul_apply, Fintype.sum_unique]
  have hs (r : R) : ∀ i c, c ∉ s r → V r i c = 0 := by
    simp [s, V]
  rw [hsum]
  refine (listValue_sum_le φ _ _).trans ((Finset.sum_le_sum fun r _ =>
    listValue_single_le P hflat φ hp hd (A r) (V r) (s r) (hs r)).trans ?_)
  rw [matrixEntryCount_eq_sum, Nat.cast_sum]
  exact sum_rpow_le_card_mul_mean (fun r => ((s r).card : ℝ)) (fun _ => by positivity)
    (by positivity) ((div_le_one hd).mpr hlen)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedValuation
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Valuative specialization of affine coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks MvPolynomial
open scoped Classical

universe u v
variable {K : Type u} [Field K] {S : Type v} {ι κ : Type}

theorem familyEval_apply (x : S → ι → K) (p : MvPolynomial ι K) (s : S) :
    familyEval x p s = eval (x s) p := rfl

private theorem exists_dominating_valuation {A L : Type*} [CommRing A] [Field L]
    (g : A →+* L) (I : Ideal A) [I.IsPrime] (h : RingHom.ker g ≤ I) :
    ∃ V : ValuationSubring L, (∀ p, g p ∈ V) ∧ ∀ p ∈ I, g p ∈ V.nonunits := by
  let J := I.map g.rangeRestrict
  have hJ : J ≠ ⊤ := by
    have he : J.comap g.rangeRestrict = I := by
      rw [Ideal.comap_map_of_surjective _ g.rangeRestrict_surjective, sup_eq_left]
      intro p hp
      apply h
      exact congrArg Subtype.val (RingHom.mem_ker.mp hp)
    intro ht
    exact (inferInstance : I.IsPrime).ne_top (he.symm.trans (by rw [ht, Ideal.comap_top]))
  obtain ⟨V, hV, hm⟩ := Ideal.image_subset_nonunits_valuationSubring J hJ
  exact ⟨V, fun p => hV ⟨p, rfl⟩, fun p hp =>
    hm ⟨g.rangeRestrict p, Ideal.mem_map_of_mem _ hp, rfl⟩⟩

theorem exists_valuation_specialization (x : S → ι → K) (x₀ : ι → K)
    (hx : x₀ ∈ affineZariskiClosure (Set.range x)) :
    ∃ (L : Type (max u v)) (_ : Field L) (f : (S → K) →+* L) (V : ValuationSubring L),
      (∀ p, f (familyEval x p) ∈ V) ∧
      ∀ p, eval x₀ p = 0 → f (familyEval x p) ∈ V.nonunits := by
  let I := RingHom.ker (eval x₀)
  have hI : I.IsPrime := RingHom.ker_isPrime _
  have hle : (⊥ : Ideal (S → K)).comap (familyEval x) ≤ I := by
    intro p hp
    have he : familyEval x p = 0 := hp
    apply hx p
    rintro _ ⟨s, rfl⟩
    exact congrFun he s
  obtain ⟨J, _, hJ, hJI⟩ := Ideal.exists_ideal_comap_le_prime I _ hle
  let L := FractionRing ((S → K) ⧸ J)
  let f := (algebraMap ((S → K) ⧸ J) L).comp (Ideal.Quotient.mk J)
  have hf : RingHom.ker (f.comp (familyEval x)) ≤ I := by
    intro p hp
    apply hJI
    change familyEval x p ∈ J
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective ((S → K) ⧸ J) L
    rw [map_zero]
    exact hp
  obtain ⟨V, hV, hm⟩ := exists_dominating_valuation _ I hf
  exact ⟨L, inferInstance, f, V, hV, hm⟩

theorem exists_residue_tuple [Finite ι] [IsAlgClosed K] {L : Type*} [Field L]
    (f : (S → K) →+* L) (V : ValuationSubring L) (x : S → ι → K)
    (hc : ∀ c : K, f (fun _ => c) ∈ V) (hx : ∀ i, f (fun s => x s i) ∈ V) :
    ∃ z : ι → K, ∀ p, f (familyEval x p) ∈ V.nonunits → eval z p = 0 := by
  have hb (p : MvPolynomial ι K) : f (familyEval x p) ∈ V := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show familyEval x (C c) = fun _ => c from funext fun s => by simp [familyEval_apply]]
      exact hc c
    | add p q hp hq => rw [map_add, map_add]; exact V.toSubring.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, show familyEval x (X i) = fun s => x s i from
        funext fun s => by simp [familyEval_apply]]
      exact V.toSubring.mul_mem hp (hx i)
  let g := (f.comp (familyEval x)).codRestrict V.toSubring hb
  let I := (IsLocalRing.maximalIdeal V).comap g
  have hI : I ≠ ⊤ := Ideal.comap_ne_top g (IsLocalRing.maximalIdeal.isMaximal V).ne_top
  obtain ⟨J, hJ, hIJ⟩ := I.exists_le_maximal hI
  obtain ⟨z, hz⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hJ
  refine ⟨z, fun p hp => (MvPolynomial.mem_vanishingIdeal_singleton_iff z p).mp ?_⟩
  rw [← hz]
  exact hIJ (V.coe_mem_nonunits_iff.mp hp : g p ∈ IsLocalRing.maximalIdeal V)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedProjective
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lifting an affine specialization with one projective coordinate -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks MvPolynomial
open scoped Classical

variable {K L S : Type*} [Field K] [Field L] {ι κ : Type} [Fintype κ] [Nonempty κ]

omit [Nonempty κ] in
private theorem generic_nonzero_coordinate (f : (S → K) →+* L) (y : S → κ → K)
    (hy : ∀ s, ∃ i, y s i ≠ 0) : ∃ i, f (fun s => y s i) ≠ 0 := by
  let u (i : κ) : S → K := fun s => y s i
  have hz : ∏ i, (1 - u i * (u i)⁻¹) = 0 := by
    funext s
    rw [Finset.prod_apply]
    obtain ⟨i, hi⟩ := hy s
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [u, hi])
  by_contra! h
  have he := congrArg f hz
  have hu : ∀ i, f (u i) = 0 := h
  simp [map_prod, hu] at he

private theorem generic_normalized_coordinates (f : (S → K) →+* L)
    (V : ValuationSubring L) (y : S → κ → K) (hy : ∀ s, ∃ i, y s i ≠ 0) :
    ∃ i, f (fun s => y s i) ≠ 0 ∧ ∀ j, f (fun s => y s j / y s i) ∈ V := by
  let u (i : κ) : S → K := fun s => y s i
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => V.valuation (f (u i))) Finset.univ_nonempty
  have hi : f (u i) ≠ 0 := by
    obtain ⟨j, hj⟩ := generic_nonzero_coordinate f y hy
    intro he
    have hj' := hmax j (Finset.mem_univ j)
    rw [he, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hj'
    exact hj hj'
  refine ⟨i, hi, fun j => ?_⟩
  obtain ⟨t, ht⟩ := (V.valuation_le_iff _ _).mp (hmax j (Finset.mem_univ j))
  have he : (u j / u i) * u i * u i = u j * u i := by
    funext s
    simp only [Pi.mul_apply, Pi.div_apply]
    by_cases hs : u i s = 0
    · simp [hs]
    · rw [div_mul_cancel₀ _ hs]
  have h := congrArg f he
  simp only [map_mul] at h
  have heq := mul_right_cancel₀ hi ((mul_right_cancel₀ hi h).trans ht.symm)
  exact show f (u j / u i) ∈ V from heq.symm ▸ t.property

theorem projective_chart_specialization [Finite ι] [IsAlgClosed K]
    (x : S → ι → K) (y : S → κ → K) (hy : ∀ s, ∃ i, y s i ≠ 0)
    (x₀ : ι → K) (hx : x₀ ∈ affineZariskiClosure (Set.range x)) :
    ∃ (i : κ) (z : κ → K), z i = 1 ∧
      Sum.elim x₀ z ∈ affineZariskiClosure
        ((fun s => Sum.elim (x s) (fun j => y s j / y s i)) '' {s | y s i ≠ 0}) := by
  obtain ⟨L, fieldL, f, V, hb, hm⟩ := exists_valuation_specialization x x₀ hx
  obtain ⟨i, hi, hn⟩ := generic_normalized_coordinates f V y hy
  let w (s : S) := Sum.elim (x s) (fun j => y s j / y s i)
  have hc (c : K) : f (fun _ => c) ∈ V := by
    simpa only [show familyEval x (C c) = fun _ => c from funext fun s => by
      simp [familyEval_apply]] using hb (C c)
  have hw (k : ι ⊕ κ) : f (fun s => w s k) ∈ V := by
    cases k with
    | inl j =>
      have he : familyEval x (X j) = fun s => x s j := funext fun s => by simp [familyEval_apply]
      exact he ▸ hb (X j)
    | inr j => exact hn j
  obtain ⟨t, ht⟩ := exists_residue_tuple f V w hc hw
  have hx' (j : ι) : t (.inl j) = x₀ j := by
    have he : familyEval w (X (.inl j) - C (x₀ j)) = familyEval x (X j - C (x₀ j)) := by
      funext s
      simp [familyEval_apply, w]
    have hp := ht (X (.inl j) - C (x₀ j)) (by rw [he]; exact hm _ (by simp))
    simpa [sub_eq_zero] using hp
  have hcl : t ∈ affineZariskiClosure (w '' {s | y s i ≠ 0}) := by
    intro p hp
    have he : familyEval w p * (fun s => y s i) = 0 := by
      funext s
      rw [Pi.mul_apply, familyEval_apply]
      by_cases hs : y s i = 0
      · simp [hs]
      · rw [hp _ ⟨s, hs, rfl⟩, zero_mul]; rfl
    apply ht
    have hzero : f (familyEval w p) = 0 := (mul_eq_zero.mp (by
      rw [← map_mul, he, map_zero])).resolve_right hi
    rw [hzero]
    exact V.nonunits.zero_mem
  have hti := hcl (X (.inr i) - 1) (by
    rintro _ ⟨s, hs, rfl⟩
    simp [w, div_self (show y s i ≠ 0 from hs)])
  refine ⟨i, fun j => t (.inr j), by simpa [sub_eq_zero] using hti, ?_⟩
  have he : Sum.elim x₀ (fun j => t (.inr j)) = t := by
    funext k
    cases k with
    | inl j => exact (hx' j).symm
    | inr j => rfl
  rw [he]
  exact hcl

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_ProgramEquations
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous equations for a straight-line program

The register numbered zero is the newest register. When a gate is appended,
the source registers of each equation are therefore shifted by one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Program

variable {K I : Type*}

private theorem shiftGate_eval [Semiring K] {s : ℕ} (g : BinaryGate K (I ⊕ Fin s))
    (x : I → K) (v : Fin (s + 1) → K) :
    (shiftGate g).eval (Sum.elim x v) = g.eval (Sum.elim x (fun j => v j.succ)) := by
  have h (w : I ⊕ Fin s) :
      Sum.elim x v (Sum.map id Fin.succ w) = Sum.elim x (fun j => v j.succ) w := by
    cases w <;> rfl
  simp only [BinaryGate.eval, shiftGate, h]

/-- Sequential evaluation gives the unique simultaneous solution of all gate equations. -/
theorem solves_equations_iff [Field K] {s : ℕ} (p : Program K I s) (x : I → K)
    (v : Fin s → K) :
    (∀ j, v j = (p.equations j).eval (Sum.elim x v)) ↔ v = p.value x := by
  induction p with
  | nil => exact ⟨fun _ => funext fun j => j.elim0, fun _ j => j.elim0⟩
  | step p g ih =>
    constructor
    · intro h
      have htail : (fun j => v j.succ) = p.value x := by
        apply (ih _).1
        intro j
        simpa only [equations, Fin.cases_succ, shiftGate_eval] using h j.succ
      apply funext
      intro j
      refine Fin.cases ?_ (fun k => congrFun htail k) j
      simpa only [equations, Fin.cases_zero, shiftGate_eval, htail, value] using h 0
    · rintro rfl j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [value, equations, Fin.cases_zero, shiftGate_eval, Fin.cases_succ]
      · simpa only [value, equations, Fin.cases_succ, shiftGate_eval] using (ih _).2 rfl k

end Program

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CircuitToFeedback
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Acyclic circuits as uniquely solvable feedback systems

Each gate supplies its own equation. Evaluating gates in order gives the unique
state vector. The same readouts therefore realize exactly the circuit matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K I O : Type*} [Field K] {s : ℕ}

variable [Fintype I]

theorem Circuit.toFeedback_isState_iff (p : Circuit K I O s) (x : I → K) (v : Fin s → K) :
    p.toFeedback.IsState x v ↔ v = p.program.value x := by
  rw [Feedback.isState_iff_wire_equations]
  exact p.program.solves_equations_iff x v

theorem Circuit.toFeedback_regular (p : Circuit K I O s) : p.toFeedback.Regular := by
  rw [Feedback.regular_iff_existsUnique_state]
  intro x
  exact ⟨p.program.value x, (p.toFeedback_isState_iff x _).2 rfl,
    fun v hv => (p.toFeedback_isState_iff x v).1 hv⟩

/-- At every input, the unique solution of the feedback equations gives the values
stored by the acyclic program. -/
theorem Circuit.toFeedback_state (p : Circuit K I O s) (x : I → K) :
    p.toFeedback.state x = p.program.value x :=
  (p.toFeedback_isState_iff x _).1 <|
    (p.toFeedback.isState_iff_eq_state p.toFeedback_regular x _).2 rfl

theorem Circuit.toFeedback_mulVec (p : Circuit K I O s) (x : I → K) :
    p.toFeedback.matrix *ᵥ x = p.eval x := by
  ext o
  rw [Feedback.matrix_mulVec_apply, p.toFeedback_state]
  change (match p.output o with
    | .zero => 0
    | .scaled a w => a * Sum.elim x (p.program.value x) w) = (p.output o).eval _
  cases p.output o <;> rfl

/-- The embedding introduces no extra states, and gives the same transfer matrix. -/
theorem Circuit.toFeedback_realizes (p : Circuit K I O s) :
    p.toFeedback.Realizes p.matrix := by
  classical
  refine ⟨p.toFeedback_regular, ?_⟩
  ext o i
  have h := congrFun (p.toFeedback_mulVec (Pi.single i 1)) o
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Circuit.matrix] using h

theorem RealizableAtMost.feedback {M : Matrix O I K} (h : RealizableAtMost M s) :
    FeedbackAtMost M s := by
  obtain ⟨r, hr, p, rfl⟩ := h
  exact ⟨r, hr, p.toFeedback, p.toFeedback_realizes⟩

theorem RealizableAtMost.geometricBorder {M : Matrix O I K} (h : RealizableAtMost M s) :
    GeometricBorderAtMost M s :=
  h.feedback.geometricBorder

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedLinearLower
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A linear lower bound with unrestricted mixing between the blocks

Two marked nonzero entries in each output row exclude every direct input readout.
The determinant then counts independent state readouts. A single polynomial witnesses
both conditions, so the estimate survives joint degeneration of the feedback weights.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
open Matrix MvPolynomial
noncomputable section

theorem FourierBlock.entry_ne_zero {K : Type*} [Field K] {n : ℕ} (B : FourierBlock K n)
    (a b : Fin n) : B.matrix a b ≠ 0 := by
  unfold FourierBlock.matrix
  split
  · exact mul_ne_zero (inv_ne_zero B.admissible.1) (Units.ne_zero _)
  · exact Units.ne_zero _

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedTwoMinors
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.Feedback.signalSeries_input
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A two-minor obstruction with simultaneous errors

Restrict to common rows and two disjoint column lists. Each direct input readout
can contribute to at most one of the two restricted ranks. A single product of
determinants makes this obstruction valid on the joint Zariski closure.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
open Matrix MvPolynomial
open scoped Classical
noncomputable section

theorem matrix_rank_add_le {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    (A B : Matrix O I K) : (A+B).rank ≤ A.rank + B.rank := by
  change Module.finrank K (LinearMap.range (A+B).mulVecLin) ≤ _
  rw [Matrix.mulVecLin_add A B]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank A.mulVecLin.range B.mulVecLin.range)

private theorem rank_le_entries {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    (Z : Matrix O I K) :
    Z.rank ≤ matrixEntryCount Z := by
  classical
  unfold matrixEntryCount
  let entries := Finset.univ.filter (fun ij : O × I => Z ij.1 ij.2 ≠ 0)
  apply (Z.rank_le_card_of_support_subset (entries.image Prod.fst) ?_).trans Finset.card_image_le
  intro o ho
  have h : ∃ i, Z o i ≠ 0 := by
    by_contra! hz
    exact ho (funext hz)
  obtain ⟨i, hi⟩ := h
  exact Finset.mem_image.mpr ⟨(o,i), by simpa [entries] using hi, rfl⟩

private theorem Feedback.two_read_ranks {K I O Q : Type*} [Field K] [Fintype I]
    [Fintype Q] {s : ℕ} (F : Feedback K I O s) (row : Q → O) (a b : Q → I)
    (hab : ∀ i j, a i ≠ b j) :
    (F.readInput.submatrix row a).rank + (F.readInput.submatrix row b).rank ≤ Fintype.card Q := by
  let onLeft (q : Q) := ∃ i, (F.readInput (row q) (a i)) ≠ 0
  have ha := (F.readInput.submatrix row a).rank_le_card_of_support_subset
    (Finset.univ.filter onLeft) (by
      intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra h
      apply hq
      funext i
      exact not_ne_iff.mp fun hi => h ⟨i, hi⟩)
  have hb := (F.readInput.submatrix row b).rank_le_card_of_support_subset
    (Finset.univ.filter (fun q => ¬onLeft q)) (by
      intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨i, hi⟩
      apply hq
      funext j
      change F.readInput (row q) (b j) = 0
      cases h : F.output (row q) with
      | zero => simp [Feedback.readInput, Feedback.readRow, h] at hi
      | scaled c w =>
        cases w with
        | inr => simp [Feedback.readInput, Feedback.readRow, h] at hi
        | inl k =>
          by_cases he : k = a i
          · subst k
            simp [Feedback.readInput, Feedback.readRow, h, (hab i j).symm]
          · simp [Feedback.readInput, Feedback.readRow, h, Ne.symm he] at hi)
  simpa only [Finset.card_filter_add_card_filter_not, Finset.card_univ] using Nat.add_le_add ha hb

private theorem two_minor_rank_budget {K I O Q : Type*} [Field K] [Fintype I]
    [Fintype O] [Fintype Q] {s : ℕ} (F : Feedback K I O s) (B Z : Matrix O I K)
    (row : Q → O) (a b : Q → I) (hab : ∀ i j, a i ≠ b j) :
    ((F.matrix+B+Z).submatrix row a).rank + ((F.matrix+B+Z).submatrix row b).rank ≤
    Fintype.card Q + 2 * (s + B.rank + Z.rank) := by
  let state := F.readState * (1 - F.stateMatrix)⁻¹ * F.inputMatrix
  have hs : state.rank ≤ s := (rank_mul_le_left _ _).trans
    (by simpa using (F.readState * (1 - F.stateMatrix)⁻¹).rank_le_card_width)
  have panel (t : Q → I) : ((F.matrix+B+Z).submatrix row t).rank ≤
      (F.readInput.submatrix row t).rank + (s + B.rank + Z.rank) := by
    have eq : (F.matrix+B+Z).submatrix row t = F.readInput.submatrix row t +
        (state+B+Z).submatrix row t := by
      ext i j
      change ((F.readInput _ _ + state _ _) + B _ _) + Z _ _ = _
      simp [Matrix.submatrix_apply, add_assoc]
    rw [eq]
    apply (matrix_rank_add_le ..).trans
    apply Nat.add_le_add_left
    apply (Matrix.rank_submatrix_le ..).trans
    have h₁ := matrix_rank_add_le state B
    have h₂ := matrix_rank_add_le (state+B) Z
    omega
  have h := F.two_read_ranks row a b hab
  have ha := panel a
  have hb := panel b
  omega

private theorem eval_minorPolynomial {L I O Q : Type*} [Field L] [Fintype Q] [DecidableEq Q]
    (A : Matrix O I L) (row : Q → O) (col : Q → I) :
    eval (fun ij => A ij.1 ij.2) (minorPolynomial row col) = (A.submatrix row col).det := by
  unfold minorPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  change eval (fun ij : O × I => A ij.1 ij.2) (X (row i, col j)) = A (row i) (col j)
  simp

private theorem two_minors_vanish {L I O Q : Type*} [Field L] [Fintype I] [Fintype O]
    [Fintype Q] [DecidableEq Q] {s : ℕ} {r t : ℝ} (small : 2 * (s + r + t) < Fintype.card Q)
    (row : Q → O) (a b : Q → I) (hab : ∀ i j, a i ≠ b j) (A B Z : Matrix O I L)
    (ha : FeedbackAtMost A s) (hb : (B.rank : ℝ) ≤ r)
    (hz : (matrixEntryCount Z : ℝ) ≤ t) :
    eval (fun ij => (A+B+Z) ij.1 ij.2) (minorPolynomial row a * minorPolynomial row b) = 0 := by
  obtain ⟨k, hk, F, _, rfl⟩ := ha
  rw [map_mul, eval_minorPolynomial, eval_minorPolynomial]
  by_contra hne
  obtain ⟨h₀,h₁⟩ := mul_ne_zero_iff.mp hne
  have bound := two_minor_rank_budget F B Z row a b hab
  rw [rank_of_det_ne_zero h₀, rank_of_det_ne_zero h₁] at bound
  have rankZ : (Z.rank : ℝ) ≤ t := (Nat.cast_le.mpr (rank_le_entries Z)).trans hz
  have budget : Fintype.card Q ≤ 2 * (k + B.rank + Z.rank) := by omega
  have budget' : (Fintype.card Q : ℝ) ≤ 2 * ((k : ℝ) + B.rank + Z.rank) := by exact_mod_cast budget
  have hk' : (k : ℝ) ≤ s := Nat.cast_le.mpr hk
  exact (not_le_of_gt small) (budget'.trans (by gcongr))

private theorem map_submatrix_det_ne_zero {K L I O Q : Type*} [Field K] [Field L]
    [Fintype Q] [DecidableEq Q] (f : K →+* L) (M : Matrix O I K) (row : Q → O) (col : Q → I)
    (hd : (M.submatrix row col).det ≠ 0) : ((M.map f).submatrix row col).det ≠ 0 := by
  change (f.mapMatrix (M.submatrix row col)).det ≠ 0
  rw [← f.map_det]
  exact (map_ne_zero_iff f f.injective).mpr hd

/-- Each minor uses the same rows. The column lists are mutually disjoint. -/
theorem JointErrorBorderAtMost.two_minors {K I O Q : Type*} [Field K] [Fintype I]
    [Fintype O] [Fintype Q] [DecidableEq Q] {s : ℕ} {r t : ℝ} {M : Matrix O I K}
    (h : JointErrorBorderAtMost M s r t) (row : Q → O) (a b : Q → I)
    (hab : ∀ i j, a i ≠ b j) (ha : (M.submatrix row a).det ≠ 0)
    (hb : (M.submatrix row b).det ≠ 0) : (Fintype.card Q : ℝ) ≤ 2 * (s + r + t) := by
  by_contra! hsmall
  have test := h (minorPolynomial row a * minorPolynomial row b)
    (two_minors_vanish hsmall row a b hab)
  let f := algebraMap K (AlgebraicClosure K)
  change eval (fun ij : O × I => (M.map f) ij.1 ij.2)
    (minorPolynomial row a * minorPolynomial row b) = 0 at test
  rw [map_mul, eval_minorPolynomial, eval_minorPolynomial] at test
  exact (mul_ne_zero (map_submatrix_det_ne_zero f M row a ha)
    (map_submatrix_det_ne_zero f M row b hb)) test

/-- One row and two distinct columns per Fourier block already suffice uniformly for
bounded orders, with both errors operating across the entire batch. -/
theorem batchFourier_two_minors {K : Type*} [Field K] {J n s : ℕ}
    (B : Fin J → FourierBlock K n) (hn : 2 ≤ n) {r t : ℝ}
    (h : JointErrorBorderAtMost (batchMatrix B) s r t) : (J : ℝ) ≤ 2 * (s + r + t) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let col (i : Fin n) (j : Fin J) := (i,j)
  have hd (i : Fin n) : ((batchMatrix B).submatrix (col a) (col i)).det ≠ 0 := by
    have eq : (batchMatrix B).submatrix (col a) (col i) =
        Matrix.diagonal (fun j => (B j).matrix a i) := by
      ext j k
      by_cases hjk : j = k <;> simp [hjk, batchMatrix, col, Matrix.blockDiagonal_apply, Matrix.diagonal]
    rw [eq, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (B j).entry_ne_zero _ _
  simpa using h.two_minors (col a) (col a) (col b)
    (fun j k he => by have := congrArg (fun x : Fin n × Fin J => x.1.val) he; simp [a,b,col] at this)
    (hd a) (hd b)

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedBorderQuotient
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Descent of the sparse dictionary bound through successive row quotients -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open Matrix MvPolynomial
open scoped Classical NNReal
noncomputable section

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

theorem rank_loss_rowElimination (Q : Matrix R R K) (i : R) (z : R → K) :
    Q.rank ≤ (Q * rowElimination i z).rank + 1 := by
  let D := vecMulVec z (Pi.single i 1)
  have he : Q * rowElimination i z + Q * D = Q := by
    rw [← Matrix.mul_add]
    simp [rowElimination, D]
  have h := matrix_rank_add_le (Q * rowElimination i z) (Q * D)
  rw [he] at h
  exact h.trans (Nat.add_le_add_left ((rank_mul_le_right _ _).trans (rank_vecMulVec_le _ _)) _)

private theorem rank_drop_of_killed (B : Matrix R C K) (E : Matrix R R K)
    (v : LinearMap.range B.mulVecLin) (hv : v ≠ 0) (hk : E *ᵥ v.val = 0) :
    (E * B).rank < B.rank := by
  let g := E.mulVecLin.domRestrict (LinearMap.range B.mulVecLin)
  have hm : v ∈ LinearMap.ker g := hk
  have hpos : 0 < Module.finrank K (LinearMap.ker g) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hm⟩, fun h => hv (congrArg Subtype.val h)⟩
  have he : (E * B).rank = Module.finrank K (LinearMap.range g) := by
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact congrArg (fun W : Submodule K (R → K) => Module.finrank K W)
      (LinearMap.range_domRestrict _ _).symm
  rw [he, Matrix.rank, ← g.finrank_range_add_finrank_ker]
  exact Nat.lt_add_of_pos_right hpos

theorem exists_rank_dropping_vector [Nonempty R] (B : Matrix R C K) {r : ℕ}
    (hr : B.rank ≤ r + 1) :
    ∃ v : R → K, (∃ i, v i ≠ 0) ∧ ∀ i, v i ≠ 0 →
      (rowElimination i (fun j => v j / v i) * B).rank ≤ r := by
  by_cases hsmall : B.rank ≤ r
  · exact ⟨fun _ => 1, ⟨Classical.arbitrary R, one_ne_zero⟩,
      fun _ _ => (rank_mul_le_right _ _).trans hsmall⟩
  have hpos : 0 < B.rank := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank K (LinearMap.range B.mulVecLin) from hpos)
  refine ⟨v.val, ?_, fun i hi => ?_⟩
  · by_contra! h
    exact hv (Subtype.ext (funext h))
  · have hk : rowElimination i (fun j => v.val j / v.val i) *ᵥ v.val = 0 := by
      rw [rowElimination, sub_mulVec, one_mulVec, vecMulVec_mulVec, single_dotProduct, one_mul]
      funext j
      change v.val j - v.val j / v.val i * v.val i = 0
      rw [div_mul_cancel₀ _ hi, sub_self]
    exact Nat.le_of_lt_succ ((rank_drop_of_killed B _ v hv hk).trans_le hr)

private theorem rowElimination_specialization [IsAlgClosed K] [Nonempty R]
    {S : Type*} (A : S → Matrix R C K) (v : S → R → K) (hv : ∀ s, ∃ i, v s i ≠ 0)
    (M : Matrix R C K) (hM : matrixPoint M ∈ affineZariskiClosure (Set.range (matrixPoint ∘ A)))
    (T : Set (Matrix R C K)) (hT : ∀ s i, v s i ≠ 0 →
      rowElimination i (fun j => v s j / v s i) * A s ∈ T) :
    ∃ (i : R) (z : R → K), matrixPoint (rowElimination i z * M) ∈
      affineZariskiClosure (matrixPoint '' T) := by
  obtain ⟨i, z, _, hz⟩ := projective_chart_specialization (matrixPoint ∘ A) v hv (matrixPoint M) hM
  let p (rc : R × C) : MvPolynomial ((R × C) ⊕ R) K :=
    X (.inl rc) - X (.inr rc.1) * X (.inl (i, rc.2))
  have he (U : Matrix R C K) (w : R → K) :
      (fun rc => eval (Sum.elim (matrixPoint U) w) (p rc)) =
        matrixPoint (rowElimination i w * U) := by
    funext ⟨r,c⟩
    simp [p, matrixPoint, rowElimination, Matrix.sub_mul, vecMulVec_mul, single_vecMul]
    rfl
  refine ⟨i, z, ?_⟩
  rw [← he]
  apply mapsTo_affineZariskiClosure_of_polynomial p _ hz
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, hT s i hs, (he (A s) _).symm⟩

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

theorem exists_row_quotient_of_list_border [IsAlgClosed K] [Nonempty R]
    (r : ℕ) (b : ℝ≥0) (M : Matrix R C K)
    (hM : matrixPoint M ∈ affineZariskiClosure (matrixPoint '' rankListLocus φ R C r b)) :
    ∃ Q : Matrix R R K, Fintype.card R ≤ Q.rank + r ∧ listValue φ (Q * M) ≤ b := by
  induction r generalizing M with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    rw [Matrix.one_mul]
    apply listValue_le_of_mem_closure φ hM
    rintro _ ⟨B, U, hB, hU, rfl⟩
    have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hB :
      Module.finrank K (LinearMap.range B.mulVecLin) = 0)
    have he : B = 0 := by
      apply Matrix.toLin'.injective
      rw [map_zero]
      exact LinearMap.range_eq_bot.mp hbot
    simpa [he] using hU
  | succ r ih =>
    let S := rankListLocus φ R C (r + 1) b
    choose B U hB hU he using (fun s : S => show ∃ B U : Matrix R C K,
      B.rank ≤ r + 1 ∧ listValue φ U ≤ b ∧ s.val = B + U from s.property)
    choose v hv hdrop using fun s => exists_rank_dropping_vector (B s) (hB s)
    have hrange : Set.range (matrixPoint ∘ (Subtype.val : S → Matrix R C K)) =
        matrixPoint '' S := by rw [Set.range_comp, Subtype.range_coe]
    obtain ⟨i, z, hz⟩ := rowElimination_specialization (Subtype.val : S → Matrix R C K)
      v hv M (by rw [hrange]; exact hM) (rankListLocus φ R C r b) (by
        intro s i hi
        let E := rowElimination i (fun j => v s j / v s i)
        exact ⟨E * B s, E * U s, hdrop s i hi, (listValue_mul_le φ E _).trans (hU s),
          by rw [he s, Matrix.mul_add]⟩)
    obtain ⟨Q, hQ, hval⟩ := ih _ hz
    refine ⟨Q * rowElimination i z, ?_, by rw [Matrix.mul_assoc]; exact hval⟩
    have := rank_loss_rowElimination Q i z
    omega

theorem exists_row_quotient_of_sparse_border [IsAlgClosed K] [Nonempty R]
    (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {x a b : Plane} {δ : ℝ} (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (hlen : dist a b ≤ δ) (r : ℕ) (T : ℝ) (hT : 0 ≤ T) (M : Matrix R C K)
    (hM : matrixPoint M ∈ affineZariskiClosure (matrixPoint '' rankSparseLocus R C K r T)) :
    ∃ Q : Matrix R R K, Fintype.card R ≤ Q.rank + r ∧
      (listValue φ (Q * M) : ℝ) ≤ (Fintype.card R : ℝ) *
        (T / Fintype.card R) ^ (dist a b / δ) := by
  let bound : ℝ≥0 := ⟨(Fintype.card R : ℝ) * (T / Fintype.card R) ^ (dist a b / δ),
    by positivity⟩
  apply exists_row_quotient_of_list_border φ r bound M
  intro p h
  apply hM p
  rintro _ ⟨_, ⟨B, U, hB, hU, rfl⟩, rfl⟩
  apply h
  refine ⟨_, ⟨B, U, hB, ?_, rfl⟩, rfl⟩
  have hdic := listValue_dictionary_le φ P hflat hp hd hlen (1 : Matrix R R K) U
  rw [Matrix.one_mul] at hdic
  apply NNReal.coe_le_coe.mp
  refine hdic.trans ?_
  change _ ≤ (Fintype.card R : ℝ) * (T / Fintype.card R) ^ (dist a b / δ)
  gcongr

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedQuotient
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Block pivots in a quotient of independent lists

Reading the coordinate blocks of a single row space in order produces pivots
whose dimensions telescope. A rank correction can involve every block.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module LinearMap
variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup V] [Module K V] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
theorem mem_blockKernel_iff (f : ℕ → W →ₗ[K] V) (t : ℕ) (x : W) :
    x ∈ blockKernel f t ↔ ∀ j < t, f j x = 0 := by
  induction t with
  | zero => simp [blockKernel]
  | succ t ih =>
    simp only [blockKernel, Submodule.mem_inf, LinearMap.mem_ker, ih]
    exact ⟨fun ⟨h, hlast⟩ j hj => (lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
      (h j) (fun e => e ▸ hlast), fun h => ⟨fun j hj => h j (by omega), h t (by omega)⟩⟩

theorem blockPivots_finrank_step (f : ℕ → W →ₗ[K] V) (t : ℕ) :
    finrank K (blockPivots f t) + finrank K (blockKernel f (t + 1)) =
      finrank K (blockKernel f t) := by
  let L := blockKernel f t
  let g := (f t).domRestrict L
  have he : (LinearMap.ker g).map L.subtype = blockKernel f (t + 1) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hz⟩
      exact ⟨⟨x, hx⟩, hz, rfl⟩
  have hk := (L.equivSubtypeMap (LinearMap.ker g)).finrank_eq
  rw [he] at hk
  have hr : LinearMap.range g = blockPivots f t := LinearMap.range_domRestrict ..
  rw [← hr, ← hk]
  exact g.finrank_range_add_finrank_ker

theorem sum_blockPivots_finrank (f : ℕ → W →ₗ[K] V) (t : ℕ) :
    (∑ j ∈ Finset.range t, finrank K (blockPivots f j)) + finrank K (blockKernel f t) =
      finrank K W := by
  induction t with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, blockKernel]
            exact (Submodule.topEquiv (R := K) (M := W)).finrank_eq
  | succ t ih => rw [Finset.sum_range_succ, Nat.add_assoc, blockPivots_finrank_step, ih]

/-- At a faithful list of coordinate blocks the pivot counts use every row dimension. -/
theorem sum_blockPivots_finrank_of_separating (f : ℕ → W →ₗ[K] V) (t : ℕ)
    (h : ∀ x : W, (∀ j < t, f j x = 0) → x = 0) :
    ∑ j ∈ Finset.range t, finrank K (blockPivots f j) = finrank K W := by
  have hz : blockKernel f t = ⊥ := le_bot_iff.mp fun x hx =>
    (Submodule.mem_bot K).mpr (h x ((mem_blockKernel_iff f t x).mp hx))
  have hsum := sum_blockPivots_finrank f t
  rw [hz, finrank_bot, Nat.add_zero] at hsum
  exact hsum

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedEchelon
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Echelon representatives of a shared row quotient -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module LinearMap Matrix
open scoped Classical
noncomputable section

private theorem exists_pivot_lift {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] (f : ℕ → W →ₗ[K] V) (t : ℕ) :
    ∃ g : V →ₗ[K] W, (∀ x j, j < t → f j (g x) = 0) ∧
      LinearMap.range ((f t).comp g) = blockPivots f t := by
  let L := blockKernel f t
  let h := (f t).domRestrict L
  obtain ⟨s, hs⟩ := h.rangeRestrict.exists_rightInverse_of_surjective h.range_rangeRestrict
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl (LinearMap.range h)
  let p := (LinearMap.range h).projectionOnto N hN
  let g := L.subtype.comp (s.comp p)
  refine ⟨g, fun x => (mem_blockKernel_iff f t _).mp (s (p x)).property, ?_⟩
  have he : LinearMap.range h = blockPivots f t := LinearMap.range_domRestrict ..
  rw [← he]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨s (p x), rfl⟩
  · intro y hy
    refine ⟨y, ?_⟩
    change h (s ((LinearMap.range h).projectionOnto N hN y)) = y
    rw [Submodule.projectionOnto_apply_of_mem_left hN hy]
    exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨y, hy⟩)

variable {K : Type*} [Field K] {R : Type} [Fintype R] {J : ℕ}

theorem exists_echelon_left_factor (Q : Matrix (R × Fin J) (R × Fin J) K) :
    ∃ L : Matrix (R × Fin J) (R × Fin J) K,
      (∀ (a b : R) (i j : Fin J), j < i → (L * Q) (a,i) (b,j) = 0) ∧
      (∑ i : Fin J, ((L * Q).submatrix (fun a => (a,i)) (fun b => (b,i))).rank) = Q.rank := by
  let W := LinearMap.range Q.transpose.mulVecLin
  let f (t : ℕ) : W →ₗ[K] (R → K) :=
    if ht : t < J then
      { toFun := fun w a => w.val (a, ⟨t, ht⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else 0
  have hf (i : Fin J) (w : W) (a : R) : f i.val w a = w.val (a,i) := by
    simp [f, i.isLt]
  choose g hgzero hgrange using fun i : Fin J => exists_pivot_lift f i.val
  let row (a : R) (i : Fin J) := g i (Pi.single a 1)
  choose coeff hcoeff using fun (a : R) (i : Fin J) => (row a i).property
  let L : Matrix (R × Fin J) (R × Fin J) K := fun ai => coeff ai.1 ai.2
  have hentry (a : R) (i : Fin J) (b : R) (j : Fin J) :
      (L * Q) (a,i) (b,j) = f j.val (row a i) b := by
    rw [hf, ← hcoeff a i]
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    rfl
  refine ⟨L, ?_, ?_⟩
  · intro a b i j hji
    rw [hentry]
    exact congrFun (hgzero i (Pi.single a 1) j.val hji) b
  · have hr (i : Fin J) :
        ((L * Q).submatrix (fun a => (a,i)) (fun b => (b,i))).rank =
          finrank K (blockPivots f i.val) := by
      let H := (L * Q).submatrix (fun a => (a,i)) (fun b => (b,i))
      have he : H.transpose.mulVecLin = (f i.val).comp (g i) := by
        apply (Pi.basisFun K R).ext
        intro a
        funext b
        rw [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
        exact hentry a i b i
      change H.rank = _
      rw [← Matrix.rank_transpose, Matrix.rank, he, hgrange]
    have sep (w : W) (hw : ∀ j < J, f j w = 0) : w = 0 := by
      apply Subtype.ext
      funext ⟨a,i⟩
      exact (hf i w a).symm.trans (congrFun (hw i.val i.isLt) a)
    simp_rw [hr]
    rw [Fin.sum_univ_eq_sum_range (fun t => finrank K (blockPivots f t)),
      sum_blockPivots_finrank_of_separating f J sep, ← Matrix.rank_transpose Q]
    rfl

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedListBlocks
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Additivity of list values across independent blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C D E : Type}
    [Fintype R] [Fintype C] [Fintype D] [Fintype E]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

omit [Fintype R] [Fintype C] [Fintype D] [Fintype E] in
private theorem list_reindex_entry (U : Matrix R C K) (r : D ≃ R) (c : E ≃ C)
    (i : D) (j k : E) :
    (if j = k then U (r i) (c j) else 0) = (if c j = c k then U (r i) (c j) else 0) := by
  simp

theorem listValue_reindex (U : Matrix R C K) (r : D ≃ R) (c : E ≃ C) :
    listValue φ (U.submatrix r c) = listValue φ U := by
  unfold listValue
  apply congrArg φ.val
  let e := legTriple (F := fun i => listLeg D E i ≃ listLeg R C i) r c c
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro z
  exact list_reindex_entry U r c (z 0) (z 1) (z 2)

private theorem mixed_sum_zero {A B : Fin 3 → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (y : ∀ i, A i ⊕ B i)
    (i j : Fin 3) (a : A i) (b : B j) (hi : y i = Sum.inl a) (hj : y j = Sum.inr b) :
    sumCoeff T U y = 0 := by
  apply sumCoeff_mixed
  · intro x he
    exact Sum.inl_ne_inr ((congrFun he j).trans hj)
  · intro x he
    exact Sum.inr_ne_inl ((congrFun he i).trans hi)

private theorem list_block_coeff (U : Matrix R C K) (V : Matrix D E K)
    (r : R ⊕ D) (a b : C ⊕ E) :
    (if a = b then (Matrix.fromBlocks U 0 0 V) r a else 0) =
    sumCoeff (A := listLeg R C) (B := listLeg D E) (listRaw U).coeff (listRaw V).coeff
      (legTriple (F := fun i => listLeg R C i ⊕ listLeg D E i) r a b) := by
  cases r with
  | inl r =>
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp only [Sum.inl.injEq, Matrix.fromBlocks_apply₁₁]
        refine (sumCoeff_inl (A := listLeg R C) (B := listLeg D E)
          (listRaw U).coeff (listRaw V).coeff (listCoordinates r a b)).symm.trans ?_
        apply congrArg (sumCoeff (A := listLeg R C) (B := listLeg D E)
          (listRaw U).coeff (listRaw V).coeff)
        funext i
        fin_cases i <;> rfl
      | inr b =>
        rw [ite_eq_right Sum.inl_ne_inr]
        exact (mixed_sum_zero _ _ _ 0 2 r b rfl rfl).symm
    | inr a =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ite_self]
      exact (mixed_sum_zero _ _ _ 0 1 r a rfl rfl).symm
  | inr r =>
    cases a with
    | inl a =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ite_self]
      exact (mixed_sum_zero _ _ _ 1 0 a r rfl rfl).symm
    | inr a =>
      cases b with
      | inl b =>
        rw [ite_eq_right Sum.inr_ne_inl]
        exact (mixed_sum_zero _ _ _ 2 0 b r rfl rfl).symm
      | inr b =>
        simp only [Sum.inr.injEq, Matrix.fromBlocks_apply₂₂]
        refine (sumCoeff_inr (A := listLeg R C) (B := listLeg D E)
          (listRaw U).coeff (listRaw V).coeff (listCoordinates r a b)).symm.trans ?_
        apply congrArg (sumCoeff (A := listLeg R C) (B := listLeg D E)
          (listRaw U).coeff (listRaw V).coeff)
        funext i
        fin_cases i <;> rfl

theorem listValue_fromBlocks (U : Matrix R C K) (V : Matrix D E K) :
    listValue φ (Matrix.fromBlocks U 0 0 V) = listValue φ U + listValue φ V := by
  let e := legTriple (F := fun i => listLeg (R ⊕ D) (C ⊕ E) i ≃
    listLeg R C i ⊕ listLeg D E i) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  unfold listValue
  rw [← φ.2.2.2.1, ← ofRaw_add]
  apply congrArg φ.val
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro z
  have he : (fun i => e i (z i)) =
      legTriple (F := fun i => listLeg R C i ⊕ listLeg D E i) (z 0) (z 1) (z 2) := by
    funext i
    fin_cases i <;> rfl
  refine Eq.trans ?_ ((list_block_coeff U V (z 0) (z 1) (z 2)).trans
    (congrArg (sumCoeff (A := listLeg R C) (B := listLeg D E)
      (listRaw U).coeff (listRaw V).coeff) he.symm))
  unfold listRaw
  dsimp only
  congr 1

theorem listValue_blockDiagonal {J : ℕ} (U : Fin J → Matrix R C K) :
    listValue φ (Matrix.blockDiagonal U) = ∑ j, listValue φ (U j) := by
  induction J with
  | zero =>
    have he : Matrix.blockDiagonal U = 0 := by ext ⟨_, j⟩; exact j.elim0
    rw [he, listValue_zero]
    simp
  | succ J ih =>
    have he : (Matrix.blockDiagonal U).submatrix (splitFirstBlock R J) (splitFirstBlock C J) =
        Matrix.fromBlocks (U 0) 0 0 (Matrix.blockDiagonal (fun j => U (Fin.succ j))) := by
      ext r c
      rcases r with r | ⟨r,i⟩ <;> rcases c with c | ⟨c,j⟩ <;>
        simp [splitFirstBlock, Matrix.blockDiagonal_apply, Ne.symm (Fin.succ_ne_zero _)]
    rw [← listValue_reindex φ (Matrix.blockDiagonal U) (splitFirstBlock R J) (splitFirstBlock C J),
      he, listValue_fromBlocks, ih, Fin.sum_univ_succ]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedListCount
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From block rank deficits to a lower bound on the sum of list values

This is the counting step in Section 3. The hypotheses refer to the number
of dimensions lost in each block and the spectral value after projection.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
open scoped BigOperators

theorem projected_list_sum {ι : Type*} [Fintype ι] {n ε : ℝ}
    (hn : 0 < n) (he : 0 < ε) (loss val : ι → ℝ)
    (hloss : ∀ i, 0 ≤ loss i) (hval : ∀ i, 0 ≤ val i)
    (budget : ∑ i, loss i ≤ ε * ((Fintype.card ι : ℝ) * n) / 200)
    (detect : ∀ i, loss i ≤ ε*n → (9/5 : ℝ)*n ≤ val i) :
    (1791/1000 : ℝ) * (Fintype.card ι * n) ≤ ∑ i, val i := by
  classical
  let bad := Finset.univ.filter (fun i => ε*n < loss i)
  let good := Finset.univ \ bad
  have hbad : (bad.card : ℝ) * (ε*n) ≤ ∑ i, loss i := by
    calc
      _ = ∑ _i ∈ bad, ε*n := by simp
      _ ≤ ∑ i ∈ bad, loss i := Finset.sum_le_sum fun i hi =>
        (Finset.mem_filter.mp hi).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hloss i)
  have hfrac : (bad.card : ℝ) ≤ Fintype.card ι / 200 := by
    apply (le_of_mul_le_mul_right _ (mul_pos he hn))
    calc
      _ ≤ _ := hbad.trans budget
      _ = _ := by ring
  have hcards : (good.card : ℝ) + bad.card = Fintype.card ι := by
    exact_mod_cast (by simpa [good] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad) :
      good.card + bad.card = Fintype.card ι)
  have hmany : (199/200 : ℝ) * Fintype.card ι ≤ good.card := by linarith
  calc
    _ = ((199/200 : ℝ) * Fintype.card ι) * (9/5*n) := by ring
    _ ≤ (good.card : ℝ) * (9/5*n) := by gcongr
    _ = ∑ _i ∈ good, (9/5*n) := by simp
    _ ≤ ∑ i ∈ good, val i := by
      apply Finset.sum_le_sum
      intro i hi
      apply detect
      have h := (Finset.mem_sdiff.mp hi).2
      simpa [bad] using h
    _ ≤ ∑ i, val i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hval i)

/-- A dictionary estimate of at most `1.79` times total dimension contradicts
the projected-list estimate as soon as the batch and block size are positive. -/
theorem projected_list_obstruction {ι : Type*} [Fintype ι] [Nonempty ι] {n ε : ℝ}
    (hn : 0 < n) (he : 0 < ε) (loss val : ι → ℝ)
    (hloss : ∀ i, 0 ≤ loss i) (hval : ∀ i, 0 ≤ val i)
    (budget : ∑ i, loss i ≤ ε * ((Fintype.card ι : ℝ) * n) / 200)
    (detect : ∀ i, loss i ≤ ε*n → (9/5 : ℝ)*n ≤ val i)
    (dictionary : ∑ i, val i ≤ (179/100 : ℝ) * (Fintype.card ι * n)) : False := by
  have h := (projected_list_sum hn he loss val hloss hval budget detect).trans dictionary
  have hp : 0 < (Fintype.card ι : ℝ) * n := mul_pos (by exact_mod_cast Fintype.card_pos) hn
  linarith

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedDiagonalLimit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from an echelon matrix to its diagonal blocks

Scale row block `i` by `z⁻ⁱ` and column block `j` by `zʲ`.
For a block upper triangular matrix the entries extend polynomially to zero.
Thus every polynomial test that vanishes on the scaled matrices also vanishes
on the direct sum of their diagonal blocks.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
open scoped Polynomial
variable {K I O : Type*} [Field K]

theorem block_diagonal_specialization [Infinite K] (A : Matrix O I K)
    (rowBlock : O → ℕ) (colBlock : I → ℕ)
    (htri : ∀ i j, colBlock j < rowBlock i → A i j = 0)
    (p : MvPolynomial (O × I) K)
    (h : ∀ z : K, z ≠ 0 → MvPolynomial.eval
      (fun ij => (z ^ rowBlock ij.1)⁻¹ * A ij.1 ij.2 * z ^ colBlock ij.2) p = 0) :
    MvPolynomial.eval (fun ij => if rowBlock ij.1 = colBlock ij.2 then A ij.1 ij.2 else 0) p = 0 := by
  let entry (ij : O × I) : K[X] :=
    Polynomial.C (A ij.1 ij.2) * Polynomial.X ^ (colBlock ij.2 - rowBlock ij.1)
  let P := MvPolynomial.eval₂Hom Polynomial.C entry p
  have evalP (z : K) : P.eval z =
      MvPolynomial.eval (fun ij => A ij.1 ij.2 * z ^ (colBlock ij.2 - rowBlock ij.1)) p := by
    change Polynomial.evalRingHom z (MvPolynomial.eval₂Hom Polynomial.C entry p) = _
    rw [MvPolynomial.map_eval₂Hom]
    congr 1
    ext j <;> simp [entry]
  have onUnits (z : K) (hz : z ≠ 0) : P.eval z = 0 := by
    rw [evalP, ← h z hz]
    apply congrArg (fun v : O × I → K => MvPolynomial.eval v p)
    funext ⟨i,j⟩
    by_cases le : rowBlock i ≤ colBlock j
    · have he : z ^ colBlock j = z ^ (colBlock j - rowBlock i) * z ^ rowBlock i := by
        rw [← pow_add, Nat.sub_add_cancel le]
      rw [he]
      field_simp
    · simp [htri i j (lt_of_not_ge le)]
  have zero : P = 0 := by
    apply P.eq_zero_of_infinite_isRoot
    exact ((Set.finite_singleton (0 : K)).infinite_compl).mono (fun z hz => onUnits z hz)
  have atZero := evalP 0
  have spec : (fun ij : O × I => A ij.1 ij.2 * (0 : K) ^ (colBlock ij.2 - rowBlock ij.1)) =
      (fun ij => if rowBlock ij.1 = colBlock ij.2 then A ij.1 ij.2 else 0) := by
    funext ⟨i,j⟩
    rcases lt_trichotomy (rowBlock i) (colBlock j) with hlt | he | hgt
    · simp [hlt.ne, zero_pow (Nat.sub_pos_of_lt hlt).ne']
    · simp [he]
    · simp [htri i j hgt]
  rw [spec, zero, Polynomial.eval_zero] at atZero
  exact atZero.symm

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedListSpecialization
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The spectral value of the diagonal blocks of an echelon quotient -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical BigOperators NNReal

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

private theorem scale_tensor {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
    (T : (∀ i, A i) → K) (w : ∀ i, A i → K) :
    Crossing.IsRestriction (fun x => T x * ∏ i, w i (x i)) T := by
  refine ⟨fun i x y => if x = y then w i x else 0, fun x => ?_⟩
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    have diff : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hy (funext h).symm
    obtain ⟨i, hi⟩ := diff
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp

/-- Multiplying each row and each column by its own scalar acts on separate
tensor legs. This is valid even when some scalars are zero. -/
theorem listValue_scale_le
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (A : Matrix R C K) (r : R → K) (c : C → K) :
    listValue φ (Matrix.of (fun i j => r i * A i j * c j)) ≤ listValue φ A := by
  let w : ∀ i, listLeg R C i → K :=
    Fin.cases r (Fin.cases c (Fin.cases (fun _ => 1) (fun i => i.elim0)))
  apply φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr ?_)
  change Crossing.IsRestriction (listRaw (Matrix.of (fun i j => r i * A i j * c j))).coeff
    (listRaw A).coeff
  have h := scale_tensor (A := listLeg R C) (listRaw A).coeff w
  have hc : (listRaw (Matrix.of (fun i j => r i * A i j * c j))).coeff =
      (fun x : ∀ i, listLeg R C i => (listRaw A).coeff x * ∏ i, w i (x i)) := by
    funext x
    rw [Fin.prod_univ_three]
    change (if (x 1 : C) = x 2 then r (x 0) * A (x 0) (x 1) * c (x 1) else 0) =
      (if (x 1 : C) = x 2 then A (x 0) (x 1) else 0) * (r (x 0) * c (x 1) * 1)
    split_ifs <;> ring
  rw [hc]
  exact h

/-- Passing from an upper block triangular list to its block diagonal cannot
increase its spectral value. Row and column blocks may have different sizes. -/
theorem listValue_diagonalBlocks_le [Infinite K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (A : Matrix R C K) (row : R → ℕ) (col : C → ℕ)
    (upper : ∀ i j, col j < row i → A i j = 0) :
    listValue φ (Matrix.of (fun i j => if row i = col j then A i j else 0)) ≤ listValue φ A := by
  let scaled (z : K) := Matrix.of (fun i j => (z ^ row i)⁻¹ * A i j * z ^ col j)
  let S := scaled '' {z | z ≠ 0}
  apply listValue_le_of_mem_closure φ (S := S)
  · intro p hp
    exact block_diagonal_specialization A row col upper p fun z hz =>
      hp _ ⟨scaled z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro _ ⟨z, _, rfl⟩
    exact listValue_scale_le φ A _ _

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedBlockQuotient
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single rank and support budget for independent lists -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C] {J : ℕ}
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

theorem exists_diagonal_list_quotients [Infinite K] (U : Fin J → Matrix R C K)
    (Q : Matrix (R × Fin J) (R × Fin J) K) :
    ∃ D : Fin J → Matrix R R K, (∑ i, (D i).rank) = Q.rank ∧
      ∑ i, listValue φ (D i * U i) ≤ listValue φ (Q * Matrix.blockDiagonal U) := by
  obtain ⟨L, htri, hsum⟩ := exists_echelon_left_factor Q
  let D (i : Fin J) := (L * Q).submatrix (fun a => (a,i)) (fun b => (b,i))
  let A := (L * Q) * Matrix.blockDiagonal U
  have he (a : R) (b : C) (i j : Fin J) :
      A (a,i) (b,j) = ∑ t, (L * Q) (a,i) (t,j) * U j t b := by
    simp [A, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, mul_ite]
  have hupper : ∀ (p : R × Fin J) (q : C × Fin J), q.2.val < p.2.val → A p q = 0 := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    rw [he]
    exact Finset.sum_eq_zero (fun t _ => by rw [htri a t i j h, zero_mul])
  have hdiag := listValue_diagonalBlocks_le φ A (fun p => p.2.val) (fun q => q.2.val) hupper
  have heq : Matrix.of (fun (p : R × Fin J) (q : C × Fin J) =>
      if p.2.val = q.2.val then A p q else 0) = Matrix.blockDiagonal (fun i => D i * U i) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hij : i = j
    · subst j
      simp only [Matrix.of_apply, Matrix.blockDiagonal_apply_eq, he]
      rfl
    · simp [Matrix.blockDiagonal_apply, hij, Fin.val_inj]
  rw [heq, listValue_blockDiagonal] at hdiag
  refine ⟨D, hsum, hdiag.trans ?_⟩
  unfold A
  rw [Matrix.mul_assoc]
  exact listValue_mul_le φ L _

theorem sparse_border_block_quotients [IsAlgClosed K] [Nonempty R] [Nonempty (Fin J)]
    (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {x a b : Plane} {δ : ℝ} (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (hlen : dist a b ≤ δ) (r : ℕ) (T : ℝ) (hT : 0 ≤ T) (U : Fin J → Matrix R C K)
    (hM : matrixPoint (Matrix.blockDiagonal U) ∈ affineZariskiClosure
      (matrixPoint '' rankSparseLocus (R × Fin J) (C × Fin J) K r T)) :
    ∃ D : Fin J → Matrix R R K,
      (∑ i, (Fintype.card R - (D i).rank)) ≤ r ∧
      (∑ i, (listValue φ (D i * U i) : ℝ)) ≤ (J * (Fintype.card R : ℝ)) *
        (T / (J * (Fintype.card R : ℝ))) ^ (dist a b / δ) := by
  obtain ⟨Q, hQ, hv⟩ := exists_row_quotient_of_sparse_border φ P hflat hp hd hlen r T hT _ hM
  obtain ⟨D, hD, hsum⟩ := exists_diagonal_list_quotients φ U Q
  have hcard : Fintype.card (R × Fin J) = J * Fintype.card R := by simp [mul_comm]
  rw [hcard] at hQ hv
  refine ⟨D, ?_, ?_⟩
  · have he : (∑ i, (Fintype.card R - (D i).rank)) + Q.rank = J * Fintype.card R := by
      rw [← hD, ← Finset.sum_add_distrib]
      simp [Nat.sub_add_cancel (Matrix.rank_le_card_height _)]
    omega
  · rw [← NNReal.coe_sum]
    push_cast at hv
    exact (NNReal.coe_le_coe.mpr hsum).trans hv

theorem sparse_border_obstruction [IsAlgClosed K] [Nonempty R] [Nonempty (Fin J)]
    (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {x a b : Plane} {δ ε : ℝ} (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (hlen : dist a b ≤ δ) (he : 0 < ε) (r : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (U : Fin J → Matrix R C K)
    (detect : ∀ i (Q : Matrix R R K), ((Fintype.card R - Q.rank : ℕ) : ℝ) ≤
      ε * Fintype.card R → (9/5 : ℝ) * Fintype.card R ≤ listValue φ (Q * U i))
    (rankBudget : (r : ℝ) ≤ ε * (J * (Fintype.card R : ℝ)) / 200)
    (supportBudget : (T / (J * (Fintype.card R : ℝ))) ^ (dist a b / δ) ≤ 179/100) :
    matrixPoint (Matrix.blockDiagonal U) ∉ affineZariskiClosure
      (matrixPoint '' rankSparseLocus (R × Fin J) (C × Fin J) K r T) := by
  intro hM
  obtain ⟨D, hloss, hval⟩ := sparse_border_block_quotients φ P hflat hp hd hlen r T hT U hM
  apply projected_list_obstruction (n := Fintype.card R) (by positivity) he
    (fun i => ((Fintype.card R - (D i).rank : ℕ) : ℝ))
    (fun i => (listValue φ (D i * U i) : ℝ)) (fun _ => by positivity)
    (fun _ => NNReal.coe_nonneg _) _ (fun i => detect i (D i))
  · rw [Fintype.card_fin, mul_comm (179/100 : ℝ)]
    exact hval.trans (mul_le_mul_of_nonneg_left supportBudget (by positivity))
  · rw [Fintype.card_fin]
    apply le_trans _ rankBudget
    exact_mod_cast hloss

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_GroupReindex
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport of a finite Fourier problem along a group isomorphism -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [Field K]

/-- Reindexing both the characters and the arguments transports the whole character table. -/
theorem reindex_fourierMatrix (e : G ≃+ H) :
    Matrix.reindex (characterGroupEquiv (K := K) e) e.toEquiv (fourierMatrix G K) =
      fourierMatrix H K := by
  ext χ h
  change (χ (Multiplicative.ofAdd (e (e.symm h))) : K) = _
  rw [e.apply_symm_apply]
  rfl

variable [Fintype G] [Fintype H]

/-- Both the group exponent and the order defining admissibility are isomorphism invariant. -/
theorem Admissible.of_groupEquiv (h : Admissible G K) (e : G ≃+ H) : Admissible H K := by
  rwa [Admissible, ← Fintype.card_congr e.toEquiv, ← AddMonoid.exponent_eq_of_addEquiv e]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_InverseComplexity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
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

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedCoordinates
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Symmetric coordinates for the transposed input-output list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Matrix NNReal
noncomputable section

universe u v w
variable {K : Type v} {F : Type w} [Field K] [Field F] {n : ℕ}

theorem block_matrix_as_table (B : FourierBlock.{u,v} K n) :
    ∃ (s : K) (row : Fin n ≃ Character B.G K) (col : Fin n ≃ B.G),
      s ≠ 0 ∧ B.matrix = s • (fourierMatrix B.G K).submatrix row col := by
  unfold FourierBlock.matrix
  split
  · obtain ⟨r, c, he⟩ := exists_reindex_inverseFourierMatrix B.G K B.admissible
    rw [he]
    exact ⟨_, B.points.trans r.symm, B.frequencies.trans c.symm, inv_ne_zero B.admissible.1, rfl⟩
  · exact ⟨1, B.frequencies, B.points, one_ne_zero, (one_smul _ _).symm⟩

theorem block_symmetric_coordinates (B : FourierBlock.{u,v} K n) (f : K →+* F) :
    ∃ (e : Shrink.{0} B.G ≃ Character (Shrink.{0} B.G) F)
      (r c : Shrink.{0} B.G ≃ Fin n) (s : F),
      s ≠ 0 ∧
      let H := (fourierMatrix (Shrink.{0} B.G) F).submatrix e id
      Hᵀ = H ∧ (B.matrix.map f)ᵀ.submatrix r c = s • H := by
  let g : B.G ≃+ Shrink.{0} B.G := Shrink.addEquiv.symm
  let h := (B.admissible.map f).of_groupEquiv g
  obtain ⟨self, hself⟩ := exists_symmetric_character_equiv _ _ h
  let e := Multiplicative.ofAdd.trans self.toEquiv
  obtain ⟨s, row, col, hs, he⟩ := block_matrix_as_table B
  let r := g.symm.toEquiv.trans col.symm
  let ext := (characterExtensionEquiv B.admissible f).trans (characterGroupEquiv g)
  let c := e.trans (ext.symm.trans row.symm)
  let H := (fourierMatrix (Shrink.{0} B.G) F).submatrix e id
  have hsymm : Hᵀ = H := by
    ext i j
    exact congrArg Units.val (hself j i)
  refine ⟨e, r, c, f s, by simpa using f.injective.ne hs, hsymm, ?_⟩
  have hforward : (B.matrix.map f).submatrix c r = f s • H := by
    ext i j
    rw [he]
    change f (s * _) = f s * fourierMatrix (Shrink.{0} B.G) F (e i) j
    rw [map_mul]
    congr 1
    rw [← reindex_fourierMatrix (K := F) g]
    change f (fourierMatrix B.G K (row (row.symm (ext.symm (e i)))) (col (col.symm (g.symm j)))) =
      fourierMatrix B.G F ((characterGroupEquiv g).symm (e i)) (g.symm j)
    rw [row.apply_symm_apply, col.apply_symm_apply]
    have hχ : characterExtensionEquiv B.admissible f (ext.symm (e i)) =
        (characterGroupEquiv g).symm (e i) := (characterExtensionEquiv B.admissible f).apply_symm_apply _
    change fourierMatrix B.G F (characterExtensionEquiv B.admissible f (ext.symm (e i))) (g.symm j) = _
    rw [hχ]
  change ((B.matrix.map f).submatrix c r)ᵀ = f s • H
  rw [hforward, Matrix.transpose_smul, hsymm]

variable {R D : Type} [Fintype R] [Fintype D] [DecidableEq R] [DecidableEq D]

theorem listValue_augmented_reindex
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (M Q : Matrix R R K) (H : Matrix D D K) (r c : D ≃ R) (s : K) (hs : s ≠ 0)
    (he : M.submatrix r c = s • H) :
    listValue φ (Q.submatrix r r * Matrix.fromCols (1 : Matrix D D K) H) ≤
      listValue φ (Q * Matrix.fromCols (1 : Matrix R R K) M) := by
  let e := r.sumCongr c
  let A := (Q * Matrix.fromCols (1 : Matrix R R K) M).submatrix r e
  have ha : A = Q.submatrix r r * Matrix.fromCols (1 : Matrix D D K) (s • H) := by
    unfold A
    rw [Matrix.submatrix_mul _ _ r r e r.bijective, ← he]
    congr 1
    ext i j
    cases j <;> simp [e, Matrix.one_apply]
  let scale := Sum.elim (fun _ : D => (1:K)) (fun _ : D => s⁻¹)
  have hscale : Matrix.of (fun i j => 1 * A i j * scale j) =
      Q.submatrix r r * Matrix.fromCols (1 : Matrix D D K) H := by
    rw [ha, Matrix.mul_fromCols, Matrix.mul_fromCols, Matrix.mul_smul]
    ext i j
    cases j <;> simp [scale, mul_right_comm, hs]
  rw [← hscale]
  exact (listValue_scale_le φ A (fun _ => 1) scale).trans_eq (listValue_reindex φ _ r e)

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedPairing
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pairing two triangle lists at the center of the rectangle -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Matrix
noncomputable section

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

private theorem paired_sum (U : Matrix R C K) (V : Matrix R D K) (a b : C) (c d : D) :
    (∑ r, (if a = b then U r a else 0) * (if c = d then V r c else 0)) =
    ∑ r, ∑ i, ∑ j, ∑ s, ∑ k, ∑ l, (if i = j then U r i else 0) *
      (if k = l then V s k else 0) * (eqWeight a i * eqWeight c k *
        eqWeight b j * eqWeight d l * eqWeight r s) := by
  simp [eqWeight, mul_ite, ite_mul, Finset.sum_ite_irrel]

theorem paired_list_restricts (U : Matrix R C K) (V : Matrix R D K) :
    ((phaseRaw (Uᵀ * V)).group corners).Restricts
      (((listRaw U).group leftSites).mul ((listRaw V).group rightSites)) := by
  let coord (A : Type) : (R × A × A) ≃ (∀ i, listLeg R A i) :=
    { toFun := fun p => listCoordinates p.1 p.2.1 p.2.2
      invFun := fun z => (z 0, z 1, z 2)
      left_inv := fun _ => rfl
      right_inv := fun z => by funext i; fin_cases i <;> rfl }
  let T := ((listRaw U).group leftSites).mul ((listRaw V).group rightSites)
  let e : ((R × C × C) × (R × D × D)) ≃ (∀ j, T.Leg j) :=
    ((coord C).prodCongr (coord D)).trans
      (((groupIndexEquiv leftSites (listRaw U).Leg).prodCongr
        (groupIndexEquiv rightSites (listRaw V).Leg)).trans
        (Equiv.arrowProdEquivProdArrow (Fin 5) ((listRaw U).group leftSites).Leg
          ((listRaw V).group rightSites).Leg).symm)
  refine ⟨pairMap K R C D, fun x => ?_⟩
  let f (q : ∀ j, T.Leg j) := T.coeff q * ∏ j, pairMap K R C D j (x j) (q j)
  let : DecidableEq (Fin 5) := Classical.decEq _
  refine Eq.trans ?_ (e.sum_comp f)
  simp only [Fintype.sum_prod_type]
  let z : ∀ i, phaseLeg C D i := fun i => x (corners i) ⟨i,rfl⟩
  refine (listRaw_pair U V z).trans ?_
  simp only [f, Fin.prod_univ_five]
  exact paired_sum U V (z 0) (z 2) (z 1) (z 3)

theorem paired_list_price_le (P : SpectralPlacementPrices K Plane)
    (U : Matrix R C K) (V : Matrix R D K)
    (hu : (listRaw U).coeff ≠ 0) (hv : (listRaw V).coeff ≠ 0)
    (a b c d x : Plane) :
    fourierPhasePrice P (Uᵀ * V) ![a,c,b,d] ≤
      P.price (listRaw U) ![x,a,b] + P.price (listRaw V) ![x,c,d] := by
  let sites : Fin 5 → Plane := ![a,c,b,d,x]
  have h := placed_price_mono P sites (paired_list_restricts U V)
  have hc : sites ∘ corners = ![a,c,b,d] := by funext i; fin_cases i <;> rfl
  have hl : sites ∘ leftSites = ![x,a,b] := by funext i; fin_cases i <;> rfl
  have hr : sites ∘ rightSites = ![x,c,d] := by funext i; fin_cases i <;> rfl
  rw [placed_price_mul P sites _ _ (((listRaw U).group_ne_zero_iff _).mpr hu)
    (((listRaw V).group_ne_zero_iff _).mpr hv), ← P.group, ← P.group, ← P.group,
    hc, hl, hr] at h
  exact h

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseValueLaws
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral values of sums and scalar multiples of controlled phases -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))

@[simp] theorem phasePointValue_zero : phasePointValue φ (0 : Matrix R C K) = 0 := by
  have h : (phaseRaw (0 : Matrix R C K)).coeff = 0 := by
    by_contra hn
    exact (phaseRaw_coeff_ne_zero.mp hn) rfl
  simp [phasePointValue, (ofRaw_eq_zero_iff _).mpr h, φ.2.1]

private theorem phaseRaw_coeff_add (M N : Matrix R C K) : phaseCoeffs (M + N) =
    phaseCoeffs M + phaseCoeffs N := by
  funext z
  change (phaseRaw (M + N)).coeff z = (phaseRaw M).coeff z + (phaseRaw N).coeff z
  rw [phaseRaw_coeff (M + N) z, phaseRaw_coeff M z, phaseRaw_coeff N z]
  simp only [phaseEntry]
  split <;> simp_all
  rfl

/-- Local block addition maps the direct sum of the two phases to the phase
of the matrix sum. -/
theorem phasePointValue_add_le (M N : Matrix R C K) :
    phasePointValue φ (M + N) ≤ phasePointValue φ M + phasePointValue φ N := by
  have hr : (phaseRaw (M + N)).Restricts ((phaseRaw M).add (phaseRaw N)) := by
    change Crossing.IsRestriction (phaseCoeffs (M + N)) (sumCoeff (phaseCoeffs M) (phaseCoeffs N))
    rw [phaseRaw_coeff_add]
    exact ordinary_add_restricts _ _
  have h := φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr hr)
  simpa [phasePointValue, φ.2.2.2.1] using (NNReal.coe_le_coe.mpr h)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseTensorValue
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor values obtained from the spectrum of controlled phases -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))
variable {R C S D : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype D]

theorem phasePointValue_submatrix (M : Matrix R C K) (r : S ≃ R) (c : D ≃ C) :
    phasePointValue φ (M.submatrix r c) = phasePointValue φ M := by
  simp only [phasePointValue, ofRaw_phaseRaw_submatrix]

theorem phasePointValue_kronecker (M : Matrix R C K) (N : Matrix S D K) :
    phasePointValue φ (M.kronecker N) = phasePointValue φ M * phasePointValue φ N := by
  simp only [Matrix.kronecker, phasePointValue, ofRaw_phaseRaw_kronecker, φ.2.2.2.2.1, NNReal.coe_mul]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedGramValue
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Detecting the two Fourier phases in the paired lists -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Matrix Kronecker NNReal

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))

private theorem diagonal_coeff [DecidableEq R] (x : Fin 4 → R) :
    (Raw.diagonal (Fin 4) K R).coeff x =
      if x 0 = x 2 ∧ x 1 = x 3 then (1 : Matrix R R K) (x 0) (x 1) else 0 := by
  have he (r : R) : x = (fun _ => r) ↔ x 0 = r ∧ x 1 = r ∧ x 2 = r ∧ x 3 = r := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h₀,h₁,h₂,h₃⟩
      funext i
      fin_cases i <;> assumption
  simp only [Raw.diagonal, he, Matrix.one_apply]
  rw [Finset.sum_eq_single (x 0)]
  · split_ifs <;> grind
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem phasePointValue_identity (R : Type) [Fintype R] [DecidableEq R] :
    phasePointValue ψ (1 : Matrix R R K) = Fintype.card R := by
  let e := legs (F := fun i => phaseLeg R R i ≃ R)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  have he : ofRaw (phaseRaw (1 : Matrix R R K)) = ofRaw (Raw.diagonal (Fin 4) K R) := by
    apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
    intro z
    refine (phaseRaw_coeff (1 : Matrix R R K) z).trans ?_
    refine Eq.trans ?_ (diagonal_coeff (K := K) (fun i => e i (z i))).symm
    unfold phaseEntry
    congr 1
  rw [phasePointValue, he, ofRaw_diagonal_eq_natCast,
    show ψ.val (Fintype.card R : TensorClass (Fin 4) K) = Fintype.card R from
      map_natCast (normalizedSpectrum.toRingHom ψ) _, NNReal.coe_natCast]

omit [Fintype C] in
private theorem row_supported_sum (M : Matrix R C K) (f : R → C)
    (hf : ∀ i j, j ≠ f i → M i j = 0) (a b : R) (c d : C) :
    phaseEntry M a c b d = ∑ r, (if a = r then M r (f r) else 0) *
      (if c = f r then 1 else 0) * (if b = r then 1 else 0) * (if d = f r then 1 else 0) := by
  rw [Finset.sum_eq_single a]
  · by_cases hc : c = f a
    · subst c
      simp [phaseEntry, eq_comm]
      split_ifs <;> grind
    · simp [phaseEntry, hc, hf a c hc]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem phasePointValue_le_of_row_supported (M : Matrix R C K) (f : R → C)
    (hf : ∀ i j, j ≠ f i → M i j = 0) : phasePointValue ψ M ≤ Fintype.card R := by
  have hr : (phaseRaw M).Restricts (Raw.diagonal (Fin 4) K R) := by
    let term (r : R) (_ : Fin 4) := r
    have hd : (Raw.diagonal (Fin 4) K R).coeff =
        Crossing.basisTensor (A := fun _ : Fin 4 => R) term := by
      funext x
      simp only [Raw.diagonal, Crossing.basisTensor, term]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> rfl
    change Crossing.IsRestriction (phaseRaw M).coeff (Raw.diagonal (Fin 4) K R).coeff
    rw [hd]
    apply (Crossing.restriction_basisTensor_iff term _).mpr
    let col (c : C) (r : R) : K := if c = f r then 1 else 0
    refine ⟨legs (F := fun i => phaseLeg R C i → R → K)
      (fun a r => if (a : R) = r then M r (f r) else 0) col
      (fun b r => if (b : R) = r then 1 else 0) col, ?_⟩
    intro z
    refine (phaseRaw_coeff M z).trans ?_
    simp only [Fin.prod_univ_four]
    exact row_supported_sum M f hf (z 0) (z 2) (z 1) (z 3)
  have h := ψ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr hr)
  rw [ofRaw_diagonal_eq_natCast, show ψ.val (Fintype.card R : TensorClass (Fin 4) K) =
    Fintype.card R from map_natCast (normalizedSpectrum.toRingHom ψ) _] at h
  simpa [phasePointValue] using NNReal.coe_le_coe.mpr h

theorem phasePointValue_double (H : Matrix R R K) :
    phasePointValue ψ (Matrix.fromBlocks H 0 0 H) = 2 * phasePointValue ψ H := by
  let e := (Equiv.boolProdEquivSum R).symm
  have he : Matrix.fromBlocks H 0 0 H = (Matrix.kronecker (1 : Matrix Bool Bool K) H).submatrix e e := by
    ext i j
    cases i <;> cases j <;> simp [e, Equiv.boolProdEquivSum, Matrix.kronecker]
  rw [he, phasePointValue_submatrix, phasePointValue_kronecker, phasePointValue_identity]
  simp

theorem paired_augmented_phase_bound [DecidableEq R] (H : Matrix R R K)
    (hs : Hᵀ = H) (f : R → R) (hf : ∀ i j, j ≠ f i → (Hᵀ * H) i j = 0) :
    2 * phasePointValue ψ H ≤ phasePointValue ψ ((Matrix.fromCols (1 : Matrix R R K) H)ᵀ *
      Matrix.fromCols H (1 : Matrix R R K)) +
      2 * Fintype.card R := by
  let G := (Matrix.fromCols (1 : Matrix R R K) H)ᵀ * Matrix.fromCols H (1 : Matrix R R K)
  let E := Matrix.fromBlocks H 0 0 H - G
  let p : R ⊕ R → R ⊕ R := Sum.elim Sum.inr (fun i => Sum.inl (f i))
  have hg : G = Matrix.fromBlocks H 1 (Hᵀ * H) H := by
    simp [G, Matrix.transpose_fromCols, hs]
  have he : ∀ i j, j ≠ p i → E i j = 0 := by
    intro i j h
    cases i <;> cases j <;> simp [p] at h <;> simp [E, hg]
    · rw [Matrix.one_apply, ite_eq_right (Ne.symm h)]
    · exact hf _ _ h
  have hb := phasePointValue_le_of_row_supported ψ E p he
  have ha := phasePointValue_add_le ψ G E
  rw [show G + E = Matrix.fromBlocks H 0 0 H from add_sub_cancel ..,
    phasePointValue_double] at ha
  apply ha.trans
  apply add_le_add le_rfl
  simpa [two_mul] using hb

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedDetection
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quantitative detection of a high-rank projection of the doubled list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal Matrix

private theorem gram_ratio_bound :
    (181/50 : ℝ) ^ (51/100 : ℝ) ≤ 193/100 := by
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 193/100)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 181/50)]
  norm_num

private theorem large_list_of_paired_logs {n δ Δ u v g : ℝ}
    (hn : 0 < n) (hd : 0 < δ) (hD : 0 < Δ) (hratio : δ / Δ ≤ 51/100)
    (hgap : 5 * Δ ≤ (2*δ - Δ) * Real.logb 2 n)
    (hu : 0 < u) (hv : 0 < v) (hvmax : v ≤ 2*n)
    (hpair : Δ * Real.logb 2 g ≤ δ * Real.logb 2 u + δ * Real.logb 2 v)
    (hgram : 2 * (2:ℝ) ^ (2*δ * Real.logb 2 n / Δ) ≤ g + 2*n) :
    181/100*n ≤ u := by
  let F := (2:ℝ) ^ (2*δ * Real.logb 2 n / Δ)
  have hf : 32*n ≤ F := by
    have he : 5 + Real.logb 2 n ≤ 2*δ * Real.logb 2 n / Δ :=
      (le_div_iff₀ hD).mpr (by nlinarith)
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_logb (by norm_num) (by norm_num) hn] at h
    norm_num at h
    exact h
  by_contra! hsmall
  have hgpos : 0 < g := by unfold F at hf; linarith
  have huv : u*v ≤ (181/50)*n*n := by
    nlinarith [mul_le_mul_of_nonneg_left hvmax hu.le, mul_lt_mul_of_pos_right hsmall hn]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (mul_pos hu hv) huv
  rw [Real.logb_mul hu.ne' hv.ne', Real.logb_mul (by positivity) hn.ne',
    Real.logb_mul (by norm_num) hn.ne'] at hlog
  have hexp : Real.logb 2 g ≤ δ / Δ * Real.logb 2 (181/50) + 2*δ * Real.logb 2 n / Δ := by
    rw [div_mul_eq_mul_div, ← add_div]
    exact (le_div_iff₀ hD).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog hd.le])
  have hpow := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hgpos).mp hexp
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)] at hpow
  have hrat : (2:ℝ) ^ (δ / Δ * Real.logb 2 (181/50)) ≤ 193/100 := by
    rw [← Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0:ℝ) < 181/50),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 181/50) hratio).trans gram_ratio_bound
  have hupper : g ≤ 193/100 * F := hpow.trans (mul_le_mul_of_nonneg_right hrat (by positivity))
  unfold F at *
  linarith

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

theorem listRaw_coeff_ne_zero {U : Matrix R C K} : (listRaw U).coeff ≠ 0 ↔ U ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    ext i j
    have he := congrFun h (listCoordinates i j j)
    change (if j = j then U i j else 0) = 0 at he
    simpa using he
  · rintro rfl
    funext z
    change (if (z 1 : C) = z 2 then (0 : K) else 0) = 0
    exact ite_self _

variable (P : SpectralPlacementPrices K Plane)
    (φ χ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))

theorem full_list_detection [Nonempty R] [DecidableEq R]
    {x a b c d : Plane} {δ Δ : ℝ}
    (hl : PricesListsAt P φ x a b δ) (hr : PricesListsAt P χ x c d δ)
    (hrect : ∀ (I : Type) [Fintype I] (M : Matrix I I K),
      fourierPhasePrice P M ![a,c,b,d] = Δ * Real.logb 2 (phasePointValue ψ M))
    (hd : 0 < δ) (hD : 0 < Δ) (hratio : δ / Δ ≤ 51/100)
    (hgap : 5 * Δ ≤ (2*δ - Δ) * Real.logb 2 (Fintype.card R))
    (H : Matrix R R K) (hs : Hᵀ = H)
    (f : R → R) (hf : ∀ i j, j ≠ f i → (Hᵀ * H) i j = 0)
    (hsat : phasePointValue ψ H = (2:ℝ) ^ (2*δ * Real.logb 2 (Fintype.card R) / Δ)) :
    (181/100 : ℝ) * Fintype.card R ≤ listValue φ (Matrix.fromCols (1 : Matrix R R K) H) := by
  let U := Matrix.fromCols (1 : Matrix R R K) H
  let V := Matrix.fromCols H (1 : Matrix R R K)
  let i := Classical.arbitrary R
  have hu : (listRaw U).coeff ≠ 0 := listRaw_coeff_ne_zero.mpr (by
    intro h; simpa [U] using congrFun (congrFun h i) (.inl i))
  have hv : (listRaw V).coeff ≠ 0 := listRaw_coeff_ne_zero.mpr (by
    intro h; simpa [V] using congrFun (congrFun h i) (.inr i))
  have hpair := paired_list_price_le P U V hu hv a b c d x
  rw [hrect, hl R (R ⊕ R) U, hr R (R ⊕ R) V] at hpair
  have hgram := paired_augmented_phase_bound ψ H hs f hf
  rw [hsat] at hgram
  apply large_list_of_paired_logs (by positivity) hd hD hratio hgap _ _ _ hpair hgram
  · exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ _ hu)
  · exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue χ _ hv)
  · simpa [two_mul] using NNReal.coe_le_coe.mpr (listValue_le_columns χ V)

theorem projected_list_detection [Nonempty R] [DecidableEq R]
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {x a b hub : Plane} {δ τ : ℝ}
    (hl : PricesListsAt P φ x a b δ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hτ : (dist hub a + dist hub b + dist a b) / 2 = τ) (ht : τ ≤ 1)
    (hhub : dist x hub = 1/4)
    (hexcess : (τ + 1/4 - δ) * Real.logb 2 (Fintype.card R) ≤ 11)
    (H Q : Matrix R R K)
    (hfull : (181/100 : ℝ) * Fintype.card R ≤
      listValue φ (Matrix.fromCols (1 : Matrix R R K) H))
    (hQ : ((Fintype.card R - Q.rank : ℕ) : ℝ) ≤
      (2:ℝ) ^ (-(100:ℤ)) * Fintype.card R) :
    (9/5 : ℝ) * Fintype.card R ≤ listValue φ (Q * Matrix.fromCols (1 : Matrix R R K) H) := by
  let U := Matrix.fromCols (1 : Matrix R R K) H
  obtain ⟨W, _, hr, hv⟩ := exists_low_rank_list_remainder φ Q U
  have hn : (0:ℝ) < Fintype.card R := by positivity
  have hw : (listValue φ W : ℝ) ≤ (Fintype.card R : ℝ) / 128 := by
    by_cases hz : W = 0
    · rw [hz, listValue_zero, NNReal.coe_zero]
      positivity
    have hrpos : 0 < W.rank := by
      by_contra! he
      have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero he :
        Module.finrank K (LinearMap.range W.mulVecLin) = 0)
      apply hz
      apply Matrix.toLin'.injective
      rw [map_zero]
      exact LinearMap.range_eq_bot.mp hbot
    have hrle : (W.rank : ℝ) ≤ (Fintype.card R : ℝ) / 2^100 := by
      apply (show (W.rank : ℝ) ≤ ((Fintype.card R - Q.rank : ℕ) : ℝ) by exact_mod_cast (by omega :
        W.rank ≤ Fintype.card R - Q.rank)).trans
      simpa [zpow_neg, div_eq_inv_mul] using hQ
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (show (0:ℝ) < W.rank by positivity) hrle
    rw [Real.logb_div hn.ne' (by positivity), Real.logb_pow] at hlog
    simp only [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one] at hlog
    apply listValue_le_of_price_le P φ hl hd W (by positivity)
    apply (listPrice_rank_le P hflat W x a b hub).trans
    rw [hτ, hhub, Fintype.card_sum, Nat.cast_add, ← two_mul,
      Real.logb_mul (by norm_num) hn.ne', Real.logb_div hn.ne' (by norm_num)]
    have h128 : Real.logb 2 128 = 7 := by
      rw [show (128:ℝ) = 2^7 by norm_num, Real.logb_pow]
      norm_num
    rw [h128, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    norm_num at hlog
    nlinarith
  have hval : (listValue φ U : ℝ) ≤ (listValue φ (Q * U) : ℝ) + listValue φ W :=
    NNReal.coe_le_coe.mpr hv
  change _ ≤ (listValue φ (Q * U) : ℝ)
  change _ ≤ (listValue φ U : ℝ) at hfull
  linarith

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedScales
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform thin-rectangle parameters -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
noncomputable section

theorem batch_scale_bounds {m : ℝ} (hm : 1000 ≤ Real.sqrt m) :
    BatchScaleBounds m (batchHeight m) (batchTriangle (batchHeight m))
      (batchHubTriangle (batchHeight m)) := by
  have hs : 0 < Real.sqrt m := by linarith
  have hmpos := Real.sqrt_pos.mp hs
  let L := batchHeight m
  let d := Real.sqrt (L^2+1)
  let h := Real.sqrt (1/16 + L^2/4)
  have hL : 0 < L := by unfold L batchHeight; positivity
  have hL' : L ≤ 1/100 := (div_le_iff₀ hs).mpr (by linarith)
  have hLm : L^2 * m = 256/25 := by
    unfold L batchHeight
    rw [div_pow, Real.sq_sqrt hmpos.le, div_mul_cancel₀ _ hmpos.ne']
    norm_num
  have hd2 : d^2 = L^2 + 1 := Real.sq_sqrt (by positivity)
  have hdpos : 0 ≤ d := Real.sqrt_nonneg _
  have hd : 1 ≤ d := by nlinarith
  have hd' : d ≤ 101/100 := by nlinarith
  have hg : 5 * (L+1) ≤ (d-1)*m := by
    have he : (d-1)*m*(d+1) = 256/25 := by
      calc
        _ = (d^2-1)*m := by ring
        _ = _ := by rw [hd2]; nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < d+1 by linarith)
    rw [he]
    nlinarith
  have hh : h ≤ 1/4 + L^2/2 := by
    have hh2 : h^2 = 1/16 + L^2/4 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (L^2)]
  change BatchScaleBounds m L ((L+d)/2) (L/2+h)
  refine ⟨hL, hL', by linarith, by linarith, (div_le_iff₀ (by positivity)).mpr (by linarith),
    by nlinarith, by nlinarith, ?_⟩
  have he : L/2+h+1/4-(L+d)/2 ≤ L^2/2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right he hmpos.le]

theorem batch_dictionary_exponent {m : ℝ} (hm : 1000 ≤ Real.sqrt m) :
    ((2:ℝ) ^ (Real.sqrt m / 8)) ^
      (batchHeight m / batchTriangle (batchHeight m)) ≤ 179/100 := by
  have hs : 0 < Real.sqrt m := by linarith
  have hd := (batch_scale_bounds hm).half_le
  have hdpos : 0 < batchTriangle (batchHeight m) := by linarith
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply le_trans (b := (2:ℝ) ^ (4/5 : ℝ))
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hdpos).mpr
    have he : Real.sqrt m / 8 * batchHeight m = 2/5 := by
      unfold batchHeight
      field_simp
      ring
    linarith
  · apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 179/100)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedGeometry
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common triangle and rectangle placements for the batch -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical
noncomputable section

private theorem batch_plane_dist (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a,b] : Plane) (WithLp.toLp 2 ![c,d]) =
      Real.sqrt ((a-c)^2 + (b-d)^2) := by
  simp [PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.dist_eq]

theorem batch_vertical {L : ℝ} (hL : 0 ≤ L) :
    dist (rectangleSites L 1 0) (rectangleSites L 1 2) = L ∧
    dist (rectangleSites L 1 1) (rectangleSites L 1 3) = L := by
  constructor <;> simp [rectangleSites, batch_plane_dist, show L/2 - -L/2 = L by ring, Real.sqrt_sq hL]

theorem batch_center_dist (L : ℝ) (i : Fin 4) :
    dist batchCenter (rectangleSites L 1 i) = Real.sqrt (L^2 + 1) / 2 := by
  have he : Real.sqrt ((L^2 + 1)/4) = Real.sqrt (L^2 + 1) / 2 := by
    rw [Real.sqrt_div (by positivity)]
    norm_num
  rw [← he]
  fin_cases i
  · exact (batch_plane_dist 0 0 (-1/2) (L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (batch_plane_dist 0 0 (1/2) (L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (batch_plane_dist 0 0 (-1/2) (-L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (batch_plane_dist 0 0 (1/2) (-L/2)).trans (congrArg Real.sqrt (by ring))

theorem batch_hub_dist : dist batchCenter batchHub = 1/4 := by
  rw [batchCenter, batchHub, batch_plane_dist]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  norm_num

theorem batch_hub_semiperimeter {L : ℝ} (hL : 0 ≤ L) :
    (dist batchHub (rectangleSites L 1 0) + dist batchHub (rectangleSites L 1 2) +
      dist (rectangleSites L 1 0) (rectangleSites L 1 2)) / 2 = batchHubTriangle L := by
  rw [(batch_vertical hL).1]
  have he (y : ℝ) (hy : y^2 = L^2/4) :
      dist batchHub (WithLp.toLp 2 ![-1/2,y]) = Real.sqrt (1/16 + L^2/4) := by
    rw [batchHub, batch_plane_dist]
    exact congrArg Real.sqrt (by nlinarith)
  change (dist batchHub (WithLp.toLp 2 ![-1/2,L/2]) +
    dist batchHub (WithLp.toLp 2 ![-1/2,-L/2]) + L) / 2 = _
  rw [he _ (by ring), he _ (by ring), batchHubTriangle]
  ring

variable {K : Type*} [Field K] (P : SpectralPlacementPrices K Plane)

theorem exists_batch_triangle_points
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {L : ℝ} (hL : 0 < L) :
    ∃ φ χ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop),
      PricesListsAt P φ batchCenter (rectangleSites L 1 0) (rectangleSites L 1 2) (batchTriangle L) ∧
      PricesListsAt P χ batchCenter (rectangleSites L 1 1) (rectangleSites L 1 3) (batchTriangle L) := by
  obtain ⟨hl, hr⟩ := batch_vertical hL.le
  obtain ⟨φ, hφ⟩ := exists_list_triangle_point P hflat batchCenter _ _ (hl.symm ▸ hL)
  obtain ⟨χ, hχ⟩ := exists_list_triangle_point P hflat batchCenter _ _ (hr.symm ▸ hL)
  rw [batch_center_dist, batch_center_dist, hl] at hφ
  rw [batch_center_dist, batch_center_dist, hr] at hχ
  have he : (Real.sqrt (L^2+1)/2 + Real.sqrt (L^2+1)/2 + L)/2 = batchTriangle L := by
    unfold batchTriangle
    ring
  rw [he] at hφ hχ
  exact ⟨φ, χ, hφ, hχ⟩

theorem exists_batch_rectangle_point {L : ℝ} (hL : 0 < L)
    (hnorm : P.price (Raw.diagonal (Fin 4) K (Fin 2)) (rectangleSites L 1) = L+1) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop),
      ∀ (I : Type) [Fintype I] (M : Matrix I I K),
      fourierPhasePrice P M (rectangleSites L 1) = (L+1) * Real.logb 2 (phasePointValue ψ M) := by
  rcases placed_price_normalized_or_collapsed P (rectangleSites L 1) with hc | ⟨ψ, t, _, he⟩
  · rw [hc] at hnorm
    linarith
  have ht : t = L+1 := by
    rw [he, rawLogPrice, ofRaw_diagonal_eq_natCast,
      show ψ.val (Fintype.card (Fin 2) : TensorClass (Fin 4) K) = Fintype.card (Fin 2) from
        map_natCast (normalizedSpectrum.toRingHom ψ) _] at hnorm
    simpa using hnorm
  subst t
  exact ⟨ψ, fun _ _ M => he (phaseRaw M)⟩

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedBlockDetection
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous detection of arbitrary Fourier blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal Matrix
noncomputable section

variable {K F : Type*} [Field K] [Field F] {n J : ℕ}

private theorem symmetric_table_gram {G : Type} [AddCommGroup G] [Fintype G]
    (h : Admissible G F) (e : G ≃ Character G F) (i j : G) (hne : j ≠ -i) :
    let H := (fourierMatrix G F).submatrix e id
    (Hᵀ * H) i j = 0 := by
  change (∑ k, fourierMatrix G F (e k) i * fourierMatrix G F (e k) j) = 0
  rw [e.sum_comp (fun t => fourierMatrix G F t i * fourierMatrix G F t j)]
  exact (fourier_gram_entry G h i j).trans (ite_eq_right (Ne.symm hne))

theorem batch_rank_sparse_obstruction [IsAlgClosed F] [Nonempty (Fin J)]
    (P : SpectralPlacementPrices F Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    (hnorm : ∀ L : ℝ, 0 < L →
      P.price (Raw.diagonal (Fin 4) F (Fin 2)) (rectangleSites L 1) = L+1)
    (hsat : ∀ (G : Type) [AddCommGroup G] [Fintype G], Admissible G F →
      ∀ (e : G ≃ Character G F) (L : ℝ), 0 < L →
      rectanglePrice (fourierPhasePrice P) ((fourierMatrix G F).submatrix e id) L 1 =
        (L + Real.sqrt (L^2 + 1^2)) * Real.logb 2 (Fintype.card G))
    (f : K →+* F) (B : Fin J → FourierBlock K n) (hn : 2 ≤ n)
    (hm : 1000 ≤ Real.sqrt (Real.logb 2 n))
    (r : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hr : (r : ℝ) ≤ (2:ℝ)^(-(100:ℤ)) * (J * (n:ℝ)) / 200)
    (ht : T ≤ J * (n:ℝ) * (2:ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) :
    matrixPoint (Matrix.blockDiagonal (fun j => blockInputOutput f (B j))) ∉
      affineZariskiClosure (matrixPoint ''
        rankSparseLocus (Fin n × Fin J) ((Fin n ⊕ Fin n) × Fin J) F r T) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let m := Real.logb 2 n
  let L := batchHeight m
  let δ := batchTriangle L
  let S : BatchScaleBounds m L δ (batchHubTriangle L) := batch_scale_bounds hm
  have hd : 0 < δ := lt_of_lt_of_le (by norm_num) S.half_le
  obtain ⟨φ, χ, hl, hright⟩ := exists_batch_triangle_points P hflat S.height_pos
  obtain ⟨ψ, hψ⟩ := exists_batch_rectangle_point P S.height_pos (hnorm _ S.height_pos)
  have hvert := (batch_vertical S.height_pos.le).1
  apply sparse_border_obstruction φ P hflat hl hd _ (show 0 < (2:ℝ)^(-(100:ℤ)) by positivity)
    r T hT
  · intro j Q hQ
    let A := B j
    let G := Shrink.{0} A.G
    let g : A.G ≃+ G := Shrink.addEquiv.symm
    have hcard : Fintype.card G = n := (Fintype.card_congr g.toEquiv).symm.trans A.card_group
    have had : Admissible G F := (A.admissible.map f).of_groupEquiv g
    obtain ⟨e, row, col, s, hs, hsymm, he⟩ := block_symmetric_coordinates A f
    let H := (fourierMatrix G F).submatrix e id
    have hprice : phasePointValue ψ H = (2:ℝ) ^ (2*δ * Real.logb 2 (Fintype.card G) / (L+1)) := by
      have hh := hsat G had e L S.height_pos
      change fourierPhasePrice P H (rectangleSites L 1) = _ at hh
      rw [hψ] at hh
      have hnz : H ≠ 0 := by
        intro hz
        have h := congrFun (congrFun hz (e.symm 1)) 0
        simp [H, fourierMatrix] at h
      have hpos : 0 < phasePointValue ψ H := by
        exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue ψ _ (phaseRaw_coeff_ne_zero.mpr hnz))
      have heq : 2*δ * Real.logb 2 (Fintype.card G) / (L+1) = Real.logb 2 (phasePointValue ψ H) := by
        apply (div_eq_iff (by linarith [S.height_pos] : L+1 ≠ 0)).mpr
        unfold δ batchTriangle
        rw [mul_comm (Real.logb 2 (phasePointValue ψ H)), hh]
        ring_nf
      rw [heq, Real.rpow_logb (by norm_num) (by norm_num) hpos]
    have hfull := full_list_detection P φ χ ψ hl hright hψ hd (by linarith [S.height_pos])
      S.ratio (by rw [hcard]; exact S.gap) H hsymm (fun i => -i) (symmetric_table_gram had e) hprice
    have hdet := projected_list_detection P φ hflat hl hd S.triangle_le
      (batch_hub_semiperimeter S.height_pos.le) S.hub_le batch_hub_dist
      (by rw [hcard]; exact S.excess) H (Q.submatrix row row) hfull (by
        rw [Matrix.rank_submatrix, hcard]
        simpa using hQ)
    rw [hcard] at hdet
    rw [Fintype.card_fin]
    exact hdet.trans (NNReal.coe_le_coe.mpr
      (listValue_augmented_reindex φ (A.matrix.map f)ᵀ Q H row col s hs he))
  · simpa using hr
  · rw [Fintype.card_fin, hvert]
    apply le_trans _ (batch_dictionary_exponent hm)
    apply Real.rpow_le_rpow (by positivity) _ (div_nonneg S.height_pos.le hd.le)
    have hJ : 0 < J := Fin.pos_iff_nonempty.mpr inferInstance
    exact (div_le_iff₀ (by positivity : 0 < (J:ℝ)*n)).mpr (by rw [mul_comm]; exact ht)
  · rw [hvert]
    linarith [S.height_le, S.half_le]

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Feedback_FeedbackTransfer
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.Feedback.signalSeries_input
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rational transfer and its specializations

The common denominator is the determinant of the delayed state pencil. Its
value is one at zero, and is nonzero at one precisely for regular systems.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Feedback

open Matrix Polynomial
noncomputable section

variable {K I O : Type*} [Field K] {s : ℕ} (F : Feedback K I O s)

variable {R : Type*} [CommRing R]

theorem map_statePencil (φ : K[X] →+* R) :
    F.statePencil.map φ = 1 - φ X • F.stateMatrix.map (φ.comp C) := by
  ext i j
  simp [statePencil, Matrix.one_apply]
  exact mul_comm _ _

theorem map_transferDenom (φ : K[X] →+* R) :
    φ F.transferDenom = (1 - φ X • F.stateMatrix.map (φ.comp C)).det := by
  simpa only [transferDenom, RingHom.map_det, RingHom.mapMatrix_apply] using
    congrArg Matrix.det (F.map_statePencil φ)

private theorem map_poly_smul {m n : Type*} (φ : K[X] →+* R) (p : K[X])
    (M : Matrix m n K[X]) :
    (p • M).map φ = φ p • M.map φ := by
  ext; simp

theorem map_transferNumer (φ : K[X] →+* R) :
    F.transferNumer.map φ = φ F.transferDenom • F.readInput.map (φ.comp C) +
      F.readState.map (φ.comp C) * (F.statePencil.map φ).adjugate *
        (φ X • F.inputMatrix.map (φ.comp C)) := by
  simp only [transferNumer, Matrix.map_add _ (map_add φ), Matrix.map_mul, map_poly_smul,
    ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  rfl

private theorem map_eval_C {m n : Type*} (M : Matrix m n K) (z : K) :
    M.map ((evalRingHom z).comp C) = M := by
  ext; simp

theorem eval_transferDenom (z : K) :
    F.transferDenom.eval z = (1 - z • F.stateMatrix).det := by
  simpa only [coe_evalRingHom, eval_X, map_eval_C] using
    F.map_transferDenom (evalRingHom z)

@[simp] theorem eval_zero_transferDenom : F.transferDenom.eval 0 = 1 := by
  simp [eval_transferDenom]

theorem eval_one_transferDenom : F.transferDenom.eval 1 = (1 - F.stateMatrix).det := by
  simp [eval_transferDenom]

theorem transferDenom_ne_zero : F.transferDenom ≠ 0 := by
  intro h
  simpa [h] using F.eval_zero_transferDenom

/-- Regularity at any point where the common denominator survives, for the
reduced denominators of every individual rational entry. -/
theorem rationalTransfer_regularAt {z : K} (hz : F.transferDenom.eval z ≠ 0) (o : O) (i : I) :
    (F.rationalTransfer o i).denom.eval z ≠ 0 := by
  obtain ⟨d, hd⟩ := RatFunc.denom_div_dvd (F.transferNumer o i) F.transferDenom
  intro hr
  apply hz
  change (algebraMap K[X] (RatFunc K) (F.transferNumer o i) /
    algebraMap K[X] (RatFunc K) F.transferDenom).denom.eval z = 0 at hr
  rw [hd, eval_mul, hr, zero_mul]

/-- Evaluation of the nonreduced common-denominator expression is valid at
all regular points of the state pencil. -/
theorem eval_rationalTransfer_entry {z : K} (hz : F.transferDenom.eval z ≠ 0)
    (o : O) (i : I) :
    RatFunc.eval (RingHom.id K) z (F.rationalTransfer o i) =
      (F.transferNumer o i).eval z / F.transferDenom.eval z := by
  have h := (RatFunc.num_mul_eq_mul_denom_iff F.transferDenom_ne_zero).mpr
    (show F.rationalTransfer o i = _ from rfl)
  have he := congrArg (eval z) h
  simp only [eval_mul] at he
  change (F.rationalTransfer o i).num.eval z / (F.rationalTransfer o i).denom.eval z = _
  exact (div_eq_div_iff (F.rationalTransfer_regularAt hz o i) hz).mpr he

section Field

variable {L : Type*} [Field L]

/-- The normalized numerator is the resolvent formula of the manuscript
whenever the denominator is nonzero. -/
theorem normalized_transferNumer (φ : K[X] →+* L) (h : φ F.transferDenom ≠ 0) :
    (φ F.transferDenom)⁻¹ • F.transferNumer.map φ =
      F.readInput.map (φ.comp C) + F.readState.map (φ.comp C) *
        (F.statePencil.map φ)⁻¹ * (φ X • F.inputMatrix.map (φ.comp C)) := by
  have hdet : φ F.transferDenom = (F.statePencil.map φ).det :=
    φ.map_det F.statePencil
  rw [F.map_transferNumer, smul_add, smul_smul, inv_mul_cancel₀ h, one_smul,
    Matrix.inv_def, Ring.inverse_eq_inv, ← hdet, Matrix.mul_smul (F.readState.map (φ.comp C)) _ _, Matrix.smul_mul]

/-- The delayed rational transfer evaluated at any regular scalar delay. -/
theorem eval_rationalTransfer {z : K} (hz : F.transferDenom.eval z ≠ 0) :
    F.rationalTransfer.map (RatFunc.eval (RingHom.id K) z) =
      F.readInput + F.readState * (1 - z • F.stateMatrix)⁻¹ * (z • F.inputMatrix) := by
  have h := F.normalized_transferNumer (evalRingHom z) hz
  rw [F.map_statePencil] at h
  simp only [map_eval_C, coe_evalRingHom, eval_X] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext o i
  simp [eval_rationalTransfer_entry F hz, div_eq_mul_inv, mul_comm]

@[simp] theorem eval_zero_rationalTransfer :
    F.rationalTransfer.map (RatFunc.eval (RingHom.id K) 0) = F.readInput := by
  simp [F.eval_rationalTransfer (z := 0) (by simp)]

theorem eval_one_rationalTransfer (h : F.Regular) :
    F.rationalTransfer.map (RatFunc.eval (RingHom.id K) 1) = F.matrix := by
  simp [F.eval_rationalTransfer (z := 1) (by rwa [eval_one_transferDenom]), matrix]

end Field

end
end Feedback

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Feedback_WalkCount
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.Feedback.eval_zero_rationalTransfer _root_.OAI.LinearAlgebra.FiniteFourier.Feedback.eval_zero_transferDenom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short-walk supports in a binary feedback system

All tensor slots share one delay variable. A first slot that has reached an input
fixes its column label and disappears without consuming a bit. Visiting a state
consumes one bit and selects one of two predecessors. Induction on total degree
and number of slots therefore counts endpoints without encoding the individual
walk lengths, even when the state graph has cycles.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators Classical

namespace Feedback

noncomputable section

open PowerSeries

variable {K I O : Type*} [Field K] {s : ℕ} (F : Feedback K I O s)

theorem signalSeries_state (a : Fin s) (x : I) :
    F.signalSeries (.inr a) x = X *
      (C (F.equation a).leftCoeff * F.signalSeries (F.equation a).left x +
       C (F.equation a).rightCoeff * F.signalSeries (F.equation a).right x) := by
  ext n
  cases n with
  | zero => simp [signalSeries, signalCoeff]
  | succ n => simp [signalSeries, signalCoeff, BinaryGate.eval, coeff_succ_X_mul, coeff_C_mul]

/-- A coefficient row tested on the state registers evaluates the chosen predecessor
when it is a state, and gives zero when it is an input. -/
private theorem statePart {W Z : Type*} [Fintype Z] [DecidableEq (W ⊕ Z)] (w : W ⊕ Z) (c : K) (v : Z → K) :
    ∑ a, Pi.single (M := fun _ => K) w c (.inr a) * v a =
      Sum.elim (fun _ => 0) (fun a => c * v a) w := by
  classical
  cases w with
  | inl i => simp
  | inr a => simp [Pi.single_apply, ite_mul]

private theorem oneStateCoeff (a : Fin s) (x : I) :
    F.signalCoeff 1 (.inr a) x = F.inputMatrix a x := by
  let _ : DecidableEq (I ⊕ Fin s) := Classical.decEq _
  simp only [signalCoeff, BinaryGate.eval, inputMatrix, gateRow, Pi.add_apply]
  let g := F.equation a
  change g.leftCoeff * F.signalCoeff 0 g.left x + g.rightCoeff * F.signalCoeff 0 g.right x =
    Pi.single (M := fun _ => K) g.left g.leftCoeff (.inl x) + Pi.single (M := fun _ => K) g.right g.rightCoeff (.inl x)
  have h (w : I ⊕ Fin s) (v : K) :
      v * F.signalCoeff 0 w x = Pi.single (M := fun _ => K) w v (.inl x) := by
    cases w <;> simp [signalCoeff, Pi.single_apply, eq_comm, mul_ite]
  rw [h, h]

/-- The coefficient obtained after visiting `n+1` states is the usual matrix walk
sum, including repeated state visits. -/
theorem signalCoeff_state (n : ℕ) (a : Fin s) (x : I) :
    F.signalCoeff (n + 1) (.inr a) x = (F.stateMatrix ^ n * F.inputMatrix) a x := by
  classical
  let _ : DecidableEq (I ⊕ Fin s) := Classical.decEq _
  induction n generalizing a with
  | zero => simpa using F.oneStateCoeff a x
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    simp only [signalCoeff, BinaryGate.eval, stateMatrix, gateRow, Pi.add_apply]
    let g := F.equation a
    let v (b : Fin s) := (F.stateMatrix ^ n * F.inputMatrix) b x
    change g.leftCoeff * F.signalCoeff (n + 1) g.left x +
        g.rightCoeff * F.signalCoeff (n + 1) g.right x =
      ∑ b, (Pi.single (M := fun _ => K) g.left g.leftCoeff (.inr b) + Pi.single (M := fun _ => K) g.right g.rightCoeff (.inr b)) * v b
    simp_rw [add_mul, Finset.sum_add_distrib, statePart]
    have h (w : I ⊕ Fin s) (c : K) : c * F.signalCoeff (n + 1) w x =
        Sum.elim (fun _ => 0) (fun b => c * v b) w := by
      cases w with
      | inl a => simp [signalCoeff]
      | inr b => exact congrArg (c * ·) (ih b)
    rw [h, h]

/-- The direct term of the delay transfer is the input-to-output readout matrix. -/
theorem coeff_zero_delaySeries (o : O) (x : I) :
    PowerSeries.coeff 0 (F.delaySeries o x) = F.readInput o x := by
  cases h : F.output o with
  | zero => simp [delaySeries, h, readInput, readRow]
  | scaled c w =>
    cases w <;> simp [delaySeries, h, readInput, readRow, signalSeries, signalCoeff,
      coeff_C_mul, Pi.single_apply, eq_comm, mul_ite]

/-- The positive-degree transfer coefficients are `E C^n T` for degree `n+1`. -/
theorem coeff_succ_delaySeries (n : ℕ) (o : O) (x : I) :
    PowerSeries.coeff (n + 1) (F.delaySeries o x) =
      (F.readState * F.stateMatrix ^ n * F.inputMatrix) o x := by
  let _ : DecidableEq (I ⊕ Fin s) := Classical.decEq _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  cases h : F.output o with
  | zero => simp [delaySeries, h, readState, readRow]
  | scaled c w =>
    simp only [delaySeries, h, coeff_C_mul, signalSeries, coeff_mk, readState, readRow]
    rw [statePart w c (fun a => (F.stateMatrix ^ n * F.inputMatrix) a x)]
    cases w with
    | inl a => simp [signalCoeff]
    | inr a => simp [F.signalCoeff_state]

private theorem product_cons {j : ℕ} (p : I ⊕ Fin s) (ps : Fin j → I ⊕ Fin s)
    (x : Fin (j + 1) → I) :
    F.signalProduct (Fin.cons p ps) x = F.signalSeries p (x 0) * F.signalProduct ps (Fin.tail x) := by
  simp [signalProduct, Fin.prod_univ_succ, Fin.tail]

variable [Fintype I]

private theorem mem_walkSupport (n : ℕ) {j : ℕ} (p : Fin j → I ⊕ Fin s) (x : Fin j → I) :
    x ∈ F.walkSupport n p ↔ PowerSeries.coeff n (F.signalProduct p x) ≠ 0 := by
  simp [walkSupport]

/-- For arbitrary starting signals, all tuples of walks with total length `n` have
at most `2^n` different tuples of endpoints with nonzero coefficients. -/
theorem card_walkSupport (n j : ℕ) (p : Fin j → I ⊕ Fin s) :
    (F.walkSupport n p).card ≤ 2 ^ n := by
  classical
  cases j with
  | zero =>
    exact (Finset.card_le_univ _).trans (by simp; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
  | succ j =>
    let ps := Fin.tail p
    have hp : Fin.cons (p 0) ps = p := Fin.cons_self_tail p
    cases he : p 0 with
    | inl a =>
      have hsub : F.walkSupport n p ⊆
          (F.walkSupport n ps).image (fun xs => Fin.cons a xs) := by
        intro x hx
        have h := (F.mem_walkSupport _ _ _).mp hx
        rw [← hp, he, F.product_cons, F.signalSeries_input] at h
        by_cases ha : a = x 0
        · rw [ite_eq_left ha, one_mul] at h
          exact Finset.mem_image.mpr ⟨Fin.tail x, (F.mem_walkSupport _ _ _).mpr h,
            ha ▸ Fin.cons_self_tail x⟩
        · simp [ha] at h
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (card_walkSupport n j ps))
    | inr a =>
      let g := F.equation a
      cases n with
      | zero =>
        have he' : F.walkSupport 0 p = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have h := (F.mem_walkSupport _ _ _).mp hx
          rw [← hp, he, F.product_cons, F.signalSeries_state, mul_assoc,
            coeff_zero_X_mul] at h
          exact h rfl
        simp [he']
      | succ n =>
        let l : Fin (j + 1) → I ⊕ Fin s := Fin.cons g.left ps
        let r : Fin (j + 1) → I ⊕ Fin s := Fin.cons g.right ps
        have hsub : F.walkSupport (n + 1) p ⊆ F.walkSupport n l ∪ F.walkSupport n r := by
          intro x hx
          by_contra! hneg
          rw [Finset.mem_union, not_or] at hneg
          have hl : PowerSeries.coeff n (F.signalProduct l x) = 0 := by
            simpa [F.mem_walkSupport] using hneg.1
          have hr : PowerSeries.coeff n (F.signalProduct r x) = 0 := by
            simpa [F.mem_walkSupport] using hneg.2
          have h := (F.mem_walkSupport _ _ _).mp hx
          rw [← hp, he, F.product_cons, F.signalSeries_state, mul_assoc, coeff_succ_X_mul,
            add_mul, mul_assoc, mul_assoc, map_add, coeff_C_mul, coeff_C_mul] at h
          rw [← F.product_cons, ← F.product_cons] at h
          apply h
          change g.leftCoeff * PowerSeries.coeff n (F.signalProduct l x) +
              g.rightCoeff * PowerSeries.coeff n (F.signalProduct r x) = 0
          simp [hl, hr]
        calc
          _ ≤ (F.walkSupport n l ∪ F.walkSupport n r).card := Finset.card_le_card hsub
          _ ≤ (F.walkSupport n l).card + (F.walkSupport n r).card := Finset.card_union_le _ _
          _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add
            (card_walkSupport n (j + 1) l) (card_walkSupport n (j + 1) r)
          _ = _ := by rw [pow_succ]; omega
termination_by (n, j)

/-- The small-price walk bound for actual circuit readouts, including free zero outputs,
repeated reads and arbitrary scaling. -/
theorem card_outputSupport (n j : ℕ) (row : Fin j → O) :
    (F.outputSupport n row).card ≤ 2 ^ n := by
  classical
  by_cases hzero : ∃ t, F.output (row t) = .zero
  · obtain ⟨t, ht⟩ := hzero
    have h : F.outputSupport n row = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x
      have hz : (∏ a, F.delaySeries (row a) (x a)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (by simp [delaySeries, ht])
      simp [outputSupport, hz]
    simp [h]
  · have hscaled (a : Fin j) : ∃ c p, F.output (row a) = .scaled c p := by
      cases he : F.output (row a) with
      | zero => exact (hzero ⟨a, he⟩).elim
      | scaled c p => exact ⟨c, p, rfl⟩
    choose c p hp using hscaled
    apply (Finset.card_le_card (s := F.outputSupport n row) (t := F.walkSupport n p) ?_).trans
      (F.card_walkSupport n j p)
    intro x hx
    have hprod : (∏ a, F.delaySeries (row a) (x a)) =
        PowerSeries.C (R := K) (∏ a, c a) * F.signalProduct p x := by
      simp [delaySeries, hp, Finset.prod_mul_distrib, map_prod, signalProduct]
    rw [F.mem_walkSupport]
    simp only [outputSupport, Finset.mem_filter, Finset.mem_univ, true_and, hprod,
      PowerSeries.coeff_C_mul] at hx
    exact right_ne_zero_of_mul hx

end
end Feedback

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedDelay
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Delay dilation in a Vandermonde basis

Evaluate the polynomial transfer numerator at distinct scalar delays. In the
monomial basis on the time slots, truncate the walks just before degree d.
All tails factor through the same s states. Clearing the denominator before
evaluation keeps the family polynomial when the delays coalesce at one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {I O : Type} {s : ℕ} (F : Feedback K I O s)

theorem delayNumerator_one (h : F.Regular) : delayNumerator F 1 = F.matrix := by
  have hn : F.transferDenom.eval 1 ≠ 0 := by rwa [F.eval_one_transferDenom]
  rw [← F.eval_one_rationalTransfer h]
  ext o i
  simp [delayNumerator, F.eval_rationalTransfer_entry hn, div_eq_mul_inv, mul_comm]

private theorem delay_map_eval {m n : Type*} (M : Matrix m n K) (z : K) :
    M.map ((evalRingHom z).comp C) = M := by
  ext; simp

private theorem delay_direct (z : K) :
    delayNumerator F z = delayWeight F z • F.readInput +
      z • (delayState F z * F.inputMatrix) := by
  unfold delayNumerator delayWeight delayState
  rw [F.map_transferNumer, F.map_statePencil]
  simp only [delay_map_eval, coe_evalRingHom, eval_X, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_smul, mul_comm z (F.transferDenom.eval 1)⁻¹]

private theorem delay_recurrence (z : K) :
    delayState F z = delayWeight F z • F.readState + z • (delayState F z * F.stateMatrix) := by
  have eq : delayState F z * (1 - z • F.stateMatrix) = delayWeight F z • F.readState := by
    unfold delayState delayWeight
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, F.eval_transferDenom z]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at eq
  exact sub_eq_iff_eq_add.mp eq

private theorem delay_truncate (z : K) (h : ℕ) :
    delayNumerator F z =
      delayWeight F z • (∑ k ∈ Finset.range (h+1), z^k • walkCoeff F k) +
      z^(h+1) • (delayState F z * (F.stateMatrix ^ h * F.inputMatrix)) := by
  induction h with
  | zero =>
    have hz : walkCoeff F 0 = F.readInput := Matrix.ext F.coeff_zero_delaySeries
    simpa [hz] using delay_direct F z
  | succ h ih =>
    have hs : walkCoeff F (h+1) = F.readState * F.stateMatrix ^ h * F.inputMatrix :=
      Matrix.ext (F.coeff_succ_delaySeries h)
    rw [ih, Finset.sum_range_succ _ (h+1), hs, smul_add, add_assoc]
    congr 1
    conv_lhs => rw [delay_recurrence F z]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, smul_add, smul_comm (z^(h+1)) (delayWeight F z),
      ← Matrix.mul_assoc F.readState, smul_smul (z^(h+1)) z, ← pow_succ, Matrix.mul_assoc (delayState F z),
      ← Matrix.mul_assoc F.stateMatrix, ← pow_succ']

variable {d : ℕ} (t : Fin d → K)

private theorem delay_basis (o : O) (i : I) :
    Matrix.diagonal (fun a => delayNumerator F (t a) o i) * vandermonde t =
      delayLeft F t o * delayRight F d i + delayShort F t o i := by
  ext a j
  rw [Matrix.diagonal_mul, vandermonde_apply, delay_truncate F _ (d - 1 - j.val),
    Matrix.add_apply, add_mul, add_comm, Matrix.add_apply]
  congr 1
  rw [Matrix.smul_apply, smul_eq_mul, mul_right_comm, ← pow_add,
    show d - 1 - j.val + 1 + j.val = d by omega]
  simp only [delayLeft, delayRight, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private theorem delay_interpolate (ht : Function.Injective t) (o : O) (i : I) :
    Matrix.diagonal (fun a => delayNumerator F (t a) o i) =
      delayLeft F t o * (delayRight F d i * (vandermonde t)⁻¹) +
      delayShort F t o i * (vandermonde t)⁻¹ := by
  have hv := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
  rw [← Matrix.mul_assoc, ← Matrix.add_mul, ← delay_basis, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hv, Matrix.mul_one]

variable [Fintype I]

private theorem walkInputs_card (d : ℕ) (o : O) :
    (walkInputs F d o).card ≤ d * 2^d := by
  unfold walkInputs
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _k ∈ Finset.range d, 2^d := by
      apply Finset.sum_le_sum
      intro k hk
      exact Finset.card_image_le.trans ((F.card_outputSupport k 1 _).trans
        (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hk).le))
    _ = _ := by simp

private theorem delayShort_zero (o : O) (i : I) (hi : i ∉ walkInputs F d o) :
    delayShort F t o i = 0 := by
  ext a j
  have hz (k : ℕ) (hk : k ∈ Finset.range (d - 1 - j.val + 1)) : walkCoeff F k o i = 0 := by
    by_contra hn
    apply hi
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hk
      omega), Finset.mem_image.mpr ⟨fun _ => i, ?_, rfl⟩⟩
    simpa [Feedback.outputSupport, Fin.prod_univ_one, walkCoeff] using hn
  simp only [delayShort, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.zero_apply]
  rw [Finset.sum_eq_zero (fun k hk => by rw [hz k hk, mul_zero]), mul_zero, zero_mul]

/-- The tails for all d slots share a factor of width s. A short walk can
reach at most d times 2^d inputs, each with d time coordinates. -/
theorem delay_rank_support [Fintype O] (ht : Function.Injective t) :
    ∃ B Z : Matrix (O × Fin d) (I × Fin d) K,
      B.rank ≤ s ∧ matrixEntryCount Z ≤ (Fintype.card O * d) * (d * 2^d * d) ∧
      Matrix.blockDiagonal (fun a => delayNumerator F (t a)) = B + Z := by
  let L : Matrix (O × Fin d) (Fin s) K := fun oa => delayLeft F t oa.1 oa.2
  let R : Matrix (Fin s) (I × Fin d) K := fun k ib =>
    (delayRight F d ib.1 * (vandermonde t)⁻¹) k ib.2
  let Z : Matrix (O × Fin d) (I × Fin d) K := fun oa ib =>
    (delayShort F t oa.1 ib.1 * (vandermonde t)⁻¹) oa.2 ib.2
  refine ⟨L * R, Z, (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width L), ?_, ?_⟩
  · rw [matrixEntryCount_eq_sum]
    calc
      _ ≤ ∑ _oa : O × Fin d, d * 2^d * d := by
        apply Finset.sum_le_sum
        rintro ⟨o,a⟩ _
        apply le_trans (b := ((walkInputs F d o) ×ˢ (Finset.univ : Finset (Fin d))).card)
        · apply Finset.card_le_card
          rintro ⟨i,b⟩ hi
          simp only [Finset.mem_product, Finset.mem_univ, and_true]
          by_contra h
          exact (Finset.mem_filter.mp hi).2 (by simp [Z, delayShort_zero F t o i h])
        · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_right d (walkInputs_card F d o)
      _ = _ := by simp
  · ext ⟨o,a⟩ ⟨i,b⟩
    have h := congrFun (congrFun (delay_interpolate F t ht o i) a) b
    simpa only [Matrix.blockDiagonal_apply', Matrix.diagonal_apply, Matrix.add_apply,
      Matrix.mul_apply] using! h

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedRepetition
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repetition of a joint geometric border point -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix OAI.LinearAlgebra.SpectralBooks
open scoped Classical Kronecker
noncomputable section

variable {K : Type*} [Field K] {I O : Type} [Fintype O] [Fintype I]

theorem entryCount_sum (A : Matrix O I K) :
    matrixEntryCount A = ∑ o, ∑ i, if A o i ≠ 0 then 1 else 0 := by
  simp only [matrixEntryCount_eq_sum, Finset.card_filter]

theorem entryCount_add_le (A B : Matrix O I K) :
    matrixEntryCount (A+B) ≤ matrixEntryCount A + matrixEntryCount B := by
  rw [entryCount_sum, entryCount_sum, entryCount_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro o _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.add_apply]
  by_cases ha : A o i = 0 <;> by_cases hb : B o i = 0 <;> simp [ha,hb]
  split <;> omega

theorem repeatTime_rank (d : ℕ) (A : Matrix O I K) :
    (repeatTime d A).rank = A.rank * d := by
  have he : repeatTime d A = A ⊗ₖ (1 : Matrix (Fin d) (Fin d) K) := by
    ext ⟨o,a⟩ ⟨i,b⟩
    simp [repeatTime, Matrix.blockDiagonal_apply', Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [he, rank_kronecker, Matrix.rank_one, Fintype.card_fin]

theorem repeatTime_count (d : ℕ) (A : Matrix O I K) :
    matrixEntryCount (repeatTime d A) = matrixEntryCount A * d := by
  rw [entryCount_sum, entryCount_sum, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro o _
  have he (a : Fin d) :
      (∑ ib : I × Fin d, if repeatTime d A (o,a) ib ≠ 0 then 1 else 0) =
      ∑ i, if A o i ≠ 0 then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single a]
    · simp [repeatTime]
    · intro b _ hb
      simp [repeatTime, Matrix.blockDiagonal_apply', Ne.symm hb]
    · simp
  simp_rw [he]
  simp [mul_comm]

private theorem repeat_regular [Infinite K] {A B Z : Matrix O I K} {S : ℕ} {r t : ℝ}
    (hA : FeedbackAtMost A S) (hB : (B.rank:ℝ) ≤ r) (hZ : (matrixEntryCount Z:ℝ) ≤ t)
    (d : ℕ) :
    matrixPoint (repeatTime d (A+B+Z)) ∈ affineZariskiClosure (matrixPoint ''
      rankSparseLocus (O × Fin d) (I × Fin d) K (S + ⌊r⌋₊ * d)
        (repeatSupportBudget (Fintype.card O) d t)) := by
  obtain ⟨s, hs, F, hF, rfl⟩ := hA
  let e : Fin d → K := fun a => Infinite.natEmbedding K a.val
  let nodes (x : K) (a : Fin d) := 1 + x * e a
  let curve (x : K) := Matrix.blockDiagonal (fun a => delayNumerator F (nodes x a)) +
    repeatTime d B + repeatTime d Z
  have heq : repeatTime d (F.matrix+B+Z) = curve 0 := by
    ext ⟨o,a⟩ ⟨i,b⟩
    by_cases h : a = b <;>
      simp [repeatTime, curve, Matrix.blockDiagonal_apply', h, nodes, delayNumerator_one F hF]
  rw [heq]
  let c (q : (O × Fin d) × (I × Fin d)) : Polynomial K :=
    if q.1.2 = q.2.2 then
      Polynomial.C (F.transferDenom.eval 1)⁻¹ *
        (F.transferNumer q.1.1 q.2.1).comp (1 + Polynomial.X * Polynomial.C (e q.1.2)) +
      Polynomial.C (B q.1.1 q.2.1) + Polynomial.C (Z q.1.1 q.2.1)
    else 0
  have hc (x : K) : (fun q => (c q).eval x) = matrixPoint (curve x) := by
    funext ⟨⟨o,a⟩,i,b⟩
    by_cases h : a = b <;>
      simp [c, matrixPoint, curve, repeatTime, Matrix.blockDiagonal_apply', h,
        delayNumerator, Polynomial.eval_comp, nodes, mul_comm x]
  rw [← hc]
  apply polynomialCurve_zero_mem_affineZariskiClosure
  intro x hx
  rw [hc]
  have hinj : Function.Injective (nodes x) := by
    intro a b hab
    exact Fin.ext ((Infinite.natEmbedding K).injective
      (mul_left_cancel₀ hx (add_left_cancel hab)))
  obtain ⟨U,V,hU,hV,he⟩ := delay_rank_support F _ hinj
  refine ⟨curve x, ⟨U + repeatTime d B, V + repeatTime d Z, ?_, ?_, ?_⟩, rfl⟩
  · apply (matrix_rank_add_le _ _).trans
    rw [repeatTime_rank]
    exact Nat.add_le_add (hU.trans hs) (Nat.mul_le_mul_right d (Nat.le_floor hB))
  · apply le_trans (Nat.cast_le.mpr (entryCount_add_le _ _))
    rw [repeatTime_count, Nat.cast_add, Nat.cast_mul]
    unfold repeatSupportBudget
    exact add_le_add (by exact_mod_cast hV) (mul_le_mul_of_nonneg_right hZ (by positivity))
  · unfold curve
    rw [he]
    abel

/-- Repeat the entire joint border point, including cross-block errors. The
feedback state budget is charged once and the two error budgets scale by d. -/
theorem jointError_repeated {M : Matrix O I K} {S : ℕ} {r t : ℝ}
    (h : JointErrorBorderAtMost M S r t) (d : ℕ) :
    matrixPoint (repeatTime d (M.map (algebraMap K (AlgebraicClosure K)))) ∈
      affineZariskiClosure (matrixPoint '' rankSparseLocus
        (O × Fin d) (I × Fin d) (AlgebraicClosure K) (S + ⌊r⌋₊ * d)
        (repeatSupportBudget (Fintype.card O) d t)) := by
  let f (q : (O × Fin d) × (I × Fin d)) : MvPolynomial (O × I) (AlgebraicClosure K) :=
    if q.1.2 = q.2.2 then MvPolynomial.X (q.1.1, q.2.1) else 0
  have he (A : Matrix O I (AlgebraicClosure K)) :
      matrixPoint (repeatTime d A) = MvPolynomial.eval (matrixPoint A) ∘ f := by
    funext ⟨⟨o,a⟩,i,b⟩
    by_cases hab : a = b <;> simp [matrixPoint, repeatTime, Matrix.blockDiagonal_apply', f, hab]
  intro p hp
  rw [he, MvPolynomial.eval_assoc]
  apply h
  intro A B Z hA hB hZ
  have hz := repeat_regular hA hB hZ d p hp
  rw [he, MvPolynomial.eval_assoc] at hz
  exact hz

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedAugment
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from repeated joint errors to the list of inputs and outputs -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix OAI.LinearAlgebra.SpectralBooks
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {I R C : Type} [Fintype I] [Fintype R] [Fintype C]

private theorem entryCount_submatrix (A : Matrix I (I ⊕ I) K) (e : R ≃ I) (f : C ≃ I ⊕ I) :
    matrixEntryCount (A.submatrix e f) = matrixEntryCount A := by
  rw [entryCount_sum, entryCount_sum, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  exact f.sum_comp (fun i => if A (e r) i ≠ 0 then 1 else 0)

variable [DecidableEq I]

private theorem entryCount_augment (A : Matrix I I K) :
    matrixEntryCount (fromCols (1 : Matrix I I K) Aᵀ) = Fintype.card I + matrixEntryCount A := by
  rw [entryCount_sum, entryCount_sum]
  simp_rw [Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr, transpose_apply]
  rw [Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  congr 1
  have ho (i : I) : (∑ j, if (1 : Matrix I I K) i j ≠ 0 then 1 else 0) = (1 : ℕ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  exact (Finset.sum_congr rfl (fun i _ => ho i)).trans (by simp)

private theorem augment_locus {r : ℕ} {t : ℝ} {A : Matrix I I K}
    (h : A ∈ rankSparseLocus I I K r t) (e : R ≃ I) (f : C ≃ I ⊕ I) :
    (fromCols (1 : Matrix I I K) Aᵀ).submatrix e f ∈
      rankSparseLocus R C K r (Fintype.card I + t) := by
  obtain ⟨B,Z,hB,hZ,rfl⟩ := h
  refine ⟨(fromCols (0 : Matrix I I K) Bᵀ).submatrix e f,
    (fromCols (1 : Matrix I I K) Zᵀ).submatrix e f, ?_, ?_, ?_⟩
  · rw [Matrix.rank_submatrix]
    have he : fromCols (0 : Matrix I I K) Bᵀ = Bᵀ * fromCols 0 (1 : Matrix I I K) := by
      rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one]
    rw [he]
    apply (rank_mul_le_left _ _).trans
    rwa [rank_transpose]
  · rw [entryCount_submatrix, entryCount_augment, Nat.cast_add]
    exact add_le_add le_rfl hZ
  · ext i j
    cases hf : f j <;> simp [Matrix.submatrix_apply, hf]

theorem augment_sparse_border {r : ℕ} {t : ℝ} {A : Matrix I I K}
    (h : matrixPoint A ∈ affineZariskiClosure (matrixPoint '' rankSparseLocus I I K r t))
    (e : R ≃ I) (f : C ≃ I ⊕ I) :
    matrixPoint ((fromCols (1 : Matrix I I K) Aᵀ).submatrix e f) ∈
      affineZariskiClosure (matrixPoint '' rankSparseLocus R C K r (Fintype.card I + t)) := by
  let q (p : R × C) : MvPolynomial (I × I) K :=
    Sum.elim (fun j => MvPolynomial.C ((1 : Matrix I I K) (e p.1) j))
      (fun j => MvPolynomial.X (j,e p.1)) (f p.2)
  have he (M : Matrix I I K) :
      (fun p => MvPolynomial.eval (matrixPoint M) (q p)) =
        matrixPoint ((fromCols (1 : Matrix I I K) Mᵀ).submatrix e f) := by
    funext ⟨i,j⟩
    cases hf : f j <;> simp [matrixPoint, q, hf]
  rw [← he]
  apply mapsTo_affineZariskiClosure_of_polynomial q _ h
  rintro _ ⟨M,hM,rfl⟩
  exact ⟨_, augment_locus hM e f, (he M).symm⟩

variable {n J : ℕ}

private theorem augmented_repeat_eq {F : Type*} [Field F] (f : K →+* F)
    (B : Fin J → FourierBlock K n) (d : ℕ) :
    (fromCols (1 : Matrix ((Fin n × Fin J) × Fin d) _ F)
      (repeatTime d ((batchMatrix B).map f))ᵀ).submatrix (timeRows n J d) (timeCols n J d) =
    Matrix.blockDiagonal (fun jd : Fin (J*d) => blockInputOutput f (B (finProdFinEquiv.symm jd).1)) := by
  ext ⟨i,jd⟩ ⟨k,jd'⟩
  obtain ⟨⟨j,a⟩,rfl⟩ := (@finProdFinEquiv J d).surjective jd
  obtain ⟨⟨j',b⟩,rfl⟩ := (@finProdFinEquiv J d).surjective jd'
  rw [Matrix.blockDiagonal_apply', Equiv.symm_apply_apply]
  cases k <;> by_cases hj : j = j' <;> by_cases ha : a = b <;>
    simp [Matrix.blockDiagonal_apply, blockInputOutput,
      repeatTime, batchMatrix, timeCols, timeRows, Matrix.one_apply, hj, ha]
  grind

/-- The target list contains Jd independent blocks even though the error on
the original batch and all internal feedback wires can mix block indices. -/
theorem jointError_augmented_repeat (B : Fin J → FourierBlock K n) {S : ℕ} {r t : ℝ}
    (h : JointErrorBorderAtMost (batchMatrix B) S r t) (d : ℕ) :
    matrixPoint (Matrix.blockDiagonal (fun jd : Fin (J*d) =>
      blockInputOutput (algebraMap K (AlgebraicClosure K)) (B (finProdFinEquiv.symm jd).1))) ∈
    affineZariskiClosure (matrixPoint '' rankSparseLocus
      (Fin n × Fin (J*d)) ((Fin n ⊕ Fin n) × Fin (J*d)) (AlgebraicClosure K)
      (S + ⌊r⌋₊ * d) (((n:ℝ)*J)*d + repeatSupportBudget (n*J) d t)) := by
  rw [← augmented_repeat_eq]
  simpa using augment_sparse_border (jointError_repeated h d) (timeRows n J d) (timeCols n J d)

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedBoundedOrders
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The joint robust lower estimate for every bounded range of orders

One row and two distinct coordinates per block suffice here. The constants
can depend on the cutoff used to start the large-order spectral argument.
They are uniform in the batch size, field, groups, and circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
universe u v

theorem batchFourier_bounded_orders (N : ℕ) (hN : 2 ≤ N) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
    ∀ {J n : ℕ} (K : Type v) [Field K] (B : Fin J → FourierBlock.{u,v} K n),
      2 ≤ n → n ≤ N → ∀ s : ℕ,
      let h : ℝ := J * (n : ℝ)
      let l := Real.sqrt (Real.logb 2 n)
      JointErrorBorderAtMost (batchMatrix B) s (β*h) (η*h*(2:ℝ)^(l/8)) →
      c*h*l ≤ s := by
  let L := Real.sqrt (Real.logb 2 N)
  let A := (2 : ℝ) ^ (L / 8)
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < L := Real.sqrt_pos.mpr (Real.logb_pos (by norm_num) (by exact_mod_cast hN))
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨1 / (4 * N * L), 1 / (16 * N), 1 / (16 * N * A),
    by positivity, by positivity, by positivity, ?_⟩
  intro J n K _ B hn hnN s
  dsimp only
  intro h
  let l := Real.sqrt (Real.logb 2 n)
  have hn' : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : l ≤ L := Real.sqrt_le_sqrt ((Real.logb_le_logb (b := (2 : ℝ)) (by norm_num) hnp hNp).mpr hn')
  have hpow : (2 : ℝ) ^ (l/8) ≤ A :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  have mass : (J : ℝ) * n ≤ J * N := by gcongr
  have rankCap : (1 / (16 * (N : ℝ))) * (J * (n : ℝ)) ≤ J / 16 := by
    calc
      _ ≤ (1 / (16 * (N : ℝ))) * (J * N) := by gcongr
      _ = _ := by field_simp
  have sparseCap : (1 / (16 * (N : ℝ) * A)) * (J * (n : ℝ)) * (2:ℝ)^(l/8) ≤ J / 16 := by
    calc
      _ ≤ (1 / (16 * (N : ℝ) * A)) * (J * N) * A := by gcongr
      _ = _ := by field_simp
  have two := batchFourier_two_minors B hn h
  change (J : ℝ) ≤ 2 * (s + (1 / (16 * (N : ℝ))) * (J * n) +
    (1 / (16 * (N : ℝ) * A)) * (J * n) * (2:ℝ)^(l/8)) at two
  change (1 / (4 * (N : ℝ) * L)) * (J * (n : ℝ)) * l ≤ s
  calc
    _ ≤ (1 / (4 * (N : ℝ) * L)) * (J * N) * L := by gcongr
    _ = J / 4 := by field_simp
    _ ≤ _ := by linarith

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedDelayBounds
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single choice of delay length and error fractions for every batch size -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
noncomputable section

theorem batchDelays_bounds {l : ℝ} (hl : 1000 ≤ l) :
    l / 128 ≤ (batchDelays l : ℝ) ∧ (batchDelays l : ℝ) ≤ l / 64 := by
  unfold batchDelays
  exact ⟨by linarith [Nat.lt_floor_add_one (l/64)], Nat.floor_le (by linarith)⟩

theorem batchDelays_pos {l : ℝ} (hl : 1000 ≤ l) : 0 < batchDelays l := by
  have : 0 < (batchDelays l : ℝ) := by linarith [(batchDelays_bounds hl).1]
  exact_mod_cast this

theorem batch_delay_rank_budget {l h b : ℝ} (hl : 1000 ≤ l) (hh : 0 ≤ h) (hb : 0 ≤ b)
    {S : ℕ} (hs : (S:ℝ) < b/128 * h * l) :
    ((S + ⌊b*h⌋₊ * batchDelays l : ℕ) : ℝ) ≤ 2*b*(h * batchDelays l) := by
  have hf := Nat.floor_le (show 0 ≤ b*h by positivity)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (batchDelays_bounds hl).1 (show 0 ≤ b*h by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) (batchDelays l))
  linarith

private theorem batch_short_support {l : ℝ} (hl : 1000 ≤ l) :
    let d := batchDelays l
    2 * (1 + (d:ℝ)*2^d*d) ≤ (2:ℝ)^(l/8) := by
  let d := batchDelays l
  have hd : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast d.lt_two_pow_self.le
  have h1 : (1:ℝ) ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
  calc
    2 * (1 + (d:ℝ)*2^d*d) ≤ 2 * ((2:ℝ)^d*2^d*2^d + 2^d*2^d*2^d) := by
      have h3 : (1:ℝ) ≤ (2:ℝ)^d*2^d*2^d := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le h1 h1) h1
      gcongr
    _ = (2:ℝ)^(3*d+2) := by rw [pow_add, pow_mul', pow_three]; ring
    _ ≤ (2:ℝ)^(l/8) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith [(batchDelays_bounds hl).2]

theorem batch_delay_support_budget {l : ℝ} (hl : 1000 ≤ l) (h : ℕ) :
    let d := batchDelays l
    (h:ℝ)*d + repeatSupportBudget h d (1/4*h*(2:ℝ)^(l/8)) ≤
      ((h:ℝ)*d) * (2:ℝ)^(l/8) := by
  dsimp only [repeatSupportBudget]
  have hw := batch_short_support hl
  have hk := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ (h:ℝ)*batchDelays l by positivity)
  have hp : 0 ≤ (h:ℝ)*batchDelays l*(2:ℝ)^(l/8) := by positivity
  linarith

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelContraction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local maps controlled by an existing basis index

At each occupied site, retain the old basis index and act on every auxiliary
leg in its fiber using a matrix selected by that index.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor.Raw

variable {H J : Type} {K : Type*} [Fintype H] [Fintype J] [CommSemiring K]

/-- The controlled contraction is a restriction of the old tensor times the
grouped auxiliary tensor, including when the placement has collisions. -/
theorem restrict_controlled_contraction (f : H → J) (T : Raw.{0} J K) (U : Raw.{0} H K)
    (D : H → Type) [∀ h, Fintype (D h)]
    (M : ∀ h, T.Leg (f h) → D h → U.Leg h → K) :
    (controlledContraction f T U D M).Restricts (T.mul (U.group f)) := by
  classical
  let localMap (j : J) (b : T.Leg j) (d : (h : {h // f h = j}) → D h.1)
      (u : (h : {h // f h = j}) → U.Leg h.1) :=
    ∏ h, M h.1 (h.2.symm ▸ b) (d h) (u h)
  refine ⟨fun j y x => (if x.1 = y.1 then 1 else 0) * localMap j y.1 y.2 x.2, fun y => ?_⟩
  let old : ∀ j, T.Leg j := fun j => (y j).1
  let factor (z : ∀ h, U.Leg h) := ∏ h, M h (old (f h)) ((y (f h)).2 ⟨h, rfl⟩) (z h)
  let e := (Equiv.arrowProdEquivProdArrow J T.Leg (U.group f).Leg).trans
    (Equiv.prodCongr (Equiv.refl _) (groupIndexEquiv f U.Leg).symm)
  have hf (z : ∀ h, U.Leg h) :
      (∏ j, localMap j (old j) (y j).2 (groupIndexEquiv f U.Leg z j)) = factor z := by
    let w (p : Σ j, {h // f h = j}) :=
      M p.2.1 (p.2.2.symm ▸ old p.1) ((y p.1).2 p.2) (z p.2.1)
    calc
      _ = ∏ p, w p := (Fintype.prod_sigma w).symm
      _ = _ := (Fintype.prod_equiv (Equiv.sigmaFiberEquiv f).symm _ _ (fun _ => rfl)).symm
  change T.coeff old * ∑ z, U.coeff z * factor z = _
  symm
  calc
    _ = ∑ p : (∀ j, T.Leg j) × (∀ h, U.Leg h),
        T.coeff p.1 * U.coeff p.2 *
          (∏ j, (if p.1 j = old j then 1 else 0) *
            localMap j (old j) (y j).2 (groupIndexEquiv f U.Leg p.2 j)) := by
      apply Fintype.sum_equiv e
      intro x
      have hz : groupIndexEquiv f U.Leg (e x).2 = fun j => (x j).2 :=
        (groupIndexEquiv f U.Leg).apply_symm_apply _
      rw [hz]
      rfl
    _ = _ := by
      simp_rw [Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff, hf]
      rw [Fintype.sum_prod_type]
      simp_rw [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      simp [Finset.mul_sum, mul_assoc]

/-- A single grouped diagonal supplies the common summation label. -/
theorem restrict_controlled_diagonal (f : H → J) (T : Raw.{0} J K)
    (D : H → Type) [∀ h, Fintype (D h)] (L : ℕ)
    (M : ∀ h, T.Leg (f h) → D h → Fin L → K) :
    (controlledDiagonal f T D L M).Restricts (T.mul ((diagonal H K (Fin L)).group f)) := by
  have he : (controlledDiagonal f T D L M).coeff =
      (controlledContraction f T (diagonal H K (Fin L)) D M).coeff := by
    funext y
    simp only [controlledDiagonal, controlledContraction, diagonal]
    congr 1
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  unfold Restricts
  rw [he]
  exact restrict_controlled_contraction f T (diagonal H K (Fin L)) D M

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Increment
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Intersecting submodularity of diagonal prices

The proof of Lemma `lem:submod` in the manuscript uses two integer weight
specializations to obtain a one-site inequality. We verify the weights on
their specified supports and the telescoping argument for finite sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

section Increments

variable {α : Type*} [DecidableEq α] (δ : Finset α → ℝ)

variable {δ}

/-- Adjoin a finite family of new sites successively to both sets. -/
theorem diminishingIncrements_union (h : DiminishingIncrements δ)
    {I A : Finset α} (hne : I.Nonempty) (hIA : I ⊆ A)
    (S : Finset α) (hdis : Disjoint S A) :
    δ (A ∪ S) - δ A ≤ δ (I ∪ S) - δ I := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    obtain ⟨hzA, hSA⟩ := Finset.disjoint_insert_left.mp hdis
    have step := h (I := I ∪ S) (A := A ∪ S) (z := z) (hne.mono (Finset.subset_union_left (s₂ := S)))
      (Finset.union_subset_union hIA (Finset.Subset.refl S))
      (by simpa only [Finset.mem_union, not_or] using And.intro hzA hz)
    rw [Finset.union_insert, Finset.union_insert]
    linarith [ih hSA]

/-- Intersecting submodularity is equivalent to the one-site increment inequality. -/
theorem intersectingSubmodular_iff_diminishingIncrements :
    IntersectingSubmodular δ ↔ DiminishingIncrements δ := by
  constructor
  · intro h I A z hI hIA hz
    have hinter : A ∩ insert z I = I := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      grind
    have hunion : A ∪ insert z I = insert z A := by
      rw [Finset.union_insert, Finset.union_eq_left.mpr hIA]
    have h' := h (A := A) (B := insert z I) (by simpa only [hinter] using hI)
    rw [hinter, hunion] at h'
    linarith
  · intro h A B hAB
    have h' := diminishingIncrements_union h hAB Finset.inter_subset_left
      (B \ A) Finset.sdiff_disjoint
    have heq : (A ∩ B) ∪ (B \ A) = B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      grind
    rw [heq, Finset.union_sdiff_self_eq_union] at h'
    linarith

end Increments

section IntegerWeights

variable {ι : Type*} [Fintype ι]

/-- On the support selected by coefficient extraction, the first local
weights sum to `(g - h)²`. Here `ι` indexes the sites other than site 1. -/
theorem firstWeight_eq_sq (g h v₁ : ℤ) (v : ι → ℤ)
    (hs : g = h + ∑ j, v j - Fintype.card ι * v₁) :
    g ^ 2 + (-h ^ 2 + 2 * h * (Fintype.card ι * v₁)) +
      ∑ j, -(2 * h * v j) = (g - h) ^ 2 := by
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hs]
  ring

/-- The first specialization retains precisely `g = h`. -/
theorem firstWeight_eq_zero_iff (g h v₁ : ℤ) (v : ι → ℤ)
    (hs : g = h + ∑ j, v j - Fintype.card ι * v₁) :
    g ^ 2 + (-h ^ 2 + 2 * h * (Fintype.card ι * v₁)) +
      ∑ j, -(2 * h * v j) = 0 ↔ g = h := by
  rw [firstWeight_eq_sq g h v₁ v hs]
  simp [sub_eq_zero]

/-- On the remaining support, the second local weights also sum to a
sum of squares in the integers. -/
theorem secondWeight_eq_sum_sq (v₁ : ℤ) (v : ι → ℤ)
    (hs : ∑ j, v j = Fintype.card ι * v₁) :
    ∑ j, v j ^ 2 - Fintype.card ι * v₁ ^ 2 = ∑ j, (v j - v₁) ^ 2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_right_comm (2 : ℤ) _ v₁]
  rw [← Finset.mul_sum, hs]
  simp
  ring

end IntegerWeights

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementDegeneration
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local diagonal specializations for the common-label increment

After coefficient extraction, the surviving coordinates satisfy an integer
equation. Two successive local rescalings, with Laurent powers allowed at
the individual sites, give polynomial curves on this support. Their final
value at zero is the coefficient of the product of two independent diagonals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

private theorem exists_weight_polynomial (F : Type*) [Field F]
    (S T : Prop) [Decidable S] [Decidable T] (e : ℤ) (hne : S → 0 ≤ e)
    (hz : S ∧ e = 0 ↔ T) :
    ∃ P : F[X], (∀ t : F, t ≠ 0 → P.eval t = (if S then 1 else 0) * t ^ e) ∧
      P.eval 0 = if T then 1 else 0 := by
  by_cases hS : S
  · refine ⟨X ^ e.toNat, ?_, ?_⟩
    · intro t _
      simp only [eval_X_pow, hS, ite_true, if_true, one_mul]
      rw [← zpow_natCast, Int.toNat_of_nonneg (hne hS)]
    · by_cases he : e = 0
      · simp [he, hz.mp ⟨hS, he⟩]
      · have he' : e.toNat ≠ 0 := by have := hne hS; omega
        have hT : ¬T := fun h ↦ he (hz.mpr h).2
        simp [zero_pow he', hT]
  · have hT : ¬T := fun h ↦ hS (hz.mpr h).1
    exact ⟨0, by simp [hS], by simp [hT]⟩

private theorem zpow_sum_eq_prod {F ι : Type*} [Field F] (t : F) (ht : t ≠ 0)
    (s : Finset ι) (w : ι → ℤ) : t ^ (∑ j ∈ s, w j) = ∏ j ∈ s, t ^ w j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj, zpow_add₀ ht, ih]

/-- The first polynomial path uses the local rescalings at the new site, at
site 1 and at the remaining sites, respectively. Its fiber at zero enforces
`g = h` and the averaging equation on the old intersection. -/
theorem firstDiagonalSpecialization (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    (g h a : ℤ) (v : ι → ℤ) :
    ∃ P : F[X],
      (∀ t : F, t ≠ 0 → P.eval t =
        (if g = h + ∑ j, v j - Fintype.card ι * a then 1 else 0) *
          (t ^ (g ^ 2) * t ^ (-h ^ 2 + 2 * h * (Fintype.card ι * a)) *
            ∏ j, t ^ (-(2 * h * v j)))) ∧
      P.eval 0 = if g = h ∧ ∑ j, v j = Fintype.card ι * a then 1 else 0 := by
  let e := g ^ 2 + (-h ^ 2 + 2 * h * (Fintype.card ι * a)) + ∑ j, -(2 * h * v j)
  have hweight (hs : g = h + ∑ j, v j - Fintype.card ι * a) : e = (g - h) ^ 2 :=
    firstWeight_eq_sq g h a v hs
  obtain ⟨P, hP, hP₀⟩ := exists_weight_polynomial F
    (g = h + ∑ j, v j - Fintype.card ι * a)
    (g = h ∧ ∑ j, v j = Fintype.card ι * a) e
    (fun hs ↦ hweight hs ▸ sq_nonneg _) (by
      constructor
      · rintro ⟨hs, he⟩
        obtain heq := (firstWeight_eq_zero_iff g h a v hs).mp he
        exact ⟨heq, by linarith⟩
      · rintro ⟨heq, hc⟩
        have hs : g = h + ∑ j, v j - Fintype.card ι * a := by rw [hc, add_sub_cancel_right, heq]
        exact ⟨hs, (firstWeight_eq_zero_iff g h a v hs).mpr heq⟩)
  refine ⟨P, fun t ht ↦ ?_, hP₀⟩
  rw [hP t ht]
  simp only [e, zpow_add₀ ht, zpow_sum_eq_prod t ht]

/-- On the first special fiber, a second local rescaling specializes to the
product of the common `h`-label diagonal and the independent common `a`-label
diagonal. Each listed power is local to a single site. -/
theorem secondDiagonalSpecialization (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    (g h a : ℤ) (v : ι → ℤ) [Decidable (∀ j, v j = a)] :
    ∃ P : F[X],
      (∀ t : F, t ≠ 0 → P.eval t =
        (if g = h ∧ ∑ j, v j = Fintype.card ι * a then 1 else 0) *
          (t ^ (-(Fintype.card ι : ℤ) * a ^ 2) * ∏ j, t ^ (v j ^ 2))) ∧
      P.eval 0 = if g = h ∧ ∀ j, v j = a then 1 else 0 := by
  let e := -(Fintype.card ι : ℤ) * a ^ 2 + ∑ j, v j ^ 2
  have hweight (hc : ∑ j, v j = Fintype.card ι * a) : e = ∑ j, (v j - a) ^ 2 := by
    rw [← secondWeight_eq_sum_sq a v hc]
    dsimp [e]
    ring
  obtain ⟨P, hP, hP₀⟩ := exists_weight_polynomial F
    (g = h ∧ ∑ j, v j = Fintype.card ι * a) (g = h ∧ ∀ j, v j = a) e
    (fun hs ↦ hweight hs.2 ▸ Finset.sum_nonneg (fun j _ ↦ sq_nonneg _)) (by
      constructor
      · rintro ⟨⟨hg, hc⟩, he⟩
        refine ⟨hg, ?_⟩
        rw [hweight hc, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)] at he
        simpa [sub_eq_zero] using he
      · rintro ⟨hg, hv⟩
        have hc : ∑ j, v j = Fintype.card ι * a := by simp [hv]
        exact ⟨⟨hg, hc⟩, by simp [hweight hc, hv]⟩)
  refine ⟨P, fun t ht ↦ ?_, hP₀⟩
  rw [hP t ht]
  simp only [e, zpow_add₀ ht, zpow_sum_eq_prod t ht]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_InterpolationSupport
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer support of the coefficient extraction

For the proof of intersecting submodularity, `k` indexes the sites of the
intersection other than its first site. At the first site the labels are `h`
and `a`, the other labels are `v`, and the newly adjoined site has label `g`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {q k : ℕ}

private theorem complement_sum_add (v : Fin k → Fin q) :
    (∑ j, (q - 1 - (v j).val)) + (∑ j, (v j).val) = k * (q - 1) := by
  rw [← Finset.sum_add_distrib]
  have h (j : Fin k) : q - 1 - (v j).val + (v j).val = q - 1 := by
    have := (v j).isLt
    omega
  simp [h]

/-- Extracting the coefficient at degree `(k + 1) * (q - 1)` selects the
specified integer equation independently of the characteristic of the field. -/
theorem supportExponent_eq_iff (h g a : Fin q) (v : Fin k → Fin q) :
    supportExponent h g a v = (k + 1) * (q - 1) ↔
      (g.val : ℤ) = h.val + (∑ j, ((v j).val : ℤ)) - (k : ℤ) * a.val := by
  rw [eq_sub_iff_add_eq]
  have heq : ((g.val + k * a.val : ℕ) : ℤ) = (g.val : ℤ) + (k : ℤ) * a.val := by
    norm_cast
  have hsum : ((h.val + ∑ j, (v j).val : ℕ) : ℤ) = (h.val : ℤ) + ∑ j, ((v j).val : ℤ) := by
    norm_cast
  rw [← heq, ← hsum, Nat.cast_inj]
  have hcomp := complement_sum_add v
  have hh := h.isLt
  simp only [supportExponent, Nat.add_mul, Nat.one_mul]
  omega

/-- The degree bound gives `2 * (k + 1) * (q - 1) + 1` evaluation points. -/
theorem supportExponent_le (h g a : Fin q) (v : Fin k → Fin q) :
    supportExponent h g a v ≤ 2 * (k + 1) * (q - 1) := by
  have ha : a.val ≤ q - 1 := by have := a.isLt; omega
  have hg : g.val ≤ q - 1 := by have := g.isLt; omega
  have hmul := Nat.mul_le_mul_left k ha
  have hcomp := complement_sum_add v
  rw [supportExponent, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  omega

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Interpolation
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation for the common-label restriction

The coefficient of a prescribed monomial of degree at most `D` is a linear
combination of evaluations at `D + 1` distinct field elements. Applying this
to the monomial obtained by multiplying the local label weights gives a
restriction from a diagonal of dimension `2r(q-1)+1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators
open Polynomial

section

/-- The weights are independent of the monomial being tested. This allows a
single shared diagonal label to select the evaluation at all sites. -/
theorem exists_monomial_coefficient_weights (F : Type*) [Field F] [Infinite F] (D d : ℕ) :
    ∃ x : Fin (D + 1) ↪ F, ∃ w : Fin (D + 1) → F, ∀ e ≤ D,
      ∑ i, w i * x i ^ e = if e = d then 1 else 0 := by
  classical
  let x : Fin (D + 1) ↪ F := Fin.valEmbedding.trans (Infinite.natEmbedding F)
  refine ⟨x, fun i ↦ (Lagrange.basis Finset.univ x i).coeff d, ?_⟩
  intro e he
  have hdeg : (X ^ e : F[X]).degree < (Finset.univ : Finset (Fin (D + 1))).card := by
    rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le he
  have h := congrArg (fun f : F[X] ↦ f.coeff d) (Lagrange.eq_interpolate x.injective.injOn hdeg)
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X,
    coeff_X_pow] at h
  simpa only [mul_comm, eq_comm] using h.symm

/-- The shared evaluation label implements the equation from the proof of
intersecting submodularity. The three factors on the left are respectively
local to the first site, the other `k` sites of the intersection, and the
new site. The equation on the right is an equality of integers in every
field characteristic. -/
theorem exists_equation_restriction (F : Type*) [Field F] [Infinite F] (q k : ℕ) :
    ∃ x : Fin (2 * (k + 1) * (q - 1) + 1) ↪ F,
      ∃ w : Fin (2 * (k + 1) * (q - 1) + 1) → F,
        ∀ (h g a : Fin q) (v : Fin k → Fin q),
          ∑ l, (w l * x l ^ (q - 1 - h.val + k * a.val)) *
              (∏ j, x l ^ (q - 1 - (v j).val)) * x l ^ g.val =
            if (g.val : ℤ) = h.val + (∑ j, ((v j).val : ℤ)) - (k : ℤ) * a.val then 1 else 0 := by
  obtain ⟨x, w, hw⟩ := exists_monomial_coefficient_weights F (2 * (k + 1) * (q - 1))
    ((k + 1) * (q - 1))
  refine ⟨x, w, fun h g a v ↦ ?_⟩
  simp only [← supportExponent_eq_iff h g a v]
  rw [← hw _ (supportExponent_le h g a v)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_pow_eq_pow_sum]
  simp only [supportExponent, pow_add, mul_assoc]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SourceRestrictions
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local coefficient maps for the common-label restriction

The diagonal on the original sites supplies `h`. Of these sites, `k + 1`
also receive a leg of an auxiliary diagonal, and `m` sites carry only `h`.
The final leg of the auxiliary diagonal supplies the new site with `g`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Scaling each output basis by its local factors amounts to scaling the
rows of the corresponding local coefficient maps. -/
theorem localScaling_preserves_commonLabelRestrictions {F : Type*} [Field F] (q k m L : ℕ)
    (u : Fin q → Fin q → F) (b : Fin k → Fin q → Fin q → F) (z : Fin q → F) :
    Set.MapsTo (fun T c ↦ (u c.h c.a * (∏ j, b j (c.hOther j) (c.v j)) * z c.g) * T c)
      (commonLabelRestrictions F q k m L) (commonLabelRestrictions F q k m L) := by
  rintro T ⟨U, V, Z, hT⟩
  refine ⟨fun h a l ↦ u h a * U h a l, fun j h v l ↦ b j h v * V j h v l,
    fun g l ↦ z g * Z g l, fun c ↦ ?_⟩
  simp only [hT c]
  by_cases hc : c.shared
  · simp only [hc, ite_true, if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.prod_mul_distrib]
    ac_rfl
  · simp [hc]

/-- The interpolation construction is a restriction by local maps at all
sites, with the same one of `2 * (k + 1) * (q - 1) + 1` evaluation labels. -/
theorem commonLabelEquation_mem_restrictions (F : Type*) [Field F] [Infinite F] (q k m : ℕ) :
    (fun c : IncrementCoordinate q k m ↦
      if c.shared ∧ (c.g.val : ℤ) = c.h.val + (∑ j, ((c.v j).val : ℤ)) - (k : ℤ) * c.a.val
      then 1 else 0) ∈ commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1) := by
  obtain ⟨x, w, h⟩ := exists_equation_restriction F q k
  refine ⟨fun h a l ↦ w l * x l ^ (q - 1 - h.val + k * a.val),
    fun _ _ v l ↦ x l ^ (q - 1 - v.val), fun g l ↦ x l ^ g.val, fun c ↦ ?_⟩
  by_cases hc : c.shared
  · simpa only [hc, true_and, ite_true, if_true] using (h c.h c.g c.a c.v).symm
  · simp [hc]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_DiagonalRestriction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Degenerating to the product of independent diagonals

In the coordinate format for the increment lemma, the old label `h` is
copied to the new site and an independent label `a` is shared among the
intersection sites. The construction works over every infinite field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

private theorem specialize_local_scalings {F : Type*} [Field F] [Infinite F]
    {q k m L : ℕ} {S T : IncrementCoordinate q k m → F}
    (u : F → Fin q → Fin q → F) (b : F → Fin k → Fin q → Fin q → F)
    (z : F → Fin q → F)
    (hS : S ∈ affineZariskiClosure (commonLabelRestrictions F q k m L))
    (hcurve : ∀ c, ∃ P : F[X],
      (∀ t : F, t ≠ 0 → P.eval t =
        (u t c.h c.a * (∏ j, b t j (c.hOther j) (c.v j)) * z t c.g) * S c) ∧
      P.eval 0 = T c) :
    T ∈ affineZariskiClosure (commonLabelRestrictions F q k m L) := by
  choose P hP hP₀ using hcurve
  rw [← affineZariskiClosure_idem, ← funext hP₀]
  apply polynomialCurve_zero_mem_affineZariskiClosure
  intro t ht
  simp only [hP _ t ht]
  exact mapsTo_affineZariskiClosure_of_mul _
    (localScaling_preserves_commonLabelRestrictions q k m L (u t) (b t) (z t)) hS

/-- Starting with the two diagonals of dimensions `q` and
`2 (k + 1) (q - 1) + 1`, the product of the desired independent
`q`-diagonals belongs to the Zariski closure of their local restrictions. -/
theorem commonLabelTarget_mem_closure (F : Type*) [Field F] [Infinite F] (q k m : ℕ) :
    commonLabelTarget F ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) := by
  classical
  let S (c : IncrementCoordinate q k m) : F :=
    if c.shared ∧ (c.g.val : ℤ) = c.h.val + (∑ j, ((c.v j).val : ℤ)) - (k : ℤ) * c.a.val
    then 1 else 0
  let T (c : IncrementCoordinate q k m) : F :=
    if c.shared ∧ (c.g.val : ℤ) = c.h.val ∧ (∑ j, ((c.v j).val : ℤ)) = (k : ℤ) * c.a.val
    then 1 else 0
  have hS : S ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) :=
    subset_affineZariskiClosure _ (commonLabelEquation_mem_restrictions F q k m)
  have hT : T ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) := by
    apply specialize_local_scalings
      (fun t h a ↦ t ^ (-(h.val : ℤ) ^ 2 + 2 * h.val * ((k : ℤ) * a.val)))
      (fun t _ h v ↦ t ^ (-(2 * (h.val : ℤ) * v.val)))
      (fun t g ↦ t ^ ((g.val : ℤ) ^ 2)) hS
    intro c
    by_cases hc : c.shared
    · obtain ⟨P, hP, hP₀⟩ := firstDiagonalSpecialization F
        (c.g.val : ℤ) c.h.val c.a.val (fun j ↦ ((c.v j).val : ℤ))
      refine ⟨P, fun t ht ↦ ?_, ?_⟩
      · rw [hP t ht]
        simp only [Fintype.card_fin, hc.1, S, hc, true_and]
        ac_rfl
      · simpa only [Fintype.card_fin, T, hc, true_and] using hP₀
    · exact ⟨0, by simp [S, hc], by simp [T, hc]⟩
  apply specialize_local_scalings
    (fun t _ a ↦ t ^ (-(k : ℤ) * (a.val : ℤ) ^ 2))
    (fun t _ _ v ↦ t ^ ((v.val : ℤ) ^ 2)) (fun _ _ ↦ 1) hT
  intro c
  by_cases hc : c.shared
  · obtain ⟨P, hP, hP₀⟩ := secondDiagonalSpecialization F
      (c.g.val : ℤ) c.h.val c.a.val (fun j ↦ ((c.v j).val : ℤ))
    refine ⟨P, fun t ht ↦ ?_, ?_⟩
    · rw [hP t ht]
      simp only [Fintype.card_fin, T, hc, true_and, one_mul, mul_comm]
    · simpa only [commonLabelTarget, hc, true_and, Nat.cast_inj, Fin.val_inj] using hP₀
  · exact ⟨0, by simp [T, hc], by simp [commonLabelTarget, hc]⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelDegeneration
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Degeneration for copying a label shared by two sites

The common-label specialization with two original recipients and one new
recipient acts on an arbitrary tensor carrying that same label at the two
original recipients. Each coefficient of the old tensor multiplies the
corresponding auxiliary coordinate throughout the degeneration.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [Field K] [Infinite K]

/-- The copied tensor times a returned independent wire occurs in the
fixed-format Zariski closure of restrictions from the original tensor times
a diagonal of dimension `4 * (q - 1) + 1`. -/
theorem copyOutput_mem_closure {q : ℕ} (T : Raw.{0} I K) (σ : Fin 3 → I)
    (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) :
    (T.copyOutput σ hA).coeff ∈ affineZariskiClosure
      {S | Crossing.IsRestriction S
        (T.mul ((diagonal (Fin 3) K (Fin (4 * (q - 1) + 1))).group σ)).coeff} := by
  let Y := T.copyOutput σ hA
  let old (y : ∀ i, Y.Leg i) (i : I) := (y i).1
  let aux (y : ∀ i, Y.Leg i) (r : Fin 3) := (y (σ r)).2 ⟨r, rfl⟩
  let read (y : ∀ i, Y.Leg i) : IncrementCoordinate q 1 0 :=
    ⟨hA (old y (σ 0)), aux y 0, aux y 2, fun _ => hB (old y (σ 1)),
      fun _ => aux y 1, Fin.elim0⟩
  let pol (y : ∀ i, Y.Leg i) : MvPolynomial (IncrementCoordinate q 1 0) K :=
    MvPolynomial.C (T.coeff (old y)) * MvPolynomial.X (read y)
  have eval (Z : IncrementCoordinate q 1 0 → K) (y : ∀ i, Y.Leg i) :
      MvPolynomial.eval Z (pol y) = T.coeff (old y) * Z (read y) := by simp [pol]
  have shared (y : ∀ i, Y.Leg i) (hy : T.coeff (old y) ≠ 0) : (read y).shared := by
    exact ⟨fun _ => (hmatch (old y) hy).symm, fun j => j.elim0⟩
  have target : (T.copyOutput σ hA).coeff =
      fun y => MvPolynomial.eval (commonLabelTarget K) (pol y) := by
    funext y
    rw [eval]
    change T.coeff (old y) * (if aux y 0 = aux y 1 ∧ aux y 2 = hA (old y (σ 0)) then 1 else 0) =
      T.coeff (old y) * _
    by_cases hy : T.coeff (old y) = 0
    · simp [hy]
    · simp [commonLabelTarget, shared y hy, read, (eq_comm (a := aux y 0) (b := aux y 1)), and_comm]
  rw [target]
  apply mapsTo_affineZariskiClosure_of_polynomial pol _
    (commonLabelTarget_mem_closure K q 1 0)
  rintro Z ⟨U, V, G, hZ⟩
  let L := 4 * (q - 1) + 1
  let M : (r : Fin 3) → T.Leg (σ r) → Fin q → Fin L → K := Fin.cons
    (fun t a l => U (hA t) a l) (Fin.cons (fun t b l => V 0 (hB t) b l)
      (Fin.cons (fun _ g l => G g l) (fun j => j.elim0)))
  have h := restrict_controlled_diagonal σ T (fun _ => Fin q) L M
  change Crossing.IsRestriction _ _
  suffices hcoeff : (fun y => MvPolynomial.eval Z (pol y)) =
      (controlledDiagonal σ T (fun _ => Fin q) L M).coeff by
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun y => (congrFun hcoeff y).trans (hN y)⟩
  funext y
  rw [eval, hZ]
  by_cases hy : T.coeff (old y) = 0
  · change T.coeff (old y) * _ = T.coeff (old y) * _
    simp [hy]
  · simp only [shared y hy, ↓reduceIte]
    apply congrArg (T.coeff (old y) * ·)
    apply Finset.sum_congr rfl
    intro l _
    simp [Fin.prod_univ_succ, M, read, old, aux, mul_assoc]

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_DiagonalProduct
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restriction and multiplication of common-label diagonals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped BigOperators Classical

universe v
variable {I K : Type*} {α β : Type v} [Fintype I] [CommSemiring K]

namespace Raw

/-- A diagonal coefficient is one when all sites agree with the fixed site. -/
theorem diagonal_coeff_at (i₀ : I) [Fintype α] (x : I → α) :
    (diagonal I K α).coeff x = if ∀ i, x i = x i₀ then 1 else 0 := by
  classical
  simp only [diagonal]
  rw [Finset.sum_eq_single (x i₀)]
  · simp [funext_iff]
  · intro b _ hb
    apply ite_eq_right
    intro hx
    exact hb (congrFun hx i₀).symm
  · simp

end Raw
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelOutput
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring the output of label copying

The free equal pair of labels forms a wire. The third label augments the old
tensor at its receiving site. Separating the marked factors in each fiber
gives this factorization even when several marked sites agree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [CommSemiring K]

omit [Fintype I] in
/-- Appending a uniquely prescribed label preserves nonzero coefficients. -/
theorem appendLabel_nonzero_iff (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D]
    (label : (∀ i, T.Leg i) → D) :
    (T.appendLabel s D label).coeff ≠ 0 ↔ T.coeff ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext x
    let y (i : I) : (T.appendLabel s D label).Leg i := (x i, fun _ => label x)
    simpa [y, appendLabel] using congrFun h y
  · intro h
    funext y
    simp [appendLabel, h]

/-- The copying output is the tensor with its label appended, tensored with
the independent wire between the first two marked slots. -/
theorem copyOutput_equivalent (T : Raw.{0} I K) (σ : Fin 3 → I) {q : ℕ}
    (hA : T.Leg (σ 0) → Fin q) :
    (T.copyOutput σ hA).Equivalent
      ((T.appendLabel (σ 2) (Fin q) (fun t => hA (t (σ 0)))).mul
        ((diagonal (Fin 2) K (Fin q)).group ![σ 0, σ 1])) := by
  let e (i : I) := ((Equiv.refl (T.Leg i)).prodCongr (copyLegEquiv (D := Fin q) σ i)).trans
    (Equiv.prodAssoc _ _ _).symm
  apply reindex_equivalent e
  intro x
  let z (r : Fin 2) : Fin q := (e (![σ 0, σ 1] r) (x _)).2 ⟨r, rfl⟩
  have hd : (diagonal (Fin 2) K (Fin q)).coeff z = if z 0 = z 1 then 1 else 0 := by
    rw [diagonal_coeff_at (1 : Fin 2)]
    simp [Fin.forall_fin_two]
  change _ = _ * (diagonal (Fin 2) K (Fin q)).coeff z
  rw [hd]
  have z₀ : z 0 = (x (σ 0)).2 ⟨0,rfl⟩ := rfl
  have z₁ : z 1 = (x (σ 1)).2 ⟨1,rfl⟩ := rfl
  rw [z₀,z₁]
  change T.coeff (fun i => (x i).1) *
    (if (x (σ 0)).2 ⟨0,rfl⟩ = (x (σ 1)).2 ⟨1,rfl⟩ ∧
      (x (σ 2)).2 ⟨2,rfl⟩ = hA (x (σ 0)).1 then 1 else 0) =
    @ite K ((x (σ 2)).2 ⟨2,rfl⟩ = hA (x (σ 0)).1) (Classical.propDecidable _)
      (T.coeff (fun i => (x i).1)) 0 *
      (if (x (σ 0)).2 ⟨0,rfl⟩ = (x (σ 1)).2 ⟨1,rfl⟩ then 1 else 0)
  split_ifs <;> simp_all

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelOneShot
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral estimate for a single shared-label degeneration -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped Classical NNReal

variable {I : Type} [Fintype I] [Nonempty I] {K : Type*} [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ)

omit [Fintype I] [Nonempty I] in
private theorem Raw.grouped_label_ne_zero {D H : Type} [Fintype D] [Fintype H]
    [Nonempty H] [Nonempty D] (σ : H → I) : ((Raw.diagonal H K D).group σ).coeff ≠ 0 := by
  apply ((Raw.diagonal H K D).group_ne_zero_iff σ).mpr
  let d := Classical.arbitrary D
  intro hh
  have hd := congrFun hh (fun _ => d)
  change (Raw.diagonal H K D).coeff (fun _ => d) = (0 : K) at hd
  have he (a : D) : (fun _ : H => d) = (fun _ => a) ↔ d = a :=
    ⟨fun h => congrFun h (Classical.arbitrary H), by rintro rfl; rfl⟩
  simp [Raw.diagonal, he] at hd

/-- Zariski closure of local restrictions is monotone for the log price. -/
theorem rawLogPrice_le_of_restrictionClosure (hc : 0 ≤ c) {X Y : Raw.{0} I K}
    (h : X.coeff ∈ affineZariskiClosure {S | Crossing.IsRestriction S Y.coeff}) :
    rawLogPrice φ c X ≤ rawLogPrice φ c Y := by
  by_cases hX : X.coeff = 0
  · rw [rawLogPrice_zero φ c X hX]
    exact rawLogPrice_nonneg φ hc Y
  apply logPrice_le_of_mem_closure φ h hX hc
  intro U hU _
  exact rawLogPrice_mono φ hc (X := ⟨X.Leg, X.finiteLeg, U⟩) (Y := Y) hU

/-- A diagonal of width `4(q-1)+1` pays for the copy and returns an
independent wire of width `q`. -/
theorem rawLogPrice_copy_one_shot [Infinite K] (hc : 0 ≤ c) (T : Raw.{0} I K)
    (σ : Fin 3 → I) {q : ℕ} (hq : 0 < q)
    (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) (hT : T.coeff ≠ 0) :
    rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun x => hA (x (σ 0)))) +
      rawWireDistance φ c (σ 0) (σ 1) * Real.logb 2 q ≤ rawLogPrice φ c T +
      rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ) *
        Real.logb 2 (4 * (q - 1) + 1 : ℕ) := by
  let : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  let L := 4 * (q - 1) + 1
  let w := ![σ 0, σ 1]
  let : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp (Nat.succ_pos _)
  have h := rawLogPrice_le_of_restrictionClosure φ c hc (T.copyOutput_mem_closure σ hA hB hmatch)
  have e := ofRaw_eq_iff.mpr (T.copyOutput_equivalent σ hA)
  have ep := congrArg (fun x : TensorClass I K => c * Real.logb 2 (φ.val x : ℝ)) e
  change rawLogPrice φ c (T.copyOutput σ hA) = rawLogPrice φ c _ at ep
  rw [ep, rawLogPrice_mul φ c _ _ ((T.appendLabel_nonzero_iff ..).mpr hT)
    (Raw.grouped_label_ne_zero w), rawLogPrice_mul φ c T _ hT (Raw.grouped_label_ne_zero σ),
    rawLogPrice_group_diagonal φ w c (α := Fin q),
    rawLogPrice_group_diagonal φ σ c (α := Fin L), Fintype.card_fin, Fintype.card_fin] at h
  exact h

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ConcreteSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compact spectrum of actual finite-party tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The compactness assertion of the spectral comparison proposition with
the genuine tensor semiring and local restriction order. -/
theorem isCompact_spectrum :
    IsCompact (normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·)) :=
  isCompact_normalizedSpectrum _ exists_le_natCast

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_StretchClassPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate evaluation of a spectral price on nonzero tensor classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators NNReal

section
open SiteTensor

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

theorem classPrice_scaled_log (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))
    (c : ℝ) (x : TensorClass.{v} I K) :
    classPrice (c • logPoint φ) x = c * Real.logb 2 (φ.val x : ℝ) := by
  by_cases hx : x = 0
  · simp [classPrice, hx, φ.property.1]
  · simp only [classPrice, hx, ↓reduceDIte]
    rfl

end SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PlacementPullback
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_empty _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pulling a price back to the indices of a placement

A placement can list the same metric point many times. Factor it through the
finite set of occupied points. On that set the injective placement supplies
a normalized spectral point; grouping along the surjection pulls this point
back to the original tensor semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] {X K : Type*} [MetricSpace X] [Field K]

/-- All tensors placed according to a fixed list are priced by a single
spectral price on the original finite set of indices. The list may have
repetitions, and a constant list yields the zero price. -/
theorem exists_spectralPrice_of_placement (P : SpectralPlacementPrices K X) (σ : I → X) :
    ∃ g : NonzeroProduct.{0} I K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      ∀ T : Raw.{0} I K, P.price T σ = classPrice g (ofRaw T) := by
  classical
  let A := Set.range σ
  let : Fintype A := Fintype.ofFinite A
  let J := Fin (Fintype.card A)
  let e : A ≃ J := Fintype.equivFin A
  let v : J ↪ X := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let q : I → J := e ∘ Set.rangeFactorization σ
  have hq : Function.Surjective q := e.surjective.comp Set.rangeFactorization_surjective
  have hvq : v ∘ q = σ := funext fun i => congrArg Subtype.val (e.symm_apply_apply _)
  let : Nonempty J := ⟨q (Classical.arbitrary I)⟩
  rcases subsingleton_or_nontrivial J with hJ | hJ
  · let i := Classical.arbitrary I
    have hs : σ = fun _ => σ i := by
      rw [← hvq]
      exact funext fun j => congrArg v (Subsingleton.elim (q j) (q i))
    refine ⟨0, Or.inl rfl, fun T => ?_⟩
    exact (congrArg (P.price T) hs).trans <|
      (P.collapsed T (σ i)).trans (classPrice_zero _).symm
  · obtain ⟨φ, hpos, hφ⟩ := P.normalized_group v
    let ψ := groupSpectralPoint q hq φ
    let d := P.price (Raw.diagonal J K (Fin 2)) v
    refine ⟨d • logPoint ψ, Or.inr ⟨ψ, d, hpos, rfl⟩, fun T => ?_⟩
    by_cases hT : T.coeff = 0
    · rw [P.zero_tensor T hT σ, (ofRaw_eq_zero_iff T).mpr hT]
      simp [classPrice]
    rw [← hvq, hφ q T hT, classPrice_scaled_log]
    rfl

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Prices
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices for the exterior-algebra relocation argument

Tensor powers and wire dimensions may change at each depth of the exterior
splitting argument. A fixed finite list of sites supplies one common scaling
factor for the ordinary addition loss throughout the argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section
namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] {K : Type*} [Field K]

omit [Fintype I] in
theorem Raw.powerTensor_ne_zero (T : Raw.{0} I K) (hT : T.coeff ≠ 0) (n : ℕ) :
    (T.powerTensor n).coeff ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, T.coeff x ≠ 0 := Function.ne_iff.mp hT
  intro h
  have hz := congrFun h (fun i _ ↦ x i)
  change (∏ _ : Fin n, T.coeff x) = 0 at hz
  exact (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hx) hz

end SiteTensor

namespace SpectralPlacementPrices
open SiteTensor

variable {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- For a finite list of sites, either every grouped price vanishes or one
positively scaled normalized spectral point gives all grouped prices, even
when the original list has repetitions. -/
theorem zero_or_common_group_price {J : Type} [Fintype J] [Nonempty J] (p : J → X) :
    (∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J), P.price T (p ∘ σ) = 0) ∨
    ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ),
      0 < c ∧ ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J),
        P.price T (p ∘ σ) = rawLogPrice φ c (T.group σ) := by
  obtain ⟨g, hg, hprice⟩ := P.exists_spectralPrice_of_placement p
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · left
    intro I _ T σ
    simp only [P.group, hprice, classPrice_zero]
  · refine Or.inr ⟨φ, c, hc, ?_⟩
    intro I _ T σ
    rw [P.group, hprice, classPrice_scaled_log]
    rfl

end SpectralPlacementPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelPower
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Copying a coefficient label in a tensor power

Grouping the powers of a tensor with a copied label gives the same restriction
class as copying the entire label word after grouping.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.Raw

open scoped Classical

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]

theorem ofRaw_powerTensor (T : Raw.{0} I K) (m : ℕ) :
    ofRaw (T.powerTensor m) = ofRaw T ^ m :=
  ofRaw_groupedPower m T.coeff

omit [Fintype I] [Nonempty I] in
/-- If two local labels agree on the support, their words also agree on
the support of any power, including after encoding the word. -/
theorem powerTensor_labels_match (T : Raw.{0} I K) {a b : I} {D E : Type*}
    (ha : T.Leg a → D) (hb : T.Leg b → D)
    (hmatch : ∀ x, T.coeff x ≠ 0 → ha (x a) = hb (x b))
    (m : ℕ) (encode : (Fin m → D) → E) (x : ∀ i, (T.powerTensor m).Leg i)
    (hx : (T.powerTensor m).coeff x ≠ 0) :
    encode (fun j => ha (x a j)) = encode (fun j => hb (x b j)) := by
  apply congrArg encode
  funext j
  apply hmatch (fun i => x i j)
  intro hj
  exact hx (Finset.prod_eq_zero (Finset.mem_univ j) hj)

/-- The entire copied word may use any alphabet in bijection with words of
length `m`. Taking `D = Fin q` and `E = Fin (q ^ m)` gives the CD power step. -/
theorem ofRaw_appendLabel_power (T : Raw.{0} I K) (s : I) {D E : Type} [Fintype D] [Fintype E]
    (label : (∀ i, T.Leg i) → D) (m : ℕ) (e : (Fin m → D) ≃ E) :
    ofRaw ((T.powerTensor m).appendLabel s E (fun x => e (fun j => label (fun i => x i j)))) =
      ofRaw (T.appendLabel s D label) ^ m := by
  classical
  rw [← ofRaw_powerTensor]
  symm
  apply Quotient.sound
  apply reindex_equivalent (fun _ => wordCopyEquiv e)
  intro x
  let w : Fin m → D := fun j => (x s j).2 ⟨(), rfl⟩
  let l : Fin m → D := fun j => label (fun i => (x i j).1)
  let t : Fin m → K := fun j => T.coeff (fun i => (x i j).1)
  change (∏ j, if w j = l j then t j else 0) = if e w = e l then ∏ j, t j else 0
  by_cases h : w = l
  · simp [h]
  · rw [ite_eq_right (fun he => h (e.injective he))]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelLimit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing the bounded overhead in the copying degeneration

On a tensor power the shared word has `q ^ m` labels. The logarithm of the
auxiliary diagonal is at most `m * log₂ q + 2`; only its linear term survives
when dividing the price estimate by `m`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [Nonempty I] {K : Type*} [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ)

private theorem rawLogPrice_of_power {X Y : Raw.{0} I K} {m : ℕ}
    (h : ofRaw Y = ofRaw X ^ m) : rawLogPrice φ c Y = m * rawLogPrice φ c X := by
  let f := normalizedSpectrum.toRingHom φ
  change c * Real.logb 2 (f (ofRaw Y) : ℝ) = m * (c * Real.logb 2 (f (ofRaw X) : ℝ))
  rw [h, map_pow, NNReal.coe_pow, Real.logb_pow]
  ring

private theorem logb_copy_overhead (q m : ℕ) (hq : 0 < q) :
    Real.logb 2 (4 * (q ^ m - 1) + 1 : ℕ) ≤ 2 + m * Real.logb 2 q := by
  have hp : 0 < q ^ m := pow_pos hq m
  have hsize : 4 * (q ^ m - 1) + 1 ≤ 4 * q ^ m := by omega
  have hlog4 : Real.logb 2 4 = 2 := by
    convert Real.logb_pow 2 (2 : ℝ) 2 using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num [Real.logb_self_eq_one])
  calc
    _ ≤ Real.logb 2 (4 * (q : ℝ) ^ m) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact_mod_cast hsize
    _ = _ := by rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, hlog4]

variable [Infinite K]

/-- The infinite-field copying bound for any placement of the three sites.
The labels at the two original recipients need only agree on the support
of the original tensor. -/
theorem rawLogPrice_copy_infinite (hc : 0 ≤ c) (T : Raw.{0} I K) (σ : Fin 3 → I)
    {q : ℕ} (hq : 0 < q) (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) (hT : T.coeff ≠ 0) :
    rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun z => hA (z (σ 0)))) ≤
      rawLogPrice φ c T + (rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ) -
        rawWireDistance φ c (σ 0) (σ 1)) * Real.logb 2 q := by
  let a := rawLogPrice φ c T
  let b := rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun z => hA (z (σ 0))))
  let d := rawWireDistance φ c (σ 0) (σ 1)
  let δ := rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ)
  let l := Real.logb 2 q
  have hδ : 0 ≤ δ := rawLogPrice_nonneg φ hc _
  change b ≤ a + (δ - d) * l
  by_contra! h
  have hgap : 0 < b - (a + (δ - d) * l) := sub_pos.mpr h
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * δ / (b - (a + (δ - d) * l)))
  let e : (Fin m → Fin q) ≃ Fin (q ^ m) := Fintype.equivFinOfCardEq (by simp)
  let A (x : (T.powerTensor m).Leg (σ 0)) := e (fun j => hA (x j))
  let B (x : (T.powerTensor m).Leg (σ 1)) := e (fun j => hB (x j))
  have finite := rawLogPrice_copy_one_shot φ c hc (T.powerTensor m) σ (pow_pos hq m) A B
    (T.powerTensor_labels_match hA hB hmatch m e) (T.powerTensor_ne_zero hT m)
  have hbase := rawLogPrice_of_power φ c (T.ofRaw_powerTensor m)
  have hcopy := rawLogPrice_of_power φ c
    (T.ofRaw_appendLabel_power (σ 2) (fun z => hA (z (σ 0))) m e)
  change rawLogPrice φ c ((T.powerTensor m).appendLabel (σ 2) (Fin (q ^ m))
    (fun x => A (x (σ 0)))) = m * b at hcopy
  rw [hcopy, hbase, Nat.cast_pow, Real.logb_pow] at finite
  have overhead := mul_le_mul_of_nonneg_left (logb_copy_overhead q m hq) hδ
  have hh : (m : ℝ) * b + d * (m * l) ≤ m * a + δ * (2 + m * l) :=
    finite.trans (add_le_add_right overhead _)
  have large := (div_lt_iff₀ hgap).mp hm
  linarith

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_FinitePlacementDiameter
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wire distance is bounded by the price of a diagonal

A grouped diagonal distributes one common basis label to every recipient.
Projecting, or copying, the local basis indices restricts this tensor to any
list of recipients selected from the original placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical

variable {H I J : Type} {K : Type*} [Fintype H] [Fintype I] [Fintype J]

omit [Fintype J] in
private theorem grouped_diagonal_coeff [CommSemiring K] (σ : I → J) (D : Type) [Fintype D] :
    ((Raw.diagonal I K D).group σ).coeff =
      pushCoeff (fun d (j : J) (_ : {i // σ i = j}) ↦ d) (fun _ : D ↦ (1 : K)) := by
  funext x
  apply Finset.sum_congr rfl
  intro d _
  change (if (fun i ↦ x (σ i) ⟨i, rfl⟩) = (fun _ ↦ d) then 1 else 0) =
    (if (fun _ _ ↦ d) = x then 1 else 0)
  congr 1
  apply propext
  constructor
  · intro hx
    funext j p
    obtain ⟨i, rfl⟩ := p
    exact (congrFun hx i).symm
  · intro hx
    funext i
    exact (congrFun (congrFun hx (σ i)) ⟨i, rfl⟩).symm

/-- A list of recipients, with repetitions allowed, receives a common label
by selecting basis indices independently at each occupied site. -/
theorem Raw.group_diagonal_restricts_of_comp [CommSemiring K] (σ : I → J) (f : H → I)
    (D : Type) [Fintype D] :
    ((diagonal H K D).group (σ ∘ f)).Restricts ((diagonal I K D).group σ) := by
  let crop (j : J) (a : {i // σ i = j} → D) (p : {h // (σ ∘ f) h = j}) : D :=
    a ⟨f p.val, p.property⟩
  have h := pushCoeff_restricts crop ((diagonal I K D).group σ).coeff
  change Crossing.IsRestriction _ _
  have he : ((diagonal H K D).group (σ ∘ f)).coeff =
      pushCoeff (fun x j ↦ crop j (x j)) ((diagonal I K D).group σ).coeff := by
    rw [grouped_diagonal_coeff, grouped_diagonal_coeff]
    erw [pushCoeff_comp]
    rfl
  rw [he]
  exact h

/-- The binary diagonal of an entire placement dominates the wire between
any two of its sites. -/
theorem rawWireDistance_le_group_diagonal [Field K] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    {c : ℝ} (hc : 0 ≤ c) (x : I → J) (i j : I) :
    rawWireDistance φ c (x i) (x j) ≤ rawLogPrice φ c ((Raw.diagonal I K (Fin 2)).group x) := by
  have hf : x ∘ ![i, j] = ![x i, x j] := by funext k; fin_cases k <;> rfl
  simpa only [rawWireDistance, hf] using
    rawLogPrice_mono φ hc (Raw.group_diagonal_restricts_of_comp x ![i, j] (Fin 2))

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ComparisonCatalyst
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing an additive catalyst from strict comparison

A one-unit gain in an ordered semiring can be amplified while reusing its
additive catalyst. Bounding the resulting multiplicative catalyst by a natural
number gives a uniform comparison of all positive powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S] [IsOrderedAddMonoid S] [IsOrderedMonoid S]

omit [IsOrderedMonoid S] in
private theorem reuse_additive_catalyst {a b w : S} (h : a + w ≤ b + w) (n : ℕ) :
    (n : S) * a + w ≤ n * b + w := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ((n + 1 : ℕ) : S) * a + w = a + (n * a + w) := by push_cast <;> ring
      _ ≤ a + (n * b + w) := add_le_add_right ih _
      _ = n * b + (a + w) := by ring
      _ ≤ n * b + (b + w) := add_le_add_right h _
      _ = ((n + 1 : ℕ) : S) * b + w := by push_cast <;> ring

/-- A strict additive gain yields a single natural overhead for every power. -/
theorem powerComparison_of_additiveGain
    (hzero : ∀ z : S, 0 ≤ z) (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S))
    {x y : S} (hy : 1 ≤ y) (gain : ∃ s w : S, 1 + s * x + w ≤ s * y + w) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hgain⟩ := gain
  obtain ⟨j, hj⟩ := hbound w
  let J : S := (j : S) + 1
  have hJ : 1 ≤ J := by
    simpa only [J, zero_add] using add_le_add_left (hzero (j : S)) 1
  have hw : w ≤ J * y := calc
    w ≤ (j : S) := hj
    _ ≤ J := by simpa only [J, add_zero] using add_le_add_right (hzero 1) (j : S)
    _ = J * 1 := (mul_one _).symm
    _ ≤ J * y := mul_le_mul_right hy J
  obtain ⟨r, hr⟩ := hbound (J * x)
  let t : S := r * s + J
  have ht : 1 ≤ t := hJ.trans (by
    simpa only [t, zero_add] using add_le_add_left (hzero ((r : S) * s)) J)
  have hxy : t * x ≤ t * y := calc
    t * x = r * s * x + J * x := by dsimp [t] <;> ring
    _ ≤ r * s * x + r := add_le_add_right hr _
    _ = r * (1 + s * x) + 0 := by ring
    _ ≤ r * (1 + s * x) + w := add_le_add_right (hzero w) _
    _ ≤ r * (s * y) + w := reuse_additive_catalyst hgain r
    _ ≤ r * (s * y) + J * y := add_le_add_right hw _
    _ = t * y := by dsimp [t] <;> ring
  have hpow (n : ℕ) : t * x ^ n ≤ t * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        t * x ^ (n + 1) = (t * x ^ n) * x := by rw [pow_succ, mul_assoc]
        _ ≤ (t * y ^ n) * x := mul_le_mul_left ih x
        _ = (t * x) * y ^ n := by ring
        _ ≤ (t * y) * y ^ n := mul_le_mul_left hxy _
        _ = t * y ^ (n + 1) := by ring
  obtain ⟨c, hc⟩ := hbound t
  refine ⟨c + 1, Nat.succ_pos _, fun n _ => ?_⟩
  calc
    x ^ n = 1 * x ^ n := (one_mul _).symm
    _ ≤ t * x ^ n := mul_le_mul_left ht _
    _ ≤ t * y ^ n := hpow n
    _ ≤ (c : S) * y ^ n := mul_le_mul_left hc _
    _ ≤ (c + 1) • y ^ n := by
      simpa only [succ_nsmul, nsmul_eq_mul, add_zero] using
        add_le_add_right (hzero (y ^ n)) ((c : S) * y ^ n)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ComparisonPreorder
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adjoining a reversed tensor comparison

To separate `x` from `y`, impose the comparison `y ≤ x` and allow tensor
multipliers and a common direct summand. A compression of a positive natural
number in this enlarged preorder is a trade giving a scalar gain in the
original restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S]

theorem TradeLE.reversed (x y : S) : TradeLE x y y x :=
  ⟨1, 0, by simp [add_comm]⟩

variable [IsOrderedAddMonoid S]

theorem TradeLE.add {x y a b c d : S} (h : TradeLE x y a b) (g : TradeLE x y c d) :
    TradeLE x y (a + c) (b + d) := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (c + t*x + v) := by ring
    _ ≤ (b + s*y + w) + (d + t*y + v) := add_le_add hs ht
    _ = _ := by ring

variable [IsOrderedMonoid S]

omit [IsOrderedAddMonoid S] in
theorem TradeLE.mul_left {x y a b : S} (z : S) (h : TradeLE x y a b) :
    TradeLE x y (z*a) (z*b) := by
  obtain ⟨s, w, hs⟩ := h
  refine ⟨z*s, z*w, ?_⟩
  calc
    _ = z * (a + s*x + w) := by ring
    _ ≤ z * (b + s*y + w) := mul_le_mul_right hs z
    _ = _ := by ring

/-- A compression in the enlarged preorder pays for all tensor powers in the
original order. -/
theorem powerComparison_of_tradeCompression (hzero : ∀ a : S, 0 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) {x y : S} (hy : 1 ≤ y)
    {D : S} {m : ℕ} (hm : 0 < m) (h : TradeLE x y (D + m) D) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hs⟩ := h
  have hm' : (1 : S) ≤ (m : S) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa using add_le_add_left (hzero (n : S)) (1 : S)
  apply powerComparison_of_additiveGain hzero hbound hy
  refine ⟨s, D + w, ?_⟩
  calc
    _ ≤ (m : S) + s*x + (D+w) := add_le_add_left (add_le_add_left hm' _) _
    _ = D + m + s*x + w := by ring
    _ ≤ D + s*y + w := hs
    _ = _ := by ring

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Convex_FixedPoint
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed points of continuous maps on compact convex sets of real-valued functions. -/

namespace MatrixMultiplication.AuxiliarySeparation

open Set
open scoped BigOperators

/- q556: OpenAI imports `brouwer_fixed_point` from the foreign package fixed-point-theorems.
Here it is derived from the published `AGT.brouwer_fixed_point` (prove2.me 1b8811e5, Proved);
the import of that statement is added by a port patch. -/
private theorem brouwer_fixed_point {J : Type*} [Fintype J] (D : Set (J → ℝ))
    (hc : Convex ℝ D) (hk : IsCompact D) (hne : D.Nonempty) (g : C(D, D)) :
    ∃ v : D, g v = v := by
  classical
  let f : (J → ℝ) → (J → ℝ) := fun y => if h : y ∈ D then (g ⟨y, h⟩ : J → ℝ) else y
  have hf : ContinuousOn f D := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp g.continuous using 1
    all_goals try with_reducible_and_instances rfl
    funext y
    simp [f]
  have hmap : Set.MapsTo f D D := fun y hy => by
    simp only [f, dif_pos hy]
    exact (g ⟨y, hy⟩).2
  obtain ⟨x, hx, hfx⟩ := AGT.brouwer_fixed_point hc hk hne f hf hmap
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  simpa [f, hx] using hfx

private theorem weightSimplex_convex (J : Type*) [Fintype J] :
    Convex ℝ (weightSimplex J) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro j
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    simpa using hab

private theorem weightSimplex_compact (J : Type*) [Fintype J] :
    IsCompact (weightSimplex J) := by
  have hc : IsClosed (weightSimplex J) := by
    change IsClosed ({w : J → ℝ | ∀ j, 0 ≤ w j} ∩ {w | ∑ j, w j = 1})
    have hn : IsClosed {w : J → ℝ | ∀ j, 0 ≤ w j} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (continuous_apply j : Continuous (fun w : J → ℝ => w j))
    exact hn.inter
      (isClosed_eq (continuous_finsetSum _ fun _ _ => continuous_apply _) continuous_const)
  apply isCompact_Icc.of_isClosed_subset hc
  intro w hw
  constructor
  · exact hw.1
  · intro j
    calc
      w j ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ j)
      _ = 1 := hw.2

/-- A finite continuous system of barycentric weights gives an approximate fixed point.
The approximation is measured on any prescribed finite set of coordinates. -/
theorem exists_approximate_fixedPoint_of_weights
    {I J : Type*} [Fintype J] [Nonempty J]
    {K : Set (I → ℝ)} (hK : Convex ℝ K) (f : C(K, K))
    (a : J → K) (w : J → C(K, ℝ))
    (hw0 : ∀ j x, 0 ≤ w j x) (hw1 : ∀ x, ∑ j, w j x = 1)
    (s : Finset I) (ε : ℝ)
    (hclose : ∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| ≤ ε) :
    ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
  classical
  let D := weightSimplex J
  let b : D → K := fun v =>
    ⟨∑ j, v.val j • (a j).val,
      hK.sum_mem (fun j _ => v.property.1 j) v.property.2 (fun j _ => (a j).property)⟩
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).smul continuous_const
  let q : K → D := fun x => ⟨fun j => w j x, (fun j => hw0 j x), hw1 x⟩
  have hq : Continuous q := by
    exact (continuous_pi fun j => (w j).continuous).subtype_mk _
  let g : C(D, D) := ⟨fun v => q (f (b v)), hq.comp (f.continuous.comp hb)⟩
  have hDne : D.Nonempty := by
    let j₀ : J := Classical.choice inferInstance
    refine ⟨Pi.single j₀ 1, ?_, ?_⟩
    · intro j
      by_cases h : j = j₀ <;> simp [h]
    · simp
  obtain ⟨v, hv⟩ := brouwer_fixed_point D (weightSimplex_convex J)
    (weightSimplex_compact J) hDne g
  let x := b v
  have hwv (j : J) : w j (f x) = v.val j := congrArg (fun t : D => t.val j) hv
  refine ⟨x, fun i hi => ?_⟩
  have hx : x.val i - (f x).val i = ∑ j, v.val j * ((a j).val i - (f x).val i) := by
    change (∑ j, v.val j • (a j).val) i - (f x).val i = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, v.property.2, one_mul]
  rw [abs_sub_comm, hx]
  calc
    |∑ j, v.val j * ((a j).val i - (f x).val i)|
        ≤ ∑ j, |v.val j * ((a j).val i - (f x).val i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, v.val j * |(a j).val i - (f x).val i| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (v.property.1 j)]
    _ ≤ ∑ j, v.val j * ε := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : v.val j = 0
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left
          (hclose (f x) j (by rwa [hwv]) i hi) (v.property.1 j)
    _ = ε := by rw [← Finset.sum_mul, v.property.2, one_mul]

theorem exists_finite_partition_weights {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U : K → Set K := fun a => {x | ∀ i ∈ s, |a.val i - x.val i| < ε}
  have hUo : ∀ a, IsOpen (U a) := by
    intro a
    have hUa : U a = ⋂ i ∈ s, {x : K | |a.val i - x.val i| < ε} := by
      ext x
      simp [U]
    rw [hUa]
    apply isOpen_biInter_finset
    intro i hi
    exact isOpen_lt (continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)).abs continuous_const
  have hUc : (univ : Set K) ⊆ ⋃ a, U a := by
    intro x hx
    refine mem_iUnion.mpr ⟨x, ?_⟩
    intro i hi
    simpa using hε
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hUc
  have htc : (univ : Set K) ⊆ ⋃ a : t, U a.val := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hat, hax⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a, hat⟩, hax⟩
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun a : t => U a.val) (fun a => hUo a.val) htc
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, (fun j => (e j).val), (fun j => w (e j)), ?_, ?_, ?_⟩
  · intro x j
    exact w.nonneg (e j) x
  · intro x
    change ∑ j, w (e j) x = 1
    calc
      ∑ j, w (e j) x = ∑ a : t, w a x := e.sum_comp (fun a => w a x)
      _ = 1 := by simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x)
  · intro x j hj i hi
    exact hw (e j) (subset_closure hj) i hi


theorem exists_finite_partition_weights_nonempty {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (hne : K.Nonempty) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  obtain ⟨n, a, w, hw0, hw1, hwa⟩ := exists_finite_partition_weights hK s hε
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    obtain ⟨x, hx⟩ := hne
    simpa using hw1 ⟨x, hx⟩
  exact ⟨n, hn, a, w, hw0, hw1, hwa⟩

theorem compact_approx_limit {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (_hne : K.Nonempty) (f : K → (I → ℝ)) (hf : Continuous f)
    (happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |f x i - x.val i| ≤ ε) :
    ∃ x : K, f x = x.val := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let C : (I × {ε : ℝ // 0 < ε}) → Set K :=
    fun p => {x | |f x p.1 - x.val p.1| ≤ p.2.val}
  have hclosed (p : I × {ε : ℝ // 0 < ε}) : IsClosed (C p) := by
    exact isClosed_le
      (((continuous_apply p.1).comp hf).sub
        ((continuous_apply p.1).comp continuous_subtype_val)).abs continuous_const
  have hfinite (s : Finset (I × {ε : ℝ // 0 < ε})) :
      (⋂ p ∈ s, C p).Nonempty := by
    let es : Finset ℝ := insert 1 (s.image fun p => p.2.val)
    have hes : es.Nonempty := ⟨1, by simp [es]⟩
    have he : 0 < es.min' hes := by
      rw [Finset.lt_min'_iff]
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · norm_num
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
        exact p.2.property
    obtain ⟨x, hx⟩ := happrox (s.image Prod.fst) (es.min' hes) he
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter]
    intro p hp
    exact (hx p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)).trans
      (Finset.min'_le es p.2.val (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  refine ⟨x, funext fun i => ?_⟩
  have hzero : |f x i - x.val i| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    simpa only [C, Set.mem_ofPred_eq, zero_add] using
      (Set.mem_iInter.mp hx (i, ⟨ε, hε⟩))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))


/-- Schauder--Tychonoff for an arbitrary product of real lines. Compactness of the
set, rather than finite dimensionality of the ambient space, is the hypothesis. -/
theorem compact_convex_fixedPoint {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : C(K, K)) : ∃ x : K, f x = x := by
  have happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
    intro s ε hε
    obtain ⟨n, hn, a, w, hw0, hw1, hwa⟩ :=
      exists_finite_partition_weights_nonempty hKcompact hKne s hε
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact exists_approximate_fixedPoint_of_weights hKconvex f a w
      (fun j x => hw0 x j) hw1 s ε
      (fun x j hj i hi => (hwa x j hj i hi).le)
  obtain ⟨x, hx⟩ := compact_approx_limit hKcompact hKne
    (fun x => (f x).val) (continuous_subtype_val.comp f.continuous) happrox
  exact ⟨x, Subtype.ext hx⟩

/-- An unbundled form of the product-space fixed-point theorem. -/
theorem compact_convex_fixedPoint_of_continuous {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : K → K) (hf : Continuous f) : ∃ x : K, f x = x :=
  compact_convex_fixedPoint hKcompact hKconvex hKne ⟨f, hf⟩

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_NormalizedStates
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Compact convex spaces of normalized additive states

These are the closed linear constraints in Appendix A. The nonemptiness of
this state space, and its instantiation by the tensor restriction semiring,
are separate statements.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

theorem normalizedStates_isClosed (R : S → ℝ) (d : S) (k : ℝ) :
    IsClosed (normalizedStates R d k) := by
  unfold normalizedStates
  have hb : IsClosed {f : S → ℝ | ∀ x, 0 ≤ f x ∧ f x ≤ R x} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro x
    exact (isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_le (continuous_apply x) continuous_const)
  have hn : IsClosed {f : S → ℝ | f 1 = 1} :=
    isClosed_eq (continuous_apply 1) continuous_const
  have ha : IsClosed {f : S → ℝ | ∀ x y, f (x + y) = f x + f y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y))
        ((continuous_apply x).add (continuous_apply y))
  have hm : IsClosed {f : S → ℝ | ∀ x y, x ≤ y → f x ≤ f y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply x) (continuous_apply y)
  have hd : IsClosed {f : S → ℝ | ∀ x, k * f x ≤ f (d * x)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le (continuous_const.mul (continuous_apply x)) (continuous_apply (d * x))
  exact hb.inter (hn.inter (ha.inter (hm.inter hd)))

theorem normalizedStates_isCompact (R : S → ℝ) (d : S) (k : ℝ) :
    IsCompact (normalizedStates R d k) := by
  apply (isCompact_univ_pi (fun x => isCompact_Icc (a := (0 : ℝ)) (b := R x))).of_isClosed_subset
    (normalizedStates_isClosed R d k)
  intro f hf x _
  exact hf.1 x

theorem normalizedStates_convex (R : S → ℝ) (d : S) (k : ℝ) :
    Convex ℝ (normalizedStates R d k) := by
  intro f hf g hg a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ a * f x + b * g x ∧ a * f x + b * g x ≤ R x
    constructor
    · exact add_nonneg (mul_nonneg ha (hf.1 x).1) (mul_nonneg hb (hg.1 x).1)
    · calc
        a * f x + b * g x ≤ a * R x + b * R x :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.1 x).2 ha)
            (mul_le_mul_of_nonneg_left (hg.1 x).2 hb)
        _ = R x := by rw [← add_mul, hab, one_mul]
  · change a * f 1 + b * g 1 = 1
    rw [hf.2.1, hg.2.1, mul_one, mul_one, hab]
  · intro x y
    change a * f (x + y) + b * g (x + y) =
      (a * f x + b * g x) + (a * f y + b * g y)
    rw [hf.2.2.1, hg.2.2.1]
    ring
  · intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.1 x y hxy) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.1 x y hxy) hb)
  · intro x
    change k * (a * f x + b * g x) ≤ a * f (d * x) + b * g (d * x)
    calc
      k * (a * f x + b * g x) = a * (k * f x) + b * (k * g x) := by ring
      _ ≤ a * f (d * x) + b * g (d * x) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.2 x) ha)
          (mul_le_mul_of_nonneg_left (hg.2.2.2.2 x) hb)

theorem state_zero {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) : f 0 = 0 := by
  have h := hf.2.2.1 0 0
  rw [zero_add] at h
  linarith

theorem state_nat_mul {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) (n : ℕ) (x : S) :
    f ((n : S) * x) = (n : ℝ) * f x := by
  induction n with
  | zero => simp [state_zero hf]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hf.2.2.1, ih]
    push_cast
    ring

theorem state_one_le {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) {z : S} (hz : 1 ≤ z) : 1 ≤ f z := by
  simpa only [hf.2.1] using hf.2.2.2.1 1 z hz

/-- Translation followed by normalization preserves every state constraint.
The two order hypotheses are exactly those supplied by tensor multiplication
and the finite rank bound in the restriction semiring. -/
theorem state_rescale {R : S → ℕ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates (fun x => (R x : ℝ)) d k) (z : S)
    (hz : 1 ≤ z)
    (hmulmono : ∀ x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ x : S, z * x ≤ (R x : S) * z) :
    (fun x => f (z * x) / f z) ∈ normalizedStates (fun x => (R x : ℝ)) d k := by
  have hfz : 0 < f z := lt_of_lt_of_le zero_lt_one (state_one_le hf hz)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨div_nonneg (hf.1 (z * x)).1 hfz.le, ?_⟩
    apply (div_le_iff₀ hfz).mpr
    have h := hf.2.2.2.1 (z * x) ((R x : S) * z) (hdom x)
    simpa only [state_nat_mul hf] using h
  · simp [mul_one, ne_of_gt hfz]
  · intro x y
    change f (z * (x + y)) / f z = f (z * x) / f z + f (z * y) / f z
    rw [mul_add, hf.2.2.1, add_div]
  · intro x y hxy
    exact div_le_div_of_nonneg_right (hf.2.2.2.1 _ _ (hmulmono x y hxy)) hfz.le
  · intro x
    have h := hf.2.2.2.2 (z * x)
    have hc : d * (z * x) = z * (d * x) := by ring
    rw [hc] at h
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h hfz.le

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_MultiplicativeStates
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Multiplicative states obtained by normalizing translates of additive states. -/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S]

theorem normalizedTranslate_continuousOn {K : Set (S → ℝ)} (z : S)
    (hz : ∀ f ∈ K, f z ≠ 0) :
    Continuous (fun f : K => normalizedTranslate z f.val) := by
  apply continuous_pi
  intro x
  exact ((continuous_apply (z * x)).comp continuous_subtype_val).div
    ((continuous_apply z).comp continuous_subtype_val) (fun f => hz f.val f.property)

theorem frozenConstraint_isClosed (z : S) (c : ℝ) :
    IsClosed (frozenConstraint z c) := by
  unfold frozenConstraint
  simp only [ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_apply (z * x)) (continuous_const.mul (continuous_apply x))

theorem frozenSlice_isCompact {C : Set (S → ℝ)} (hC : IsCompact C) (z : S) (c : ℝ) :
    IsCompact (frozenSlice C z c) :=
  hC.inter_right (frozenConstraint_isClosed z c)

theorem frozenConstraint_convex (z : S) (c : ℝ) :
    Convex ℝ (frozenConstraint z c) := by
  intro f hf g hg a b _ _ _ x
  change a * f (z * x) + b * g (z * x) = c * (a * f x + b * g x)
  rw [hf x, hg x]
  ring

theorem frozenSlice_convex {C : Set (S → ℝ)} (hC : Convex ℝ C) (z : S) (c : ℝ) :
    Convex ℝ (frozenSlice C z c) :=
  hC.inter (frozenConstraint_convex z c)

theorem normalizedTranslate_mem_frozenConstraint {z w : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) :
    normalizedTranslate w f ∈ frozenConstraint z c := by
  intro x
  change f (w * (z * x)) / f w = c * (f (w * x) / f w)
  rw [show w * (z * x) = z * (w * x) by ac_rfl, hf (w * x)]
  ring

theorem frozenSlice_mapsTo_normalizedTranslate {C : Set (S → ℝ)} {z w : S} {c : ℝ}
    (hC : MapsTo (normalizedTranslate w) C C) :
    MapsTo (normalizedTranslate w) (frozenSlice C z c) (frozenSlice C z c) := by
  intro f hf
  exact ⟨hC hf.1, normalizedTranslate_mem_frozenConstraint hf.2⟩

theorem frozenConstraint_value {z : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) (hf1 : f 1 = 1) : f z = c := by
  simpa only [mul_one, hf1] using hf 1

theorem normalizedTranslate_eq_mem_frozenConstraint {z : S} {f : S → ℝ}
    (hfz : f z ≠ 0) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) := by
  intro x
  have hx : f (z * x) / f z = f x := congrFun hf x
  exact (div_eq_iff hfz).mp hx |>.trans (mul_comm _ _)

theorem normalizedTranslate_eq_nonzero {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) : f z ≠ 0 := by
  intro hfz
  have hx := congrFun hf 1
  simp [normalizedTranslate, hfz, hf1] at hx

theorem normalizedTranslate_eq_mem_frozenConstraint_of_normalized {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) :=
  normalizedTranslate_eq_mem_frozenConstraint (normalizedTranslate_eq_nonzero hf1 hf) hf

theorem normalizedTranslate_eq_mem_frozenSlice {C : Set (S → ℝ)} {z : S} {f : S → ℝ}
    (hfC : f ∈ C) (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenSlice C z (f z) :=
  ⟨hfC, normalizedTranslate_eq_mem_frozenConstraint_of_normalized hf1 hf⟩

/-- Every finite collection of multiplication identities holds throughout a
nonempty compact convex subset that remains invariant under all translates. -/
theorem exists_finite_multiplicative_slice {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K)
    (t : Finset {z : S // z ≠ 0}) :
    ∃ C : Set (S → ℝ), C ⊆ K ∧ C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) C C) ∧
      ∀ f ∈ C, ∀ z ∈ t, ∀ x, f (z.val * x) = f z.val * f x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      exact ⟨K, Subset.rfl, hKne, hKcompact, hKconvex, hKmap, by simp⟩
  | @insert z t hzt ih =>
      obtain ⟨C, hCK, hCne, hCcompact, hCconvex, hCmap, hCt⟩ := ih
      let P : C → C := fun f =>
        ⟨normalizedTranslate z.val f.val, hCmap z.val z.property f.property⟩
      have hP : Continuous P := by
        apply Continuous.subtype_mk
        exact normalizedTranslate_continuousOn z.val
          (fun f hf => hKnonzero f (hCK hf) z.val z.property)
      obtain ⟨g, hg⟩ := compact_convex_fixedPoint_of_continuous
        hCcompact hCconvex hCne P hP
      have hg' : normalizedTranslate z.val g.val = g.val := congrArg Subtype.val hg
      let c : ℝ := g.val z.val
      let D := frozenSlice C z.val c
      have hDC : D ⊆ C := fun _ hf => hf.1
      have hDK : D ⊆ K := hDC.trans hCK
      refine ⟨D, hDK, ?_, frozenSlice_isCompact hCcompact z.val c,
        frozenSlice_convex hCconvex z.val c, ?_, ?_⟩
      · exact ⟨g.val, normalizedTranslate_eq_mem_frozenSlice g.property
          (hKnorm g.val (hCK g.property)) hg'⟩
      · intro w hw
        exact frozenSlice_mapsTo_normalizedTranslate (hCmap w hw)
      · intro f hf w hw x
        rcases Finset.mem_insert.mp hw with rfl | hwt
        · have hfc : f w.val = c := frozenConstraint_value hf.2 (hKnorm f (hDK hf))
          rw [hfc]
          exact hf.2 x
        · exact hCt f (hDC hf) w hwt x

/-- A compact convex normalized state space invariant under multiplication
translates contains a multiplicative state. Frozen eigenvalue slices preserve
convexity at each finite fixed-point step. -/
theorem exists_multiplicative_of_invariant_states {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1) (hKzero : ∀ f ∈ K, f 0 = 0)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K) :
    ∃ f ∈ K, ∀ x y, f (x * y) = f x * f y := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  let F : {z : S // z ≠ 0} → Set K :=
    fun z => {f | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
  have hFclosed (z : {z : S // z ≠ 0}) : IsClosed (F z) := by
    change IsClosed {f : K | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq ((continuous_apply (z.val * x)).comp continuous_subtype_val)
        (((continuous_apply z.val).comp continuous_subtype_val).mul
          ((continuous_apply x).comp continuous_subtype_val))
  have hFfinite (t : Finset {z : S // z ≠ 0}) : (⋂ z ∈ t, F z).Nonempty := by
    obtain ⟨C, hCK, hCne, _, _, _, hCt⟩ := exists_finite_multiplicative_slice
      hKcompact hKconvex hKne hKnorm hKnonzero hKmap t
    obtain ⟨f, hf⟩ := hCne
    refine ⟨⟨f, hCK hf⟩, ?_⟩
    simp only [mem_iInter]
    intro z hz
    exact hCt f hf z hz
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hFclosed hFfinite
  refine ⟨f.val, f.property, fun x y => ?_⟩
  by_cases hx : x = 0
  · simp [hx, hKzero f.val f.property]
  · exact mem_iInter.mp hf ⟨x, hx⟩ y

/-- Appendix A.2 for a ranked restriction semiring: once the preliminary
normalized state set is nonempty, it contains a multiplicative state. -/
theorem normalizedStates_exists_multiplicative [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ f ∈ normalizedStates (fun x => (R x : ℝ)) d k,
      ∀ x y, f (x * y) = f x * f y := by
  apply exists_multiplicative_of_invariant_states
    (normalizedStates_isCompact _ d k) (normalizedStates_convex _ d k) hne
  · exact fun _ hf => hf.2.1
  · exact fun _ hf => state_zero hf
  · intro f hf z hz
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (state_one_le hf (hunit z hz)))
  · intro z hz f hf
    exact state_rescale hf z (hunit z hz) (hmulmono z) (hdom z)

/-- The multiplicative state as a normalized monotone semiring homomorphism,
with the original rank bounds and detector inequality preserved. -/
theorem exists_monotone_semiringHom_of_normalizedStates [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ R x) ∧ k ≤ χ d := by
  obtain ⟨f, hf, hfmul⟩ :=
    normalizedStates_exists_multiplicative R d k hunit hmulmono hdom hne
  let χ : S →+* ℝ :=
    { toFun := f
      map_zero' := state_zero hf
      map_one' := hf.2.1
      map_add' := hf.2.2.1
      map_mul' := hfmul }
  refine ⟨χ, ?_, hf.1, ?_⟩
  · intro x y hxy
    exact hf.2.2.2.1 x y hxy
  · simpa only [χ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      mul_one, hf.2.1] using hf.2.2.2.2 1

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Convex_ConeSupport
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Independent generators for a finite conical combination

Every conical combination can be expressed using a linearly independent
subfamily of its original generators.
-/

namespace MatrixMultiplication.AuxiliarySeparation

variable {I E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem exists_positive_relation (A : I → E) (s : Finset I)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ g : I → ℝ, (∑ i ∈ s, g i • A i) = 0 ∧ ∃ i ∈ s, 0 < g i := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ :=
    (not_linearIndepOn_finset_iff (R := ℝ) (v := A)).mp h
  rcases lt_or_gt_of_ne hgi with hneg | hpos
  · refine ⟨fun j ↦ -g j, ?_, i, hi, neg_pos.mpr hneg⟩
    simp_rw [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
  · exact ⟨g, hg, i, hi, hpos⟩

private theorem exists_nonneg_representation_erase [DecidableEq I] (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ i ∈ s, ∃ v : I → ℝ, (∀ j ∈ s.erase i, 0 ≤ v j) ∧
      (∑ j ∈ s.erase i, v j • A j) = ∑ j ∈ s, w j • A j := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ := exists_positive_relation A s h
  let p := s.filter fun i ↦ 0 < g i
  obtain ⟨i₀, hi₀, hmin⟩ :
      ∃ i₀ ∈ p, ∀ j ∈ p, w i₀ / g i₀ ≤ w j / g j := by
    apply p.exists_min_image
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hi₀s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
  have hgi₀ : 0 < g i₀ := (Finset.mem_filter.mp hi₀).2
  let v : I → ℝ := fun j ↦ w j - w i₀ / g i₀ * g j
  have hvi₀ : v i₀ = 0 := by simp [v, ne_of_gt hgi₀]
  refine ⟨i₀, hi₀s, v, ?_, ?_⟩
  · intro j hj
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    dsimp [v]
    apply sub_nonneg.mpr
    by_cases hjp : j ∈ p
    · have hgj : 0 < g j := (Finset.mem_filter.mp hjp).2
      exact (le_div_iff₀ hgj).mp (hmin j hjp)
    · have hgj : g j ≤ 0 := by
        simpa only [p, Finset.mem_filter, hjs, true_and, not_lt] using hjp
      exact (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hw i₀ hi₀s) hgi₀.le) hgj).trans (hw j hjs)
  · calc
      (∑ j ∈ s.erase i₀, v j • A j) = ∑ j ∈ s, v j • A j := by
        apply Finset.sum_erase
        rw [hvi₀, zero_smul]
      _ = ∑ j ∈ s, w j • A j := by
        simp only [v, sub_smul, mul_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum, hg, smul_zero, sub_zero]

/-- A nonnegative finite combination uses a linearly independent subfamily
after possibly changing its coefficients. -/
theorem exists_nonneg_representation_linearIndependent (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ t : Finset I, t ⊆ s ∧ LinearIndependent ℝ (fun i : t ↦ A i) ∧
      ∃ v : I → ℝ, (∀ i ∈ t, 0 ≤ v i) ∧
        (∑ i ∈ t, v i • A i) = ∑ i ∈ s, w i • A i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hs : LinearIndependent ℝ (fun i : s ↦ A i)
    · exact ⟨s, Finset.Subset.refl _, hs, w, hw, rfl⟩
    · obtain ⟨i, hi, v, hv, heq⟩ := exists_nonneg_representation_erase A s w hw hs
      obtain ⟨t, hts, ht, z, hz, hzeq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) v hv
      exact ⟨t, hts.trans (Finset.erase_subset _ _), ht, z, hz, hzeq.trans heq⟩

/-- Every element of a finitely generated cone belongs to the cone generated
by some linearly independent subfamily of the given generators. -/
theorem exists_linearIndependent_subcone [Fintype I] (A : I → E) {x : E}
    (hx : x ∈ PointedCone.hull ℝ (Set.range A)) :
    ∃ s : Finset I, LinearIndependent ℝ (fun i : s ↦ A i) ∧
      x ∈ PointedCone.hull ℝ (Set.range (fun i : s ↦ A i)) := by
  classical
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun {c : ℝ // 0 ≤ c}).mp hx
  obtain ⟨s, _, hs, v, hv, heq⟩ :=
    exists_nonneg_representation_linearIndependent A Finset.univ
      (fun i ↦ (w i : ℝ)) (fun i _ ↦ (w i).property)
  refine ⟨s, hs, ?_⟩
  have hsum : (∑ i ∈ s, v i • A i) = x := by
    exact heq.trans (by simpa only [← Nonneg.coe_smul] using hw)
  rw [← hsum]
  apply Submodule.sum_mem
  intro i hi
  exact PointedCone.smul_mem _ (hv i hi)
    (PointedCone.subset_hull ⟨⟨i, hi⟩, rfl⟩)

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Convex_FiniteConeClosed
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Closed finitely generated cones
-/

open Topology

namespace MatrixMultiplication.AuxiliarySeparation

/-- A finite conic combination is a sum with nonnegative coefficients. -/
theorem mem_pointedCone_hull_range_iff {I E : Type*} [Fintype I]
    [AddCommGroup E] [Module ℝ E] (A : I → E) (x : E) :
    x ∈ PointedCone.hull ℝ (Set.range A) ↔
      ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • A i = x := by
  rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i : ℝ), fun i ↦ (c i).2, hc⟩
  · rintro ⟨c, hc, hcx⟩
    exact ⟨fun i ↦ ⟨c i, hc i⟩, hcx⟩

/-- The cone spanned by a finite linearly independent family is closed. -/
theorem isClosed_pointedCone_hull_range_of_linearIndependent
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) (hA : LinearIndependent ℝ A) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  let f := Fintype.linearCombination ℝ A
  have hf : IsClosedEmbedding f :=
    LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hA.fintypeLinearCombination_injective)
  have hnonneg : IsClosed {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le (continuous_const : Continuous fun _ : I → ℝ ↦ (0 : ℝ)) (continuous_apply i)
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      f '' {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    ext x
    change x ∈ PointedCone.hull ℝ (Set.range A) ↔ _
    rw [mem_pointedCone_hull_range_iff]
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact hf.isClosedMap _ hnonneg

/-- A cone generated by a finite family of real vectors is closed. -/
theorem isClosed_pointedCone_hull_range
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  classical
  let S := {s : Finset I // LinearIndependent ℝ (fun i : s ↦ A i)}
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      ⋃ s : S, (PointedCone.hull ℝ (Set.range (fun i : s.1 ↦ A i)) : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hx⟩ := exists_linearIndependent_subcone A hx
      exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hx⟩
    · intro hx
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
      apply Submodule.span_mono _ hs
      rintro _ ⟨i, rfl⟩
      exact ⟨i.1, rfl⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun s : S ↦
    isClosed_pointedCone_hull_range_of_linearIndependent _ s.2

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Convex_RationalDenominators
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Clearing denominators in nonnegative rational families
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Every natural multiple of a denominator clears its nonnegative rational. -/
theorem exists_nat_eq_mul_rat_of_den_dvd {q : ℚ} (hq : 0 ≤ q)
    {D : ℕ} (hD : q.den ∣ D) :
    ∃ c : ℕ, (D : ℚ) * q = (c : ℚ) := by
  obtain ⟨k, rfl⟩ := hD
  refine ⟨k * q.num.toNat, ?_⟩
  have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  push_cast
  rw [hnum]
  calc
    (q.den : ℚ) * k * q = k * ((q.den : ℚ) * q) := by ring
    _ = k * (q.num : ℚ) := by rw [Rat.den_mul_eq_num]

/-- A finite nonnegative rational family has a common positive denominator
which turns every coefficient into a natural number. -/
theorem exists_nat_mul_eq_nat {I : Type*} [Fintype I]
    (q : I → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ, ∀ i, (D : ℚ) * q i = (c i : ℚ) := by
  classical
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hc : ∀ i, ∃ c : ℕ, (D : ℚ) * q i = (c : ℚ) := by
    intro i
    exact exists_nat_eq_mul_rat_of_den_dvd (hq i)
      (Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i))
  choose c hc using hc
  exact ⟨D, hD, c, hc⟩

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Convex_RationalSpan
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Descent of rational linear systems

A rational linear system which has a real solution also has a rational solution.
The proof applies a rational-linear projection from the reals onto the rationals.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- A rational-linear functional on the reals taking `1` to `1`. -/
theorem exists_ratLinear_one :
    ∃ p : ℝ →ₗ[ℚ] ℚ, p 1 = 1 :=
  Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)

/-- A rational-linear projection from the reals to the rationals. -/
theorem exists_ratLinear_retraction :
    ∃ p : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, p (q : ℝ) = q := by
  obtain ⟨p, hp⟩ := exists_ratLinear_one
  refine ⟨p, fun q ↦ ?_⟩
  have h := p.map_smul q (1 : ℝ)
  simpa [hp] using h

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Convex_RationalCone
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!+# Rational nonnegative certificates

Finite rational linear systems with a nonnegative real solution have a
nonnegative rational solution. Affinely independent convex representations
allow a rational-linear projection to preserve the coefficients exactly.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- In an affinely independent rational family, the coefficients of a real
convex representation of a rational point are rational. -/
theorem exists_rat_convex_weights_of_affineIndependent
    {I J : Type*} [Fintype I] (v : I → J → ℚ) (b : J → ℚ)
    (w : I → ℝ)
    (hpos : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (heq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast b)
    (hind : AffineIndependent ℝ (fun i ↦ rationalVectorCast (v i))) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      ∑ i, q i • v i = b := by
  classical
  obtain ⟨p, hp⟩ := exists_ratLinear_retraction
  have hpone : p 1 = 1 := by simpa using hp 1
  let q : I → ℚ := fun i ↦ p (w i)
  have hqsum : ∑ i, q i = 1 := by
    simpa only [q, map_sum, hpone] using congrArg p hsum
  have hqeq : ∑ i, q i • v i = b := by
    funext j
    have hj := congrFun heq j
    simp only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] at hj
    have hj' := congrArg p hj
    simp only [map_sum, hp] at hj'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    convert hj' using 1
    all_goals try with_reducible_and_instances rfl
    apply Finset.sum_congr rfl
    intro i _
    have hm := p.map_smul (v i j) (w i)
    simpa only [q, Rat.smul_def, smul_eq_mul, mul_comm] using hm.symm
  have hqsumReal : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hqsum
  have hqeqReal :
      ∑ i, (q i : ℝ) • rationalVectorCast (v i) = rationalVectorCast b := by
    funext j
    have hj := congrFun hqeq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    simpa only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] using (show (∑ i, (q i : ℝ) * (v i j : ℝ)) = (b j : ℝ) by
        exact_mod_cast hj)
  have hqw : ∀ i, (q i : ℝ) = w i := by
    intro i
    exact hind.eq_of_sum_eq_sum (s := Finset.univ)
      (hqsumReal.trans hsum.symm) (hqeqReal.trans heq.symm) i (Finset.mem_univ i)
  refine ⟨q, ?_, hqsum, hqeq⟩
  intro i
  exact_mod_cast (hqw i ▸ hpos i : 0 ≤ (q i : ℝ))

/-- Taking the convex hull of rational vectors in real space does not create
new rational points. -/
theorem rationalVectorCast_mem_convexHull_descend
    {J : Type*} {s : Set (J → ℚ)} {b : J → ℚ}
    (h : rationalVectorCast b ∈ convexHull ℝ (rationalVectorCast '' s)) :
    b ∈ convexHull ℚ s := by
  classical
  obtain ⟨I, hI, z, w, hz, hind, hpos, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull h
  let : Fintype I := hI
  have hv : ∀ i, ∃ v ∈ s, rationalVectorCast v = z i := by
    intro i
    exact hz (Set.mem_range_self i)
  choose v hv hvc using hv
  obtain ⟨q, hqpos, hqsum, hqeq⟩ :=
    exists_rat_convex_weights_of_affineIndependent v b w (fun i ↦ (hpos i).le)
      hsum (by simpa only [hvc] using heq) (by simpa only [hvc] using hind)
  exact mem_convexHull_of_exists_fintype q v hqpos hqsum hv hqeq

/-- A rational point in the real cone generated by a finite rational family
already lies in the rational cone generated by that family. -/
theorem mem_rationalCone_of_nonneg_real_solution
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (x : I → ℝ) (hxpos : ∀ i, 0 ≤ x i)
    (hxeq : ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    b ∈ PointedCone.hull ℚ (Set.range A) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ i, x i)
  have hNpos : (0 : ℝ) < N :=
    (Finset.sum_nonneg fun i _ ↦ hxpos i).trans_lt hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNrat : (N : ℚ) ≠ 0 := by exact_mod_cast hNne
  let scaled : J → ℚ := fun j ↦ b j / N
  let v : Option I → J → ℚ := fun i ↦ match i with
    | none => 0
    | some i => A i
  let w : Option I → ℝ := fun i ↦ match i with
    | none => 1 - (∑ i, x i) / N
    | some i => x i / N
  have hwpos : ∀ i, 0 ≤ w i := by
    intro i
    cases i with
    | none =>
      change 0 ≤ 1 - (∑ i, x i) / N
      exact sub_nonneg.mpr ((div_le_one hNpos).2 hN.le)
    | some i => exact div_nonneg (hxpos i) hNpos.le
  have hwsum : ∑ i, w i = 1 := by
    simp only [Fintype.sum_option, w, ← Finset.sum_div]
    ring
  have hweq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast scaled := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_option, w, v, rationalVectorCast_apply, Pi.zero_apply,
      Rat.cast_zero, mul_zero, zero_add, scaled, Rat.cast_div, Rat.cast_natCast]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hxeq]
  let s : Set (J → ℚ) := insert 0 (Set.range A)
  have hv : ∀ i, rationalVectorCast (v i) ∈ rationalVectorCast '' s := by
    intro i
    refine ⟨v i, ?_, rfl⟩
    cases i with
    | none => exact Set.mem_insert 0 _
    | some i => exact Set.mem_insert_of_mem 0 (Set.mem_range_self i)
  have hcReal : rationalVectorCast scaled ∈
      convexHull ℝ (rationalVectorCast '' s) :=
    mem_convexHull_of_exists_fintype w (fun i ↦ rationalVectorCast (v i))
      hwpos hwsum hv hweq
  have hcRat : scaled ∈ convexHull ℚ s :=
    rationalVectorCast_mem_convexHull_descend hcReal
  have hs : s ⊆ PointedCone.hull ℚ (Set.range A) := by
    intro a ha
    rcases ha with rfl | ha
    · exact Submodule.zero_mem _
    · exact PointedCone.subset_hull ha
  have hscaled : scaled ∈ PointedCone.hull ℚ (Set.range A) :=
    convexHull_min hs (PointedCone.convex _) hcRat
  have hscale : (N : ℚ) • scaled = b := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, scaled]
    field_simp
  rw [← hscale]
  exact PointedCone.smul_mem _ (Nat.cast_nonneg N) hscaled

/-- Nonnegative solvability of a finite rational linear system descends from
real coefficients to rational coefficients. The equation index type may be
infinite. -/
theorem exists_nonneg_rat_solution_of_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∀ j, ∑ i, q i * A i j = b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  have hb := mem_rationalCone_of_nonneg_real_solution A b x hxpos hxeq
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun {c : ℚ // 0 ≤ c}).1 hb
  refine ⟨fun i ↦ (q i : ℚ), fun i ↦ (q i).property, ?_⟩
  intro j
  have hj := congrFun hq j
  simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul, smul_eq_mul] using hj

/-- Clearing denominators turns a nonnegative real solution of a rational
system into a positive integer multiple with natural coefficients. -/
theorem exists_nat_scaled_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℚ) * A i j = (D : ℚ) * b j := by
  obtain ⟨q, hqpos, hqeq⟩ := exists_nonneg_rat_solution_of_real A b h
  obtain ⟨D, hDpos, c, hc⟩ := exists_nat_mul_eq_nat q hqpos
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  calc
    ∑ i, (c i : ℚ) * A i j = ∑ i, ((D : ℚ) * q i) * A i j := by simp only [hc]
    _ = (D : ℚ) * ∑ i, q i * A i j := by rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = (D : ℚ) * b j := by rw [hqeq]

/-- Integer form of finite cone certificate extraction. This is the form used
when the selected additive relations have integral coefficients. -/
theorem exists_nat_scaled_int_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℤ) (b : J → ℤ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = (D : ℤ) * b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  obtain ⟨D, hDpos, c, hc⟩ :=
    exists_nat_scaled_solution_of_nonneg_real
      (fun i j ↦ (A i j : ℚ)) (fun j ↦ (b j : ℚ))
      ⟨x, hxpos, by simpa using hxeq⟩
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  exact_mod_cast hc j

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Convex_Farkas
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite rational cone duality

A finite family of integral vectors admits a normalized nonnegative linear
functional whenever the negative normalizing vector has no positive integral
multiple in the monoid generated by the family.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Closed-cone separation followed by rational certificate extraction yields
a normalized nonnegative linear functional. -/
theorem exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hclosed : IsClosed (PointedCone.hull ℝ
      (Set.range (fun i j ↦ (A i j : ℝ))) : Set (J → ℝ)))
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) := by
  classical
  let C : ProperCone ℝ (J → ℝ) :=
    { toSubmodule := PointedCone.hull ℝ (Set.range (fun i j ↦ (A i j : ℝ)))
      isClosed' := hclosed }
  have houtside : -(fun j ↦ (u j : ℝ)) ∉ C := by
    intro hmem
    obtain ⟨x, hx⟩ :=
      (Submodule.mem_span_range_iff_exists_fun {c : ℝ // 0 ≤ c}).1 hmem
    have hreal : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
        ∀ j, ∑ i, x i * (A i j : ℝ) = ((-u j : ℤ) : ℝ) := by
      refine ⟨fun i ↦ (x i : ℝ), fun i ↦ (x i).property, fun j ↦ ?_⟩
      have hj := congrFun hx j
      simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul,
        smul_eq_mul, Pi.neg_apply, Int.cast_neg] using hj
    obtain ⟨D, hD, c, hc⟩ :=
      exists_nat_scaled_int_solution_of_nonneg_real A (fun j ↦ -u j) hreal
    exact hno ⟨D, hD, c, fun j ↦ by simpa only [mul_neg, neg_mul] using hc j⟩
  obtain ⟨f, hf, hfu⟩ := C.hyperplane_separation_point houtside
  have hpos : 0 < f (fun j ↦ (u j : ℝ)) := by
    simpa only [map_neg, neg_neg, neg_lt_zero] using hfu
  refine ⟨(f (fun j ↦ (u j : ℝ)))⁻¹ • f.toLinearMap, ?_, fun i ↦ ?_⟩
  · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    exact inv_mul_cancel₀ hpos.ne'
  · change 0 ≤ (f (fun j ↦ (u j : ℝ)))⁻¹ * f (fun j ↦ (A i j : ℝ))
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (hf _ (PointedCone.subset_hull (Set.mem_range_self i)))

/-- A finite integral cone either contains a positive integer multiple of the
negative normalizing vector, or admits a linear functional which is
nonnegative on the generators and takes value one on that vector. -/
theorem exists_normalized_nonneg_linear_of_no_nat_certificate
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) :=
  exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed A u
    (isClosed_pointedCone_hull_range _) hno

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_Catalyst
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Catalysts from additive completion certificates

Equality in the Grothendieck additive group means equality after adding a
common element of the original semiring. This gives catalytic inequalities
without assuming additive cancellation.
-/

namespace MatrixMultiplication.AuxiliarySeparation

open Algebra

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- A negative-unit certificate in the additive completion gives a catalytic
inequality in the original semiring, even when its addition is not cancellative. -/
theorem exists_catalyst_of_completion_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (m k : ℕ) (d X Y s : S) (hXY : X ≤ Y)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      GrothendieckAddGroup.of Y - GrothendieckAddGroup.of X +
        GrothendieckAddGroup.of (d * s) - k • GrothendieckAddGroup.of s) :
    ∃ D : S, D + (m : S) + d * s ≤ D + (k : S) * s := by
  let η : S →+ GrothendieckAddGroup S := GrothendieckAddGroup.of
  have hm : η (m : S) = m • η 1 := by
    rw [← nsmul_one m, map_nsmul]
  have hk : η ((k : S) * s) = k • η s := by
    rw [← nsmul_eq_mul, map_nsmul]
  have heq' : η ((m : S) + Y + d * s) = η (X + (k : S) * s) := by
    simp only [map_add, hm, hk]
    change -(m : ℤ) • η 1 = η Y - η X + η (d * s) - k • η s at heq
    simp only [neg_zsmul, natCast_zsmul] at heq
    calc
      m • η 1 + η Y + η (d * s) =
          m • η 1 + (η Y - η X + η (d * s) - k • η s) + η X + k • η s := by abel
      _ = m • η 1 + -(m • η 1) + η X + k • η s := by rw [← heq]
      _ = η X + k • η s := by abel
  obtain ⟨C, hC⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).exists_of_eq heq'
  refine ⟨(C : S) + Y, ?_⟩
  calc
    ((C : S) + Y) + (m : S) + d * s = (C : S) + ((m : S) + Y + d * s) := by ac_rfl
    _ = (C : S) + (X + (k : S) * s) := hC
    _ ≤ (C : S) + (Y + (k : S) * s) :=
      hadd _ _ _ _ le_rfl (hadd _ _ _ _ hXY le_rfl)
    _ = ((C : S) + Y) + (k : S) * s := by ac_rfl

/-- A finite nonnegative integral combination of completion relations gives
one catalytic inequality. The catalyst absorbs the aggregate of the ordered
relations, and the resulting test element is the same combination of the
original test elements. -/
theorem exists_catalyst_of_completion_sum_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    {I : Type*} [Fintype I] (m k : ℕ) (d : S)
    (n : I → ℕ) (X Y Z : I → S) (hXY : ∀ i, X i ≤ Y i)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      ∑ i, n i • (GrothendieckAddGroup.of (Y i) - GrothendieckAddGroup.of (X i) +
        GrothendieckAddGroup.of (d * Z i) - k • GrothendieckAddGroup.of (Z i))) :
    ∃ D : S, D + (m : S) + d * (∑ i, n i • Z i) ≤
      D + (k : S) * (∑ i, n i • Z i) := by
  classical
  have hnsmul (a b : S) (hab : a ≤ b) (l : ℕ) : l • a ≤ l • b := by
    induction l with
    | zero => simp
    | succ l ih => simpa only [succ_nsmul] using hadd _ _ _ _ ih hab
  have hsum (t : Finset I) : ∑ i ∈ t, n i • X i ≤ ∑ i ∈ t, n i • Y i := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simpa only [Finset.sum_insert hi] using
        hadd _ _ _ _ (hnsmul (X i) (Y i) (hXY i) (n i)) ih
  apply exists_catalyst_of_completion_eq hadd m k d
    (∑ i, n i • X i) (∑ i, n i • Y i) (∑ i, n i • Z i) (hsum Finset.univ)
  convert heq using 1
  all_goals try with_reducible_and_instances rfl
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    map_sum, map_nsmul, Finset.mul_sum, mul_smul_comm, ← smul_comm k]
  rw [Finset.smul_sum]

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_Coordinates
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Extending a finite coordinate functional

A linear functional on a finite coordinate set determines a state on the
whole index type by evaluating coordinate indicators. Its value on any
finitely supported integral vector depends only on those finite coordinates.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

/-- Evaluating a finitely supported integral vector against the extended
state agrees with restricting its coordinates and applying the functional. -/
theorem linearCombination_finiteCoordinateState {S : Type*}
    (H : Finset S) (L : (H → ℝ) →ₗ[ℝ] ℝ) (v : S →₀ ℤ) :
    Finsupp.linearCombination ℤ (finiteCoordinateState H L) v =
      L (fun j : H ↦ (v j : ℝ)) := by
  classical
  induction v using Finsupp.induction with
  | zero =>
    simp only [map_zero, Finsupp.zero_apply, Int.cast_zero]
    exact (L.map_zero).symm
  | single_add x n v _ _ ih =>
    rw [map_add, Finsupp.linearCombination_single, ih]
    have hsingle :
        (fun j : H ↦ ((Finsupp.single x n : S →₀ ℤ) j : ℝ)) =
          n • (fun j : H ↦ if (j : S) = x then (1 : ℝ) else 0) := by
      funext j
      by_cases hj : (j : S) = x
      · simp [hj]
      · simp [hj]
    have hadd :
        (fun j : H ↦ ((Finsupp.single x n + v) j : ℝ)) =
          (fun j : H ↦ ((Finsupp.single x n : S →₀ ℤ) j : ℝ)) +
            (fun j : H ↦ (v j : ℝ)) := by
      funext j
      simp
    rw [hadd, map_add, hsingle, map_zsmul]
    rfl

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_StateObstruction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!+# Finite obstructions to normalized additive states

The state equations are homogeneous integer inequalities, except for the
normalization at the unit. Their finite certificates are interpreted in the
additive group completion, preserving catalysts in the original semiring.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

omit [CommSemiring S] [Preorder S] in
theorem statePairing_apply (f : S → ℝ) (v : S →₀ ℤ) :
    statePairing f v = ∑ x ∈ v.support, (v x : ℝ) * f x := by
  simp [statePairing, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]

omit [CommSemiring S] [Preorder S] in
theorem continuous_statePairing (v : S →₀ ℤ) :
    Continuous (fun f : S → ℝ ↦ statePairing f v) := by
  simp only [statePairing_apply]
  exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)

theorem normalizedStates_iff_stateConstraint (R : S → ℕ) (d : S) (k : ℕ)
    (f : S → ℝ) :
    f ∈ normalizedStates (fun x ↦ (R x : ℝ)) d k ↔
      f 1 = 1 ∧ ∀ c : StateConstraint S, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  constructor
  · intro hf
    refine ⟨hf.2.1, ?_⟩
    intro c
    cases c with
    | lower x => simpa [stateConstraintVector] using (hf.1 x).1
    | upper x =>
      simp only [stateConstraintVector, map_sub, statePairing_single, Int.cast_natCast,
        Int.cast_one, one_mul, hf.2.1, mul_one, sub_nonneg]
      exact (hf.1 x).2
    | addPos x y => simp [stateConstraintVector, hf.2.2.1]
    | addNeg x y => simp [stateConstraintVector, hf.2.2.1]
    | order x y h => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.1 x y h
    | detector x => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.2 x
  · rintro ⟨hn, hc⟩
    refine ⟨?_, hn, ?_, ?_, ?_⟩
    · intro x
      constructor
      · simpa [stateConstraintVector] using hc (.lower x)
      · simpa [stateConstraintVector, hn, sub_nonneg] using hc (.upper x)
    · intro x y
      have hp := hc (.addPos x y)
      have hm := hc (.addNeg x y)
      simp [stateConstraintVector] at hp hm
      linarith
    · intro x y hxy
      simpa [stateConstraintVector, sub_nonneg] using hc (.order x y hxy)
    · intro x
      simpa [stateConstraintVector, sub_nonneg] using hc (.detector x)

theorem stateConstraintLower_le_upper (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (c : StateConstraint S) :
    stateConstraintLower c ≤ stateConstraintUpper R c := by
  cases c with
  | lower x => exact hzero x
  | upper x => exact hbound x
  | order _ _ h => exact h
  | addPos _ _ => exact le_rfl
  | addNeg _ _ => exact le_rfl
  | detector _ => exact le_rfl

/-- Interpreting a constraint in the group completion separates its ordinary
order difference from its detector difference. -/
theorem stateConstraintVector_completion (R : S → ℕ) (d : S) (k : ℕ)
    (c : StateConstraint S) :
    Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))
        (stateConstraintVector R d k c) =
      Algebra.GrothendieckAddGroup.of (stateConstraintUpper R c) -
        Algebra.GrothendieckAddGroup.of (stateConstraintLower c) +
      Algebra.GrothendieckAddGroup.of (d * stateConstraintDetector c) -
        k • Algebra.GrothendieckAddGroup.of (stateConstraintDetector c) := by
  classical
  have hcast (n : ℕ) : Algebra.GrothendieckAddGroup.of (n : S) =
      n • Algebra.GrothendieckAddGroup.of (1 : S) := by
    rw [← nsmul_one, map_nsmul]
  cases c <;>
    simp [stateConstraintVector, stateConstraintLower, stateConstraintUpper,
      stateConstraintDetector, hcast, Nat.cast_smul_eq_nsmul, map_add] <;> abel

/-- In the absence of a catalytic obstruction, no positive multiple of the
negative unit is a natural combination of state-constraint vectors. -/
theorem no_stateConstraint_certificate (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) :
    ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∑ i, n i • stateConstraintVector R d k (cs i) =
        -(m : ℤ) • Finsupp.single (1 : S) (1 : ℤ) := by
  classical
  rintro ⟨m, hm, n, hn⟩
  have heq := congrArg
    (Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))) hn
  simp only [map_sum, map_nsmul, map_smul, Finsupp.linearCombination_single,
    one_smul, stateConstraintVector_completion] at heq
  obtain ⟨D, hD⟩ := exists_catalyst_of_completion_sum_eq hadd m k d n
    (fun i ↦ stateConstraintLower (cs i)) (fun i ↦ stateConstraintUpper R (cs i))
    (fun i ↦ stateConstraintDetector (cs i))
    (fun i ↦ stateConstraintLower_le_upper R hzero hbound (cs i)) heq.symm
  exact hno D _ m hm hD

/-- Every finite family of constraints supported on `H` has a normalized
solution that vanishes outside `H`, provided no positive catalyst exists. -/
theorem finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) (H : Finset S) (hOne : (1 : S) ∈ H)
    (hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H) :
    ∃ f : S → ℝ, f 1 = 1 ∧
      (∀ i, 0 ≤ statePairing f (stateConstraintVector R d k (cs i))) ∧
      ∀ x ∉ H, f x = 0 := by
  classical
  let A : I → H → ℤ := fun i j ↦ stateConstraintVector R d k (cs i) j
  let u : H → ℤ := fun j ↦ (Finsupp.single (1 : S) (1 : ℤ)) j
  have hcert : ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∀ j, ∑ i, (n i : ℤ) * A i j = -(m : ℤ) * u j := by
    rintro ⟨m, hm, n, hn⟩
    apply no_stateConstraint_certificate R d k hzero hbound hadd hno cs
    refine ⟨m, hm, n, ?_⟩
    ext x
    by_cases hx : x ∈ H
    · have heq := hn ⟨x, hx⟩
      by_cases hx1 : (1 : S) = x <;>
        simpa [A, u, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.smul_apply, nsmul_eq_mul, zsmul_eq_mul, Finsupp.single_apply, hx1] using heq
    · have hz : ∀ i, stateConstraintVector R d k (cs i) x = 0 := by
        intro i
        apply Finsupp.notMem_support_iff.mp
        exact fun h ↦ hx (hH i h)
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        hz, smul_zero, Finset.sum_const_zero]
      have hx1 : x ≠ 1 := by
        rintro rfl
        exact hx hOne
      simp [hx1]
  obtain ⟨L, hLu, hLA⟩ :=
    exists_normalized_nonneg_linear_of_no_nat_certificate A u hcert
  let f := finiteCoordinateState H L
  refine ⟨f, ?_, ?_, ?_⟩
  · have heq := linearCombination_finiteCoordinateState H L
      (Finsupp.single (1 : S) (1 : ℤ))
    simpa [f, u] using heq.trans hLu
  · intro i
    simpa only [statePairing, f, linearCombination_finiteCoordinateState, A] using hLA i
  · intro x hx
    exact finiteCoordinateState_eq_zero_of_not_mem H L hx

/-- A finite collection of state constraints can be solved while keeping all
coordinates in their rank intervals. -/
theorem bounded_finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    (F : Finset (StateConstraint S)) :
    ∃ f : S → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ R x) ∧ f 1 = 1 ∧
      ∀ c ∈ F, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  let H : Finset S := insert 1 (F.biUnion fun c ↦ (stateConstraintVector R d k c).support)
  have hOne : (1 : S) ∈ H := Finset.mem_insert_self _ _
  let cs : F ⊕ (Bool × H) → StateConstraint S
    | .inl c => c
    | .inr (false, x) => .lower x
    | .inr (true, x) => .upper x
  have hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H := by
    intro i a ha
    cases i with
    | inl c =>
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨c, c.property, ha⟩)
    | inr i =>
      rcases i with ⟨tag, x⟩
      by_contra hnot
      have ha1 : a ≠ 1 := by
        rintro rfl
        exact hnot hOne
      have hax : a ≠ (x : S) := by
        rintro rfl
        exact hnot x.property
      have ha0 := Finsupp.mem_support_iff.mp ha
      cases tag <;>
        simp [cs, stateConstraintVector, ha1, hax] at ha0
  obtain ⟨f, hf1, hfc, hfzero⟩ :=
    finite_stateConstraint_solution R d k hzero hbound hadd hno cs H hOne hH
  refine ⟨f, ?_, hf1, ?_⟩
  · intro x
    by_cases hx : x ∈ H
    · have hlo := hfc (.inr (false, ⟨x, hx⟩))
      have hhi := hfc (.inr (true, ⟨x, hx⟩))
      constructor
      · simpa [cs, stateConstraintVector] using hlo
      · simpa [cs, stateConstraintVector, hf1, sub_nonneg] using hhi
    · rw [hfzero x hx]
      exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro c hc
    exact hfc (.inl ⟨c, hc⟩)

/-- Absence of positive scalar-gain catalysts guarantees the existence of a
normalized additive monotone state satisfying the detector inequality. -/
theorem normalizedStates_nonempty_of_no_catalyst (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s) :
    (normalizedStates (fun x ↦ (R x : ℝ)) d k).Nonempty := by
  let B : Set (S → ℝ) := {f | ∀ x, 0 ≤ f x ∧ f x ≤ R x}
  let K : Set (S → ℝ) := B ∩ {f | f 1 = 1}
  let t : StateConstraint S → Set (S → ℝ) :=
    fun c ↦ {f | 0 ≤ statePairing f (stateConstraintVector R d k c)}
  have hBcompact : IsCompact B :=
    isCompact_pi_infinite (fun x ↦ isCompact_Icc (a := (0 : ℝ)) (b := (R x : ℝ)))
  have hKcompact : IsCompact K :=
    hBcompact.inter_right (isClosed_eq (continuous_apply 1) continuous_const)
  have htclosed : ∀ c, IsClosed (t c) := fun c ↦
    isClosed_le continuous_const (continuous_statePairing (stateConstraintVector R d k c))
  have hfinite : ∀ F : Finset (StateConstraint S), (K ∩ ⋂ c ∈ F, t c).Nonempty := by
    intro F
    obtain ⟨f, hfb, hf1, hfc⟩ :=
      bounded_finite_stateConstraint_solution R d k hzero hbound hadd hno F
    refine ⟨f, ⟨hfb, hf1⟩, ?_⟩
    simp only [Set.mem_iInter]
    exact hfc
  obtain ⟨f, hfK, hft⟩ := hKcompact.inter_iInter_nonempty t htclosed hfinite
  refine ⟨f, (normalizedStates_iff_stateConstraint R d k f).mpr ?_⟩
  exact ⟨hfK.2, fun c ↦ Set.mem_iInter.mp hft c⟩

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ComparisonStates
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A spectral point from absence of additive compression

We apply the compact state-space construction with a zero detector. The
resulting multiplicative state takes nonnegative real values, so it defines a
point of the normalized spectrum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.AuxiliarySeparation

/-- A bounded Strassen preorder which cannot absorb a positive scalar into an
additive catalyst admits a normalized monotone semiring homomorphism. -/
theorem spectralPoint_of_no_compression {S : Type*} [CommSemiring S] [Preorder S]
    (R : S → ℕ) (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hmul : ∀ z a b : S, a ≤ b → z * a ≤ z * b)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hno : ∀ (D : S) (m : ℕ), 0 < m → ¬ D + (m : S) ≤ D) :
    (normalizedSpectrum ((· ≤ ·) : S → S → Prop)).Nonempty := by
  have hstates := normalizedStates_nonempty_of_no_catalyst R 0 0 hzero hbound hadd
    (fun D s m hm => by simpa only [Nat.cast_zero, zero_mul, add_zero] using hno D m hm)
  have hdom (z x : S) : z * x ≤ (R x : S) * z :=
    (hmul z _ _ (hbound x)).trans_eq (mul_comm _ _)
  obtain ⟨f, hf, hfbound, _⟩ :=
    exists_monotone_semiringHom_of_normalizedStates R 0 0 hunit hmul hdom (by simpa only [Nat.cast_zero] using hstates)
  refine ⟨fun x => ⟨f x, (hfbound x).1⟩, ?_⟩
  exact ⟨Subtype.ext (map_zero f), Subtype.ext (map_one f),
    fun x y => Subtype.ext (map_add f x y), fun x y => Subtype.ext (map_mul f x y),
    fun _ _ h => hf h⟩

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_ComparisonBound
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding one tensor by copies of a nonzero tensor

A finite upper bound for tensor rank and a restriction to the unit from any
nonzero tensor give Strassen's boundedness condition for the restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I]

instance instIsOrderedAddMonoidTensorClass [CommSemiring K] : IsOrderedAddMonoid (TensorClass.{v} I K) where
  add_le_add_left _ _ h _ := add_mono h le_rfl

instance instIsOrderedMonoidTensorClass [CommSemiring K] : IsOrderedMonoid (TensorClass.{v} I K) where
  mul_le_mul_left _ _ h _ := mul_mono h le_rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GroundFieldComparison
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Strict spectral comparison over every field

Adjoin the comparison `y ≤ x` to the restriction order. A normalized spectral
point for the enlarged order would contradict the strict price gap. The state
existence theorem therefore supplies a compression in that order, which pays
for the tensor powers in the original order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal

/-- Strict separation by all spectral points forces one uniform comparison for
all positive powers. Boundedness by naturals and the unit lower bound on
nonzero elements are the rank hypotheses in Strassen's restriction semiring. -/
theorem powerComparison_of_spectral_lt {S : Type*} [CommSemiring S] [Preorder S]
    [IsOrderedAddMonoid S] [IsOrderedMonoid S] (hzero : ∀ z : S, 0 ≤ z)
    (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S)) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {x y : S} (hy : y ≠ 0)
    (hgap : ∀ f : normalizedSpectrum ((· ≤ ·) : S → S → Prop), f.val x < f.val y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  classical
  by_contra hnone
  let R (a : S) : ℕ := (hbound a).choose
  have hno (D : S) (m : ℕ) (hm : 0 < m) : ¬ TradeLE x y (D + m) D :=
    fun h => hnone (powerComparison_of_tradeCompression hzero hbound (hunit y hy) hm h)
  obtain ⟨f, hf⟩ := @spectralPoint_of_no_compression S _ (tradePreorder x y) R
    (fun a => TradeLE.of_le (hzero a)) (fun a => TradeLE.of_le (hbound a).choose_spec)
    (fun _ _ _ _ h g => TradeLE.add h g) (fun z _ _ h => TradeLE.mul_left z h)
    (fun z hz => TradeLE.of_le (hunit z hz)) hno
  have point : f ∈ normalizedSpectrum ((· ≤ ·) : S → S → Prop) :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun a b h => hf.2.2.2.2 a b (TradeLE.of_le h)⟩
  exact (hgap ⟨f, point⟩).not_ge (hf.2.2.2.2 y x (TradeLE.reversed x y))

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [Field K]

/-- Strict comparison in Proposition 2.1, for local linear restriction of
actual finite tensors, over the given ground field. -/
theorem strictSpectralComparison : StrictSpectralComparison.{v} I K :=
  fun _ _ _ hy hgap => powerComparison_of_spectral_lt zero_le_tensor exists_le_natCast
    (fun _ => one_le_of_ne_zero) hy hgap

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectrumComparisonExtension
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting strict spectral comparisons along a semiring homomorphism -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

/-- Strict comparison by all spectral points of the target implies weak comparison by
every normalized source point monotone for the induced preorder, provided the target
admits comparison of positive powers up to a fixed natural multiple. -/
theorem le_of_strict_restricted_spectral_comparison
    {S T : Type*} [CommSemiring S] [CommSemiring T] [Preorder T]
    (i : S →+* T) (f : S →+* ℝ≥0)
    (hmono : ∀ x y, i x ≤ i y → f x ≤ f y)
    (hcompare : ∀ (x y : T), x ≠ 0 → y ≠ 0 →
      (∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val x < g.val y) →
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n)
    (x y : S)
    (gap : ∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val (i x) < g.val (i y)) :
    f x ≤ f y := by
  have hne (z : S) : i (z + 1) ≠ 0 := by
    intro hz
    have hle := hmono (z + 1) 0 (by simp [hz])
    simp at hle
  obtain ⟨C, _, hC⟩ := hcompare (i (x + 1)) (i (y + 1)) (hne x) (hne y) (by
    intro g
    simp only [map_add, map_one, g.2.2.2.1]
    exact add_lt_add_left (gap g) _)
  have hle : f (x + 1) ≤ f (y + 1) := by
    apply nnreal_le_of_pow_le_polynomial_mul_pow C
    intro m hm
    have hp := hmono ((x + 1) ^ m) (C • (y + 1) ^ m) (by simpa using hC m hm)
    simp only [map_pow, nsmul_eq_mul, map_mul, map_natCast] at hp
    apply hp.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hnat : C ≤ (m + 1) ^ C :=
      (Nat.lt_two_pow_self (n := C)).le.trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hnat
  simpa using hle

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectrumPolynomialSeparation
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Combining finitely many spectral inequalities

Clearing denominators gives a common right-hand side in a finite family of
comparisons. Taking powers and summing then turns the family into one strict
comparison, with the opposite inequality at every point of the given set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Topology
open Filter

section

/-- Suppose one point satisfies every strict comparison in a finite family,
while each member of a set of points reverses at least one. If the right-hand
sides are positive there, two semiring elements separate the point from the set. -/
theorem exists_separating_pair_of_finite {S J : Type*} [CommSemiring S] [Fintype J]
    (A B : J → S) (f : S →+* ℝ≥0) (G : Set (S →+* ℝ≥0))
    (hf : ∀ j, f (A j) < f (B j))
    (hpos : ∀ g ∈ G, ∀ j, 0 < g (B j))
    (hG : ∀ g ∈ G, ∃ j, g (B j) < g (A j)) :
    ∃ X Y : S, f X < f Y ∧ ∀ g ∈ G, g Y < g X := by
  classical
  let D := ∏ j, B j
  let C (j : J) := A j * ∏ i ∈ Finset.univ.erase j, B i
  have hD (j : J) : D = B j * ∏ i ∈ Finset.univ.erase j, B i :=
    (Finset.mul_prod_erase _ B (Finset.mem_univ j)).symm
  have hB (j : J) : 0 < f (B j) := zero_le.trans_lt (hf j)
  have hd : 0 < f D := by
    simp only [D, map_prod]
    exact Finset.prod_pos fun j _ ↦ hB j
  have hc (j : J) : f (C j) < f D := by
    rw [hD j]
    simp only [C, map_mul, map_prod]
    exact mul_lt_mul_of_pos_right (hf j) (Finset.prod_pos fun i _ ↦ hB i)
  have hlim : Tendsto (fun n : ℕ ↦ ∑ j, (f (C j) / f D) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one hd).mpr (hc j))
  obtain ⟨n, hsum, hn⟩ := ((hlim.eventually_lt_const zero_lt_one).and
    (eventually_gt_atTop 0)).exists
  refine ⟨∑ j, (C j) ^ n, D ^ n, ?_, ?_⟩
  · simp only [map_sum, map_pow]
    apply (div_lt_one (pow_pos hd n)).mp
    simpa only [div_eq_mul_inv, mul_pow, inv_pow, Finset.sum_mul] using hsum
  · intro g hg
    obtain ⟨j, hj⟩ := hG g hg
    have hj' : g D < g (C j) := by
      rw [hD j]
      simp only [C, map_mul, map_prod]
      exact mul_lt_mul_of_pos_right hj (Finset.prod_pos fun i _ ↦ hpos g hg i)
    simp only [map_sum, map_pow]
    exact (pow_lt_pow_left₀ hj' zero_le hn.ne').trans_le
      (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ g (C i) ^ n) (Finset.mem_univ j))

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectrumSeparation
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separating distinct semiring evaluations

A rational threshold between the two values of a separating tensor can be
expressed using natural-number constants in the semiring. Adding one to
each side makes both tensors strictly positive at every normalized point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal
section

private theorem exists_nat_threshold {x y : ℝ≥0} (h : x < y) :
    ∃ n m : ℕ, x * n < m ∧ (m : ℝ≥0) < y * n := by
  have hxy : (x : ℝ) < (y : ℝ) := h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((y : ℝ) - x))
  have hgap := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hn
  let m := ⌊(x : ℝ) * n⌋₊ + 1
  have hl : (x : ℝ) * n < m := by
    simpa [m] using Nat.lt_floor_add_one ((x : ℝ) * n)
  have hr : (m : ℝ) < (y : ℝ) * n := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ (x : ℝ) * n by positivity), hgap]
  exact ⟨n, m, by exact_mod_cast hl, by exact_mod_cast hr⟩

private theorem opposing_of_lt {S : Type*} [Semiring S] (f g : S →+* ℝ≥0)
    {x : S} (h : f x < g x) :
    ∃ B C : S, f B < f C ∧ g C < g B ∧ ∀ e : S →+* ℝ≥0, 0 < e B ∧ 0 < e C := by
  obtain ⟨n, m, hf, hg⟩ := exists_nat_threshold h
  refine ⟨x * n + 1, (m : S) + 1, ?_, ?_, ?_⟩
  · simpa using hf
  · simpa using hg
  · intro e
    simp only [map_add, map_mul, map_natCast, map_one]
    exact ⟨by positivity, by positivity⟩

/-- Two different normalized semiring homomorphisms order some pair of
tensors oppositely, with both evaluations positive everywhere. -/
theorem exists_opposing_evaluations {S : Type*} [Semiring S] (f g : S →+* ℝ≥0)
    (hne : f ≠ g) :
    ∃ B C : S, f B < f C ∧ g C < g B ∧ ∀ e : S →+* ℝ≥0, 0 < e B ∧ 0 < e C := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! hall
    exact hne (RingHom.ext hall)
  rcases lt_or_gt_of_ne hx with hf | hg
  · exact opposing_of_lt f g hf
  · obtain ⟨B, C, h₁, h₂, hp⟩ := opposing_of_lt g f hg
    exact ⟨C, B, h₂, h₁, fun e => (hp e).symm⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorDiagonalCopies
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums of restrictions of a fixed tensor -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe v
variable {I K : Type*} [Fintype I] [CommSemiring K]

/-- A sum of local restrictions of a fixed tensor is a restriction of its product
with the common-label diagonal on the summand indices. -/
theorem restricts_diagonal_mul_of_coefficients {α : Type v} [Fintype α] {X Y : Raw.{v} I K}
    (h : ∃ M : ∀ (_ : α) i, X.Leg i → Y.Leg i → K, ∀ x,
      X.coeff x = ∑ a, ∑ y, Y.coeff y * ∏ i, M a i (x i) (y i)) :
    X.Restricts ((diagonal I K α).mul Y) := by
  classical
  obtain ⟨M, hM⟩ := h
  refine ⟨fun i x y => M y.1 i x y.2, fun x => ?_⟩
  rw [hM x]
  symm
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => α) Y.Leg
  calc
    _ = ∑ p : (I → α) × (∀ i, Y.Leg i),
        (diagonal I K α).coeff p.1 * Y.coeff p.2 * ∏ i, M (p.1 i) i (x i) (p.2 i) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [diagonal, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, y]; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
      exact Finset.sum_comm

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorFiniteDescent
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Descending tensor restriction along finite scalar extensions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
open scoped Classical
variable {I K L : Type*} [Fintype I] [Field K] [Field L] [Algebra K L]

/-- Expand a product of extension-field matrix entries in a fixed ground-field
basis and project its output back to the ground field. -/
private theorem retract_prod {D : Type*} [Fintype D] (b : Module.Basis D K L)
    (P : L →ₗ[K] K) (m : I → L) :
    P (∏ i, m i) = ∑ j : I → D, P (∏ i, b (j i)) * ∏ i, b.repr (m i) (j i) := by
  classical
  have hm (i : I) : m i = ∑ j, algebraMap K L (b.repr (m i) j) * b j := by
    simpa only [Algebra.smul_def] using (b.sum_repr (m i)).symm
  conv_lhs => arg 2; arg 2; ext i; rw [hm i]
  rw [Fintype.prod_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib, ← map_prod, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Multiplying by a ground scalar before retraction multiplies the output by
the same scalar. -/
private theorem retract_mul (P : L →ₗ[K] K) (a : K) (b : L) :
    P (algebraMap K L a * b) = a * P b := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- A restriction over a degree-`d` extension expands in a basis into at
most `d ^ card I` restrictions over the ground field. -/
private theorem descend_coefficients [Nonempty I] [FiniteDimensional K L]
    {X Y : Raw.{v} I K}
    (h : (X.mapScalars (algebraMap K L)).Restricts (Y.mapScalars (algebraMap K L))) :
    let D := Fin (Module.finrank K L)
    ∃ M : ∀ (_ : I → D) i, X.Leg i → Y.Leg i → K, ∀ x, X.coeff x =
      ∑ j : I → D, ∑ y, Y.coeff y * ∏ i, M j i (x i) (y i) := by
  classical
  let D := Fin (Module.finrank K L)
  let b := Module.finBasis K L
  obtain ⟨P, hP⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective K L))
  obtain ⟨N, hN⟩ := h
  let t := Classical.arbitrary I
  let M (j : I → D) (i : I) (x : X.Leg i) (y : Y.Leg i) :=
    (if t = i then P (∏ k, b (j k)) else 1) * b.repr (N i x y) (j i)
  refine ⟨M, fun x => ?_⟩
  have hx := LinearMap.congr_fun hP (X.coeff x)
  change P (algebraMap K L (X.coeff x)) = X.coeff x at hx
  have heq := hN x
  change algebraMap K L (X.coeff x) =
    ∑ y, algebraMap K L (Y.coeff y) * ∏ i, N i (x i) (y i) at heq
  rw [← hx, heq, map_sum]
  have hterm (y : ∀ i, Y.Leg i) := retract_prod b P (fun i => N i (x i) (y i))
  simp_rw [retract_mul, hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y _
  simp only [M, Finset.prod_mul_distrib, Fintype.prod_ite_eq]

/-- A restriction after a finite field extension descends at a uniform
cost of at most the extension degree to the number of sites. -/
theorem le_nat_mul_of_finite_baseChange [Nonempty I] [FiniteDimensional K L]
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    X ≤ ((Module.finrank K L ^ Fintype.card I : ℕ) : TensorClass.{v} I K) * Y := by
  classical
  induction X using Quotient.inductionOn with | _ X
  induction Y using Quotient.inductionOn with | _ Y
  change (X.mapScalars (algebraMap K L)).Restricts (Y.mapScalars (algebraMap K L)) at h
  obtain ⟨M, hM⟩ := descend_coefficients h
  let W := I → Fin (Module.finrank K L)
  let A := ULift.{v} (Fin (Fintype.card W))
  let e : A ≃ W := Equiv.ulift.trans (Fintype.equivFin W).symm
  have hc : X.Restricts ((Raw.diagonal I K A).mul Y) := by
    apply Raw.restricts_diagonal_mul_of_coefficients
    refine ⟨fun a => M (e a), fun x => ?_⟩
    rw [hM]
    exact (e.sum_comp _).symm
  change ofRaw X ≤ _ * ofRaw Y
  simpa only [ofRaw_mul, ofRaw_diagonal_eq_natCast, A, W, Fintype.card_ulift,
    Fintype.card_fin, Fintype.card_fun] using ofRaw_le_iff.mpr hc

/-- Every ground spectral point respects restrictions between ground tensors
established over a finite extension. The degree cost is independent of the
power, and therefore disappears after taking roots. -/
theorem spectral_le_of_finite_baseChange [Nonempty I] [FiniteDimensional K L]
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    φ.val X ≤ φ.val Y := by
  let ψ := normalizedSpectrum.toRingHom φ
  let C := Module.finrank K L ^ Fintype.card I
  have hpow (n : ℕ) : mapScalars (algebraMap K L) (X ^ n) ≤ mapScalars (algebraMap K L) (Y ^ n) := by
    simp only [map_pow]
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ] using mul_mono ih h
  apply nnreal_le_of_pow_le_polynomial_mul_pow C
  intro n hn
  have hh : ψ (X ^ n) ≤ ψ ((C : TensorClass.{v} I K) * Y ^ n) :=
    φ.property.2.2.2.2 _ _ (le_nat_mul_of_finite_baseChange (hpow n))
  rw [map_mul, map_pow, map_pow, map_natCast] at hh
  have hC : C ≤ (n + 1) ^ C :=
    C.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_AbsoluteTensorRank
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic rank over all fields of a characteristic

The polynomial equations expressing a decomposition over any field extension
have a solution over the algebraic closure. Combining this specialization
with finite-extension descent gives scalar invariance without an algebraicity
hypothesis, hence characteristic invariance for matrix multiplication tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable (K : Type*) [Field K] [Algebra F K] [IsAlgClosed K]

/-- Specialize a finite tuple to an algebraically closed field while preserving
all polynomial equalities over its ground field. -/
theorem exists_specialization {V : Type*} [Finite V] (a : V → E) :
    ∃ b : V → K, ∀ p : MvPolynomial V F, MvPolynomial.aeval a p = 0 →
      MvPolynomial.aeval b p = 0 := by
  let I := MvPolynomial.vanishingIdeal F {a}
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I (Ideal.IsPrime.ne_top (inferInstance : I.IsPrime))
  obtain ⟨b, hb⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hJ
  refine ⟨b, fun p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff b p).mp ?_⟩
  rw [← hb]
  exact hIJ ((MvPolynomial.mem_vanishingIdeal_singleton_iff a p).mpr hp)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorRestrictionSpecialize
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite fields of definition of tensor restrictions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators

namespace SiteTensor.Raw

universe v
variable {I F L : Type*} [Fintype I] [Field F] [Field L] [Algebra F L]

/-- The matrices witnessing a tensor restriction over a field extension can be
chosen over a finite extension inside the algebraic closure of the ground field. -/
theorem exists_finite_restriction_of_mapScalars {X Y : Raw.{v} I F}
    (h : (X.mapScalars (algebraMap F L)).Restricts (Y.mapScalars (algebraMap F L))) :
    ∃ S : IntermediateField F (AlgebraicClosure F), FiniteDimensional F S ∧
      (X.mapScalars (algebraMap F S)).Restricts (Y.mapScalars (algebraMap F S)) := by
  classical
  obtain ⟨M, hM⟩ := h
  let V := Σ i, X.Leg i × Y.Leg i
  let a : V → L := fun ⟨i, x, y⟩ => M i x y
  obtain ⟨b, hb⟩ := exists_specialization (F := F) (AlgebraicClosure F) a
  let S := IntermediateField.adjoin F (Set.range b)
  refine ⟨S, IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral), ?_⟩
  let B (v : V) : S := ⟨b v, IntermediateField.subset_adjoin F _ ⟨v, rfl⟩⟩
  refine ⟨fun i x y => B ⟨i, x, y⟩, fun x => ?_⟩
  let p : MvPolynomial V F := MvPolynomial.C (X.coeff x) -
    ∑ y, MvPolynomial.C (Y.coeff y) * ∏ i, MvPolynomial.X ⟨i, x i, y i⟩
  have hp : MvPolynomial.aeval a p = 0 := by
    simp [p, a, sub_eq_zero]
    exact hM x
  apply Subtype.ext
  have hx := hb p hp
  simp [p, sub_eq_zero] at hx
  simp [B, Raw.mapScalars]
  exact hx

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorRestrictionDescent
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral comparisons of ground tensors after any scalar extension -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

universe v
variable {I K L : Type*} [Fintype I] [Nonempty I] [Field K] [Field L] [Algebra K L]

/-- Every ground spectral point is monotone for comparisons of ground tensors
proved over any extension field. The finitely many defining equations specialize
to an algebraic closure and then descend, up to a fixed factor, to the ground
field on all powers. -/
theorem spectral_le_of_baseChange
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    φ.val X ≤ φ.val Y := by
  induction X using Quotient.inductionOn with | _ X
  induction Y using Quotient.inductionOn with | _ Y
  obtain ⟨S, hS, hxy⟩ := Raw.exists_finite_restriction_of_mapScalars (X := X) (Y := Y) h
  exact spectral_le_of_finite_baseChange (L := S) φ hxy

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectrumExtension
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending spectral evaluations

A point missing from a compact family of semiring homomorphisms can be
separated from that family by finitely many strict comparisons. Their
amplified sum contradicts strict comparison in the target semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal
open Set

section

private theorem exists_finite_opposition {S E : Type*} [Semiring S]
    [TopologicalSpace E] [CompactSpace E] (f : S →+* ℝ≥0) (g : E → S →+* ℝ≥0)
    (hcont : ∀ s, Continuous (fun e ↦ g e s))
    (hne : ∀ e, f ≠ g e) :
    ∃ (J : Finset E) (A B : J → S), (∀ j, f (A j) < f (B j)) ∧
      (∀ e j, 0 < g e (B j)) ∧ ∀ e, ∃ j, g e (B j) < g e (A j) := by
  classical
  choose a b hf hg hpos using fun e ↦ exists_opposing_evaluations f (g e) (hne e)
  let U (e : E) := {q : E | g q (b e) < g q (a e)}
  have hopen (e : E) : IsOpen (U e) := isOpen_lt (hcont _) (hcont _)
  have hcover : (univ : Set E) ⊆ ⋃ e, U e :=
    fun e _ ↦ mem_iUnion.mpr ⟨e, hg e⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨J, fun j ↦ a j.val, fun j ↦ b j.val, fun j ↦ hf j.val,
    fun e j ↦ (hpos j.val (g e)).2, ?_⟩
  intro e
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ (mem_univ e))
  obtain ⟨hj, he⟩ := mem_iUnion.mp hj
  exact ⟨⟨j, hj⟩, he⟩

/-- A normalized source homomorphism which respects every order comparison
of its images extends provided the target spectrum is compact and gives
strict comparison of positive powers. -/
theorem exists_spectrum_extension {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Preorder T] (i : S →+* T) (f : S →+* ℝ≥0)
    (hmono : ∀ x y, i x ≤ i y → f x ≤ f y)
    (hcompact : IsCompact (normalizedSpectrum ((· ≤ ·) : T → T → Prop)))
    (hcompare : ∀ (x y : T), x ≠ 0 → y ≠ 0 →
      (∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val x < g.val y) →
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n) :
    ∃ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), ∀ x, g.val (i x) = f x := by
  classical
  let E := normalizedSpectrum ((· ≤ ·) : T → T → Prop)
  let : CompactSpace E := isCompact_iff_compactSpace.mp hcompact
  let g (e : E) := (normalizedSpectrum.toRingHom e).comp i
  by_contra hnone
  have hne (e : E) : f ≠ g e := fun he ↦
    hnone ⟨e, fun x ↦ (DFunLike.congr_fun he x).symm⟩
  have hcont (x : S) : Continuous (fun e ↦ g e x) :=
    (continuous_apply (i x)).comp continuous_subtype_val
  obtain ⟨J, A, B, hf, hpos, hcover⟩ := exists_finite_opposition f g hcont hne
  obtain ⟨X, Y, hXY, hYX⟩ := exists_separating_pair_of_finite A B f (range g) hf
    (by rintro _ ⟨e, rfl⟩; exact hpos e) (by rintro _ ⟨e, rfl⟩; exact hcover e)
  exact hXY.not_ge (le_of_strict_restricted_spectral_comparison i f hmono hcompare Y X
    (fun e ↦ hYX (g e) ⟨e, rfl⟩))

namespace SiteTensor

universe v
variable {I F K : Type*} [Fintype I] [Nonempty I] [Field F] [Field K] [Algebra F K]

/-- Simultaneously extend a ground spectral point across any field extension. -/
theorem exists_spectrum_mapScalars
    (f : normalizedSpectrum (S := TensorClass.{v} I F) (· ≤ ·)) :
    ∃ g : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·),
      ∀ x, g.val (mapScalars (algebraMap F K) x) = f.val x :=
  exists_spectrum_extension (mapScalars (algebraMap F K)) (normalizedSpectrum.toRingHom f)
    (fun _ _ h ↦ spectral_le_of_baseChange f h) isCompact_spectrum (strictSpectralComparison I K)

end SiteTensor
end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelGroundField
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The copying inequality over arbitrary ground fields

Extend a ground spectral point to the algebraic closure with the same values on
all extended tensors. The old coefficients, appended label, and placed diagonals
commute with extension, so the inequality over the infinite closure descends.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

noncomputable section
open scoped Classical

variable {I : Type} {K : Type*} [Field K]

private theorem mapScalars_appendLabel {L : Type*} [Field L] (f : K →+* L)
    (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D] (label : (∀ i, T.Leg i) → D) :
    (T.appendLabel s D label).mapScalars f = (T.mapScalars f).appendLabel s D label := by
  unfold Raw.appendLabel Raw.mapScalars
  congr 1
  funext x
  dsimp only
  rw [apply_ite f, map_zero]

/-- Grouped diagonal tensors commute with scalar extension, including placements
with repeated sites. -/
theorem Raw.mapScalars_group_diagonal {L : Type*} [Field L] (f : K →+* L)
    {H : Type} [Fintype H] (σ : H → I) (D : Type) [Fintype D] :
    ((Raw.diagonal H K D).group σ).mapScalars f = (Raw.diagonal H L D).group σ := by
  unfold Raw.group Raw.diagonal Raw.mapScalars
  congr 1
  funext x
  dsimp only
  simp only [map_sum, apply_ite f, map_one, map_zero]
  apply Finset.sum_congr rfl
  intro d _
  split <;> rfl

variable [Fintype I] [Nonempty I]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

/-- For every field, a label shared by the first two marked slots can be copied
to the third slot at the difference of the corresponding diagonal and wire
prices per label bit. -/
theorem rawLogPrice_copy (c : ℝ) (hc : 0 ≤ c) (T : Raw.{0} I K) (σ : Fin 3 → I)
    {q : ℕ} (hq : 0 < q) (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) :
    rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun x => hA (x (σ 0)))) ≤
      rawLogPrice φ c T + (rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ) -
        rawWireDistance φ c (σ 0) (σ 1)) * Real.logb 2 q := by
  by_cases hT : T.coeff = 0
  · have hz := not_congr (Raw.appendLabel_nonzero_iff T (σ 2) (Fin q) (fun x => hA (x (σ 0))))
    rw [rawLogPrice_zero φ c _ (not_ne_iff.mp (hz.mpr (not_ne_iff.mpr hT))),
      rawLogPrice_zero φ c _ hT, zero_add]
    exact mul_nonneg (sub_nonneg.mpr (rawWireDistance_le_group_diagonal φ hc σ 0 1))
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast hq))
  let L := AlgebraicClosure K
  let f : K →+* L := algebraMap K L
  obtain ⟨ψ, hψ⟩ := exists_spectrum_mapScalars (K := L) φ
  have price (X : Raw.{0} I K) : rawLogPrice ψ c (X.mapScalars f) = rawLogPrice φ c X :=
    congrArg (fun z : NNReal => c * Real.logb 2 (z : ℝ)) (hψ (ofRaw X))
  have hnonzero : (T.mapScalars f).coeff ≠ 0 := by
    intro hz
    apply hT
    funext x
    exact f.injective ((congrFun hz x).trans f.map_zero.symm)
  have hm (x : ∀ i, T.Leg i) (hx : (T.mapScalars f).coeff x ≠ 0) :
      hA (x (σ 0)) = hB (x (σ 1)) :=
    hmatch x (fun h => hx ((congrArg f h).trans f.map_zero))
  have h := rawLogPrice_copy_infinite ψ c hc (T.mapScalars f) σ hq hA hB hm hnonzero
  unfold rawWireDistance at h ⊢
  rw [← price (T.appendLabel _ _ _), ← price T,
    ← price ((Raw.diagonal (Fin 3) K (Fin 2)).group σ),
    ← price ((Raw.diagonal (Fin 2) K (Fin 2)).group ![σ 0, σ 1]),
    Raw.mapScalars_group_diagonal, Raw.mapScalars_group_diagonal, mapScalars_appendLabel]
  exact h

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorGroupCompose
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identity and composition of tensor groupings -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe u v
variable {I J : Type u} {D K : Type*} [Fintype I] [Fintype J] [Fintype D] [CommSemiring K]

/-- Each fiber of the identity has a canonical coordinate, so grouping along
the identity preserves the tensor up to mutual restriction. -/
theorem group_id_equivalent (T : Raw.{max u v} I K) : (T.group id).Equivalent T := by
  apply reindex_equivalent (X := T.group id) (Y := T) (fun i => {
    toFun := fun f => f ⟨i, rfl⟩
    invFun := fun x j => cast (congrArg T.Leg (show i = j.1 from j.2.symm)) x
    left_inv := by
      intro f
      funext ⟨j, hj⟩
      change j = i at hj
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PlacedLabelCopy
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cost of copying a label at a spectral placement

This is the common-label copying lemma used for planar networks (CD, Lemma
`opposite-copy`). The placement can contain collisions. The price of the
three-site diagonal supplies the copy and the independent returned wire
subtracts its distance from that cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open SiteTensor

noncomputable section
variable {I : Type} [Fintype I] {X K : Type*} [MetricSpace X] [Field K]

/-- If a tensor carries the same label at the first two sites on its support,
the price increase of copying it to the third site is bounded by the
diagonal increment times the logarithm of the label size. -/
theorem copyLabel_price_le (P : SpectralPlacementPrices K X) (T : Raw.{0} I K) (x : I → X)
    (σ : Fin 3 → I) {q : ℕ} (hq : 0 < q)
    (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hm : ∀ z, T.coeff z ≠ 0 → hA (z (σ 0)) = hB (z (σ 1))) :
    P.price (T.appendLabel (σ 2) (Fin q) (fun z => hA (z (σ 0)))) x ≤ P.price T x +
      (P.price (Raw.diagonal (Fin 3) K (Fin 2)) (x ∘ σ) -
        dist (x (σ 0)) (x (σ 1))) * Real.logb 2 q := by
  let : Nonempty I := ⟨σ 0⟩
  let w : Fin 2 → I := ![σ 0, σ 1]
  have hw : dist (x (σ 0)) (x (σ 1)) = P.price (Raw.diagonal (Fin 2) K (Fin 2)) (x ∘ w) :=
    (P.wire (x ∘ w)).symm
  rw [hw]
  rcases P.zero_or_common_group_price x with h | ⟨φ, c, hc, h⟩
  · have hz (Z : Raw.{0} I K) : P.price Z x = 0 := h Z id
    simp only [hz, h, sub_self, zero_mul, add_zero, le_refl]
  · have hprice (Z : Raw.{0} I K) : P.price Z x = rawLogPrice φ c Z := by
      have he := congrArg (fun a : TensorClass I K => c * Real.logb 2 (φ.val a : ℝ))
        (ofRaw_eq_iff.mpr Z.group_id_equivalent)
      exact (h Z id).trans he
    rw [hprice, hprice, h, h]
    exact rawLogPrice_copy φ c hc.le T σ hq hA hB hm

end
end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_RestrictionProfiles
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix-entry histograms in a power of a restriction

In the `n`th grouped power each local matrix entry appears with an exponent
between `0` and `n`. Grouping by all these exponents simultaneously expresses
the power as a linear combination of restrictions by zero-one matrices.
These matrices and the source tensor are defined over the ground field even
when the original restriction matrices have extension-field entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

noncomputable section

variable {I K E : Type*} [Fintype I] [Field K] [Field E]
    {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

private theorem prod_histogram {V : Type*} [Fintype V] {n : ℕ} (w : Fin n → V) (f : V → E) :
    ∏ v, f v ^ (localHistogram w v : ℕ) = ∏ j, f (w j) := by
  simpa only [localHistogram, Finset.prod_const] using Finset.prod_fiberwise' Finset.univ w f

theorem profileRestriction_restricts (n : ℕ) (S : (∀ i, A i) → K) (p : RestrictionProfile A B n) :
    Crossing.IsRestriction (profileRestriction n S p) (groupedPower n S) :=
  ⟨profileMatrix n p, fun _ ↦ rfl⟩

omit [∀ i, Fintype (B i)] in
/-- A power of a restriction multiplies the corresponding local matrix entries
across the copies of each leg. -/
private theorem groupedPower_restrict_eq (n : ℕ) (S : (∀ i, A i) → E)
    (T : (∀ i, B i) → E) (M : ∀ i, B i → A i → E)
    (h : ∀ b, T b = ∑ a, S a * ∏ i, M i (b i) (a i)) (b : ∀ i, Fin n → B i) :
    groupedPower n T b = ∑ a, groupedPower n S a * ∏ i, ∏ j, M i (b i j) (a i j) := by
  unfold groupedPower coordinatePower
  simp_rw [h, Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin n) i ↦ A i))
  intro a
  rw [Finset.prod_mul_distrib, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ M i (b i j) (a j i))]
  rfl

/-- A family independent of the extension and restriction matrices spans all
`n`th powers of restrictions over the extension. -/
theorem groupedPower_mem_span_profileRestrictions [Algebra K E] (n : ℕ)
    (S : (∀ i, A i) → K) {T : (∀ i, B i) → E}
    (h : Crossing.IsRestriction T (fun a ↦ algebraMap K E (S a))) :
    groupedPower n T ∈ Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
      fun x ↦ algebraMap K E (profileRestriction n S p x))) := by
  classical
  obtain ⟨M, hM⟩ := h
  let w (p : RestrictionProfile A B n) := ∏ i, ∏ v : B i × A i, M i v.1 v.2 ^ (p ⟨i, v⟩ : ℕ)
  apply (Submodule.mem_span_range_iff_exists_fun E).mpr
  refine ⟨w, ?_⟩
  ext b
  rw [groupedPower_restrict_eq n _ T M hM b]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, profileRestriction,
    map_sum, map_mul, map_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let p₀ : RestrictionProfile A B n := fun ⟨i,v⟩ ↦ localHistogram (fun j ↦ (b i j, a i j)) v
  have hind (p : RestrictionProfile A B n) :
      (∏ i, algebraMap K E (profileMatrix n p i (b i) (a i))) = if p = p₀ then 1 else 0 := by
    simp only [profileMatrix, apply_ite, map_one, map_zero, Fintype.prod_boole]
    have heq : (∀ i, (localHistogram fun j ↦ (b i j, a i j)) = fun v ↦ p ⟨i, v⟩) ↔ p = p₀ := by
      constructor
      · intro h
        funext ⟨i,v⟩
        exact (congrFun (h i) v).symm
      · rintro rfl i
        rfl
    simp only [heq]
    split <;> simp_all
  simp only [hind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  have hw : w p₀ = ∏ i, ∏ j, M i (b i j) (a i j) :=
    Finset.prod_congr rfl (fun i _ ↦ prod_histogram (fun j ↦ (b i j, a i j)) (fun v ↦ M i v.1 v.2))
  simp only [hw, groupedPower, coordinatePower, map_prod, mul_comm]

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ScalarSpanDescent
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Descent of span membership under scalar extension -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- If scalar extension expresses a ground-field function in the span of a finite
family of ground-field functions, an expansion already exists over the ground field. -/
theorem mem_span_of_map_mem_span {F E X J : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype J] (x : X → F) (U : J → X → F)
    (h : (fun i => algebraMap F E (x i)) ∈
      Submodule.span E (Set.range (fun j i => algebraMap F E (U j i)))) :
    x ∈ Submodule.span F (Set.range U) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)
  have retract (t : F) : l (algebraMap F E t) = t := LinearMap.congr_fun hl t
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp h
  refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨fun j => l (a j), ?_⟩
  funext i
  have hi := congrFun ha i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  have hli := congrArg l hi
  rw [map_sum, retract] at hli
  convert hli using 1
  all_goals try with_reducible_and_instances rfl
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (a j), ← Algebra.smul_def, l.map_smul]
  exact mul_comm _ _

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GeometricRestriction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ground-field spectral values respect geometric border restriction

In a tensor power of fixed format the matrix-entry profiles give polynomially
many restrictions defined over the ground field. Their linear span contains
the powers of all restrictions over the extension field and consequently
of their Zariski closure. Descending span membership and taking powers
bounds the value at each individual spectral point of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped NNReal

universe v

variable {I K E : Type*} [Fintype I] [Nonempty I] [Field K] [Field E] [Algebra K E]
    {A B : I → Type v} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [Nonempty I] in
/-- The power of a geometric degeneration of `S` belongs to the ground-field
span of the profile restrictions in every degree. -/
theorem groupedPower_mem_span_of_geometric_restriction (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) (n : ℕ) :
    groupedPower n T ∈ Submodule.span K (Set.range (profileRestriction (B := B) n S)) := by
  classical
  apply mem_span_of_map_mem_span (E := E)
  let U := Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
    fun x ↦ algebraMap K E (profileRestriction n S p x)))
  let f (b : ∀ i, Fin n → B i) : MvPolynomial (∀ i, B i) E := ∏ j, MvPolynomial.X (fun i ↦ b i j)
  have hmap : Set.MapsTo (fun Y w ↦ MvPolynomial.eval Y (f w))
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))} (U : Set _) := by
    intro Y hY
    have heval : (fun w ↦ MvPolynomial.eval Y (f w)) = groupedPower n Y := by
      funext w
      simp [f, groupedPower, coordinatePower]
    change (fun w ↦ MvPolynomial.eval Y (f w)) ∈ U
    rw [heval]
    exact groupedPower_mem_span_profileRestrictions n S hY
  have hh := mapsTo_affineZariskiClosure_of_polynomial f hmap hTS
  simpa [affineZariskiClosure_submodule, groupedPower, coordinatePower, f, U] using hh

/-- If a tensor belongs after scalar extension to the Zariski closure of the
sitewise linear restrictions of another tensor, its value at every spectral
point of the ground field is bounded by the value of the source. -/
theorem coeffValue_le_of_geometric_restriction
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) :
    coeffValue φ T ≤ coeffValue φ S := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card (Σ i, B i × A i))
  intro n _
  have hb (p : RestrictionProfile A B n) :
      coeffValue φ (profileRestriction n S p) ≤ coeffValue φ S ^ n := by
    rw [← coeffValue_groupedPower φ n S]
    exact φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (profileRestriction_restricts n S p))
  have ht := coeffValue_span_le φ (profileRestriction n S)
    (groupedPower_mem_span_of_geometric_restriction T S hTS n) hb
  simpa [RestrictionProfile, coeffValue_groupedPower] using ht

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleAPFormat
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three wires and the progression support

The three edges carry the labels `i`, `j`, and `k`. At each site the two
incident labels form a local basis index. On arithmetic-progression support
those indices determine the entire term.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

theorem triangleWireTerm_injective (q : ℕ) : Function.Injective (triangleWireTerm q) := by
  intro a b h
  have h₀ : (a.1, a.2.1) = (b.1, b.2.1) := congrFun h 0
  have h₁ : a.2 = b.2 := congrFun h 1
  exact Prod.ext (congrArg (Prod.fst : Fin q × Fin q → Fin q) h₀) h₁

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleAPDegeneration
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the wire triangle to arithmetic-progression support

The square `(i - 2j + k)²` splits into three integer weights, each depending
only on the two edge labels at one site. The local Laurent weights give a
polynomial path on the support of the triangle tensor. Its value at zero
retains exactly the arithmetic progressions, in every characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

open scoped Classical

/-- For a sum of coordinate basis tensors, locally additive integer weights
with nonnegative total on each term specialize to the terms of total weight zero. -/
theorem basisTensor_zeroWeight_mem_closure (K : Type*) [Field K] [Infinite K]
    {I J : Type*} [Fintype I] [Fintype J] {A : I → Type*} [∀ i, Fintype (A i)]
    (a : J → ∀ i, A i) (w : ∀ i, A i → ℤ) (hw : ∀ j, 0 ≤ ∑ i, w i (a j i)) :
    (fun x ↦ ∑ j, if x = a j ∧ ∑ i, w i (a j i) = 0 then 1 else 0) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y (Crossing.basisTensor (F := K) a)} := by
  classical
  let e (j : J) : ℤ := ∑ i, w i (a j i)
  let P (x : ∀ i, A i) : K[X] := ∑ j, if x = a j then X ^ (e j).toNat else 0
  have ht (t : K) (ht : t ≠ 0) : (fun x ↦ (P x).eval t) ∈
      {Y | Crossing.IsRestriction Y (Crossing.basisTensor (F := K) a)} := by
    apply (Crossing.restriction_basisTensor_iff _ _).mpr
    refine ⟨fun i b c ↦ if b = c then t ^ w i c else 0, fun x ↦ ?_⟩
    simp only [P, Polynomial.eval_finsetSum, Fintype.prod_ite_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x = a j
    · subst x
      simp only [ite_true, if_true, eval_X_pow, ← zpow_natCast, e, Int.toNat_of_nonneg (hw j)]
      rw [if_pos (fun _ ↦ trivial)]
      exact Finset.induction_on (motive := fun s ↦ t ^ (∑ i ∈ s, w i (a j i)) =
        ∏ i ∈ s, t ^ w i (a j i)) Finset.univ (by simp) (fun i s hi ih ↦ by
          simp [hi, zpow_add₀ ht, ih])
    · simp [h, ← funext_iff]
  have hzero (x : ∀ i, A i) : (P x).eval 0 =
      ∑ j, if x = a j ∧ ∑ i, w i (a j i) = 0 then 1 else 0 := by
    simp only [P, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : x = a j
    · by_cases he : e j = 0
      · have he' : ∑ i, w i (a j i) = 0 := he
        simp [hx, he, he']
      · have hpos : (e j).toNat ≠ 0 := by have hh := hw j; change 0 ≤ e j at hh; omega
        simp [hx, zero_pow hpos, ← show e j = ∑ i, w i (a j i) from rfl, he]
    · simp [hx]
  rw [← funext hzero]
  exact polynomialCurve_zero_mem_affineZariskiClosure P ht

private theorem triangleAPWeight_sum {q : ℕ} (s : Fin q × Fin q × Fin q) :
    ∑ i, triangleAPWeight q i (triangleWireTerm q s i) =
      ((s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val) ^ 2 := by
  rw [Fin.sum_univ_three]
  change ((s.1.val : ℤ) - 2 * s.2.1.val) ^ 2 +
    ((s.2.2.val : ℤ) ^ 2 - 4 * s.2.1.val * s.2.2.val) +
    2 * (s.2.2.val : ℤ) * s.1.val = _
  ring

/-- The AP tensor belongs to the restriction closure of the wire triangle. -/
theorem triangleAPTensor_mem_restrictionClosure (K : Type*) [Field K] [Infinite K] (q : ℕ) :
    triangleAPTensor K q ∈ affineZariskiClosure {Y | Crossing.IsRestriction Y
      (Crossing.basisTensor (F := K) (triangleWireTerm q))} := by
  have h := basisTensor_zeroWeight_mem_closure K (triangleWireTerm q) (triangleAPWeight q)
    (fun j ↦ triangleAPWeight_sum j ▸ sq_nonneg _)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  simp [triangleAPTensor, triangleAPWeight_sum]

/-- This comparison is valid for every spectral point of the original field,
including finite fields, by descent from the algebraic closure. -/
theorem triangleAPTensor_value_le_wire (K : Type*) [Field K] (q : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (Fin 3) K → _ → Prop)) :
    SiteTensor.coeffValue φ (triangleAPTensor K q) ≤ SiteTensor.coeffValue φ
      (Crossing.basisTensor (F := K) (triangleWireTerm q)) := by
  apply SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K)
  have ht : (fun b ↦ algebraMap K (AlgebraicClosure K) (triangleAPTensor K q b)) =
      triangleAPTensor (AlgebraicClosure K) q := by
    funext b
    simp [triangleAPTensor]
  have hs : (fun b ↦ algebraMap K (AlgebraicClosure K) (Crossing.basisTensor (triangleWireTerm q) b)) =
      Crossing.basisTensor (F := AlgebraicClosure K) (triangleWireTerm q) := by
    funext b
    simp [Crossing.basisTensor]
  rw [ht, hs]
  exact triangleAPTensor_mem_restrictionClosure (AlgebraicClosure K) q

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_MaskDiagonal
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-label diagonals in a fixed space of sites

On the support a local basis index is a label. Off the support the local
space has one basis index. The type of functions from the membership
proposition implements both cases in one coordinate format.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

variable {I : Type*} [Fintype I]

/-- A basis presentation with two independent labels factors into the partial
diagonals on the supports where the labels are read. -/
theorem basisTensor_eq_maskDiagonal_mul {K : Type*} [Field K]
    {C : I → Type} [∀ i, Fintype (C i)] {J L : Type} [Fintype J] [Fintype L]
    (S T : Finset I) (c : J × L → ∀ i, C i)
    (e : ∀ i, C i ≃ MaskLeg S J i × MaskLeg T L i)
    (h : ∀ s t i, e i (c (s,t) i) = (fun _ ↦ s, fun _ ↦ t)) :
    ofRaw (I := I) (K := K) ⟨C, inferInstance, Crossing.basisTensor c⟩ =
      ofRaw (Raw.maskDiagonal K S J) * ofRaw (Raw.maskDiagonal K T L) := by
  let (i : I) : Fintype (MaskLeg S J i) := (Raw.maskDiagonal K S J).finiteLeg i
  let (i : I) : Fintype (MaskLeg T L i) := (Raw.maskDiagonal K T L).finiteLeg i
  exact basisTensor_paired_eq_mul (K := K) (A := MaskLeg S J) (B := MaskLeg T L)
    (fun a _ _ ↦ a) (fun b _ _ ↦ b) c e h

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_MaskDiagonalPrice
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices of partial diagonals on a fixed set of sites

The same spectral point evaluates all the partial diagonals. Their positive
label dimensions form a monotone multiplicative family, so its entire
logarithmic price law is determined by the binary label.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical NNReal

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

variable [Nonempty I]

/-- Increasing dimension gives a restriction comparison inside the fixed ambient format. -/
theorem maskDiagonalHom_mono (S : Finset I) (hS : S.Nonempty) : Monotone (maskDiagonalHom K S hS) :=
  fun _ _ h ↦ Raw.maskDiagonal_restricts_of_embedding S hS (Fin.castLEEmb h)

/-- Exact base-two price of a common label on a nonempty support. -/
theorem maskDiagonal_log_price
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (S : Finset I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin q))) : ℝ) =
      Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin 2))) : ℝ) * Real.logb 2 q := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (maskDiagonalHom K S hS)
  apply spectral_natCast_logb (A := ℕ) (v := v) _ q hq
  intro a b _ hab
  exact φ.property.2.2.2.2 _ _ (maskDiagonalHom_mono S hS hab)

omit [Nonempty I] in
/-- A partial diagonal on a nonempty support with at least one label is nonzero. -/
theorem Raw.maskDiagonal_ne_zero (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] : (Raw.maskDiagonal K S α).coeff ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  let a : α := Classical.choice inferInstance
  intro hzero
  have h := congrFun hzero (fun _ _ ↦ a)
  change (Raw.maskDiagonal K S α).coeff (fun _ _ ↦ a) = 0 at h
  exact one_ne_zero (by simpa only [Raw.maskDiagonal_coeff_at (K := K) S hi (fun _ _ ↦ a),
    implies_true, ite_true, if_true] using h)

omit [Nonempty I] in
/-- Deleting occurrences of the common label is a local restriction. -/
theorem Raw.maskDiagonal_restricts_of_subset {S T : Finset I} (h : S ⊆ T)
    (α : Type) [Fintype α] :
    (Raw.maskDiagonal K S α).Restricts (Raw.maskDiagonal K T α) := by
  let c (a : α) (i : I) (_ : i ∈ T) := a
  let : ∀ i, Fintype (MaskLeg T α i) := (Raw.maskDiagonal K T α).finiteLeg
  apply (Crossing.restriction_basisTensor_iff (F := K) (A := MaskLeg T α) (B := MaskLeg S α)
    c (Raw.maskDiagonal K S α).coeff).mpr
  refine ⟨fun i x y ↦ if x = (fun hi ↦ y (h hi)) then 1 else 0, fun x ↦ ?_⟩
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Fintype.prod_boole, c, funext_iff]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleAPDiagonal
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The diagonal inside the arithmetic-progression tensor

The triples `(2s, s+t, 2t)` for `s,t < r` are arithmetic progressions in
`Fin (2*r)`. At each of the three sites the incident pair determines both
parameters. Selecting those local pairs therefore leaves an independent
common label of size `r²`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

private theorem progression_weight {r : ℕ} (a : Fin r × Fin r) :
    let s := progression a
    (s.1.val : ℤ) - 2 * (s.2.1.val : ℤ) + (s.2.2.val : ℤ) = 0 := by
  simp [progression, twiceLabel, sumLabel]
  ring

private theorem coherent_of_progression {r : ℕ} (x : Fin 3 → Fin r × Fin r)
    (s : Fin (2*r) × Fin (2*r) × Fin (2*r))
    (hread : (fun i ↦ readPair i (x i)) = triangleWireTerm (2*r) s)
    (hAP : (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0) : ∀ i, x i = x 0 := by
  have h₀ : (twiceLabel (x 0).1, sumLabel (x 0).1 (x 0).2) = (s.1, s.2.1) := congrFun hread 0
  have h₁ : (sumLabel (x 1).1 (x 1).2, twiceLabel (x 1).2) = (s.2.1, s.2.2) := congrFun hread 1
  have h₂ : (twiceLabel (x 2).2, twiceLabel (x 2).1) = (s.2.2, s.1) := congrFun hread 2
  have first {a b c d : Fin (2*r)} (h : (a,b) = (c,d)) : a.val = c.val := congrArg (fun p ↦ p.1.val) h
  have second {a b c d : Fin (2*r)} (h : (a,b) = (c,d)) : b.val = d.val := congrArg (fun p ↦ p.2.val) h
  have h0a := first h₀
  have h0b := second h₀
  have h1a := first h₁
  have h1b := second h₁
  have h2a := first h₂
  have h2b := second h₂
  simp only [twiceLabel, sumLabel] at h0a h0b h1a h1b h2a h2b
  intro i
  fin_cases i
  · rfl
  · change x 1 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega
  · change x 2 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega

private theorem triangleAPTensor_eq_indicator (K : Type*) [Field K] (q : ℕ)
    (x : Fin 3 → Fin q × Fin q) :
    triangleAPTensor K q x = if ∃ s : Fin q × Fin q × Fin q, x = triangleWireTerm q s ∧
      (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0 then 1 else 0 := by
  classical
  unfold triangleAPTensor
  split_ifs with h
  · obtain ⟨s, hs, hp⟩ := h
    rw [Finset.sum_eq_single s]
    · simp [hs,hp]
    · intro t _ hts
      exact ite_eq_right fun hc ↦ hts (triangleWireTerm_injective q (hc.1.symm.trans hs))
    · simp
  · apply Finset.sum_eq_zero
    intro s _
    exact ite_eq_right fun hp ↦ h ⟨s,hp⟩

/-- Projecting to the incident pairs of the indicated progressions supplies
one common independent pair `(s,t)` at the three sites. -/
theorem diagonal_restricts_triangleAPTensor (K : Type*) [Field K] (r : ℕ) :
    Crossing.IsRestriction (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff (triangleAPTensor K (2*r)) := by
  classical
  let Y : Raw.{0} (Fin 3) K := ⟨fun _ ↦ Fin (2*r) × Fin (2*r), fun _ ↦ inferInstance, triangleAPTensor K (2*r)⟩
  apply Raw.restrict_by_read (X := Raw.diagonal (Fin 3) K (Fin r × Fin r)) (Y := Y) readPair
  intro x
  change (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff x = triangleAPTensor K _ (fun i ↦ readPair i (x i))
  rw [Raw.diagonal_coeff_at (0 : Fin 3) x, triangleAPTensor_eq_indicator]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨progression (x 0), funext (fun i ↦ congrArg (readPair i) (h i)), progression_weight _⟩
  · rintro ⟨s, hs, hp⟩
    exact coherent_of_progression x s hs hp

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleAPComparison
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The comparison between the triangle of wires and the common pair of labels -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

/-- Each ground-field spectral point values the common pair of labels at most
as highly as the three wires of twice the label dimension. -/
theorem triangleDiagonal_value_le (K : Type*) [Field K] (r : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    coeffValue φ (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
      coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm (2*r))) :=
  (φ.2.2.2.2.2 _ _ (show ofCoeffs (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
    ofCoeffs (triangleAPTensor K (2*r)) from diagonal_restricts_triangleAPTensor K r)).trans
    (triangleAPTensor_value_le_wire K (2*r) φ)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpineConditioning
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conditioning a finite family of tips on a spine

These are the finite, deterministic inequalities used before taking
expectations in the proof of Theorem `thm:student`. Tips may coincide with each other or
with points of the spine.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {α ι : Type*} [DecidableEq α] {δ : Finset α → ℝ}

/-- The price of adding all the tips to the spine is bounded by the
sum of their individual increments at the spine. -/
theorem conditioning_union_image_le_of_nonempty
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert hi]
    by_cases hx : tip i ∈ B ∪ s.image tip
    · rw [Finset.insert_eq_of_mem hx]
      have hinc : δ B ≤ δ (insert (tip i) B) := hmono hB (Finset.subset_insert _ _)
      linarith
    · have hinc := intersectingSubmodular_iff_diminishingIncrements.mp hsub
          (I := B) (A := B ∪ s.image tip) hB Finset.subset_union_left hx
      linarith

/-- Conditioning with monotonicity on all finite sets. -/
theorem conditioning_union_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  conditioning_union_image_le_of_nonempty (fun _ _ _ h => hmono h) hsub hB s tip

/-- The conditioning bound for the tips alone, including repeated tips. -/
theorem conditioning_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  (hmono Finset.subset_union_right).trans (conditioning_union_image_le hmono hsub hB s tip)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralPoint
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral evaluation and tensor rank

We record the properties of a normalized spectral point needed for a rank lower
bound. All local maps act on actual three-site coefficient tensors. The
comparison with asymptotic rank follows by applying the exact rank comparison
to every positive tensor power.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped NNReal

section

namespace RankFunctional

variable {F : Type*} [Field F] (φ : RankFunctional F)
variable {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype U] [Fintype V] [Fintype W]

theorem pullback_le (T : Tensor F X Y Z) (a : U → X) (b : V → Y) (c : W → Z) :
    φ.value (Tensor.pullback a b c T) ≤ φ.value T := by
  classical
  convert φ.restrict_le T
      (fun u x => if x = a u then 1 else 0)
      (fun v y => if y = b v then 1 else 0)
      (fun w z => if z = c w then 1 else 0) using 2
  all_goals try with_reducible_and_instances rfl
  funext u v w
  simp [Tensor.pullback, Tensor.restrict, ite_mul, mul_ite]

theorem pullback_equiv (T : Tensor F X Y Z) (a : U ≃ X) (b : V ≃ Y) (c : W ≃ Z) :
    φ.value (Tensor.pullback a b c T) = φ.value T := by
  refine le_antisymm (φ.pullback_le T a b c) ?_
  have h := φ.pullback_le (Tensor.pullback a b c T) a.symm b.symm c.symm
  have heq : Tensor.pullback a.symm b.symm c.symm (Tensor.pullback a b c T) = T := by
    funext x y z
    simp [Tensor.pullback]
  rwa [heq] at h

end RankFunctional
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_WireProduct
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix multiplication as a product of wires

Each shared wire is an identity matrix at its two endpoints and has a
one-dimensional slot at the remaining site. After grouping the two nontrivial
legs at each site in cyclic order, the three wires give the coefficient tensor
of rectangular matrix multiplication.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

/-- Matrix multiplication is the product of its three two-site diagonals,
up to local bijections of the coordinate bases. -/
theorem matrixTensor_eq_wireProduct (F : Type*) [Field F] (n12 n23 n31 : ℕ) :
    matrixTensor F n12 n23 n31 =
      Tensor.pullback (wireSite1Equiv n12 n31) (wireSite2Equiv n12 n23) (wireSite3Equiv n23 n31)
        (Tensor.product (Tensor.product (wire12 F n12) (wire23 F n23)) (wire31 F n31)) := by
  funext x y z
  simp only [matrixTensor, Tensor.matrixCoefficients, Tensor.pullback, Tensor.product,
    wire12, wire23, wire31, wireSite1Equiv, wireSite2Equiv, wireSite3Equiv,
    Equiv.coe_fn_mk]
  by_cases h12 : x.2 = y.1 <;> by_cases h23 : y.2 = z.1 <;>
    by_cases h31 : z.2 = x.1 <;> simp [h12, h23, h31]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PlacementDiagonal
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Partial diagonals at a finite placement

Grouping a diagonal along an injection assigns a single label at each site
of its image and a trivial slot elsewhere. Hence the prices of all subsets of
one finite placement can be read from its single normalized spectral point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

section

open SiteTensor

namespace SiteTensor.Raw

/-- Grouping by an injection produces the common diagonal on its image. -/
theorem ofRaw_group_diagonal_eq_mask {J I : Type} {K : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Field K] (σ : J ↪ I) (S : Finset I)
    (hS : ∀ i, i ∈ S ↔ ∃ j, σ j = i) (α : Type) [Fintype α] :
    ofRaw ((diagonal J K α).group σ) = ofRaw (maskDiagonal K S α) := by
  classical
  let fiber (i : I) (h : i ∈ S) : {j : J // σ j = i} :=
    ⟨((hS i).mp h).choose, ((hS i).mp h).choose_spec⟩
  have unique (i : I) (a b : {j : J // σ j = i}) : a = b :=
    Subtype.ext (σ.injective (a.property.trans b.property.symm))
  let e (i : I) : ((j : {j : J // σ j = i}) → α) ≃ (i ∈ S → α) :=
    { toFun := fun x h ↦ x (fiber i h)
      invFun := fun x j ↦ x ((hS i).mpr ⟨j, j.property⟩)
      left_inv := fun x ↦ funext fun j ↦ congrArg x (unique i _ j)
      right_inv := fun _ ↦ rfl }
  apply ofRaw_eq_iff.mpr (reindex_equivalent e ?_)
  intro x
  simp only [Raw.group, Raw.diagonal, Raw.maskDiagonal, Crossing.basisTensor]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply propext
  constructor
  · intro hx
    funext i hi
    change x i (fiber i hi) = a
    obtain ⟨j, hj⟩ := fiber i hi
    subst i
    exact congrFun hx j
  · intro hx
    funext j
    have hj : σ j ∈ S := (hS _).mpr ⟨j,rfl⟩
    exact (congrArg (x _) (unique _ _ (fiber _ hj))).trans (congrFun (congrFun hx _) hj)

end SiteTensor.Raw

namespace SpectralPlacementPrices

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

theorem diagonal_nonneg (P : SpectralPlacementPrices K X) (S : Finset X) : 0 ≤ P.diagonal S := by
  classical
  by_cases h : S.Nonempty
  · simp only [diagonal, h, ite_true, if_true]
    let i : Fin S.card := ⟨0, Finset.card_pos.mpr h⟩
    simpa only [dist_self] using P.dist_le_diagonal
      (fun j : Fin S.card ↦ (S.equivFin.symm j).val) i i
  · simp [diagonal, h]

/-- At an injective placement one point evaluates the prices of all of its
nonempty subsets. -/
theorem exists_point_diagonal_map (P : SpectralPlacementPrices K X) {I : Type}
    [Fintype I] [Nontrivial I] (x : I ↪ X) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop),
      ∃ c : ℝ, 0 ≤ c ∧ ∀ (S : Finset I), S.Nonempty →
        P.diagonal (S.map x) =
          c * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin 2))) : ℝ) := by
  classical
  obtain ⟨φ, hφ⟩ := P.normalized x
  let c := P.price (Raw.diagonal I K (Fin 2)) x
  have hc : 0 ≤ c := by
    let i := Classical.arbitrary I
    simpa only [dist_self] using P.dist_le_diagonal x i i
  refine ⟨φ, c, hc, ?_⟩
  intro S hS
  let σ : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hs (i : I) : i ∈ S ↔ ∃ j, σ j = i := by
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.property
  have hocc : Finset.univ.image (x ∘ σ) = S.map x := by
    ext y
    simp [σ, Function.comp_def]
  let _ : Nonempty S := hS.to_subtype
  have hd : (Raw.diagonal S K (Fin 2)).coeff ≠ 0 := by
    obtain ⟨s,hs'⟩ := hS
    intro hz
    have he (a : Fin 2) : ((fun _ : S ↦ (0 : Fin 2)) = fun _ ↦ a) ↔ a = 0 :=
      ⟨fun h ↦ (congrFun h ⟨s,hs'⟩).symm, by rintro rfl; rfl⟩
    have h : (Raw.diagonal S K (Fin 2)).coeff (fun _ ↦ (0 : Fin 2)) = 0 :=
      congrFun hz _
    simp [Raw.diagonal, he] at h
  rw [← hocc, ← P.price_binaryDiagonal_eq, P.group, hφ _ ((Raw.group_ne_zero_iff _ _).mpr hd),
    Raw.ofRaw_group_diagonal_eq_mask σ S hs]

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteWireClasses
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three-site wire classes as partial diagonals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open scoped Classical

variable (F : Type*) [Field F]

private theorem coeff_pair {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]
    (i j : I) (x : ∀ k, MaskLeg {i, j} α k) :
    (Raw.maskDiagonal F {i, j} α).coeff x =
      if x i (by simp) = x j (by simp) then 1 else 0 := by
  classical
  rw [Raw.maskDiagonal_coeff_at (K := F) {i, j} (Finset.mem_insert_self _ _) x]
  congr 1
  apply propext
  constructor
  · intro h
    exact (h j (by simp)).symm
  · intro h k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rfl
    · obtain rfl := Finset.mem_singleton.mp hk
      exact h.symm

/-- The first two factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire12 (n : ℕ) :
    ofRaw (ofThree (wire12 F n)) = ofRaw (Raw.maskDiagonal F ({0, 1} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {0, 1}
  let e : ∀ i, (ofThree (wire12 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (occupiedLeg (by decide)) (occupiedLeg (by decide)) (emptyLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (0 : Fin 3) 1 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire12]
  split_ifs <;> first | rfl | contradiction

/-- The last two factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire23 (n : ℕ) :
    ofRaw (ofThree (wire23 F n)) = ofRaw (Raw.maskDiagonal F ({1, 2} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {1, 2}
  let e : ∀ i, (ofThree (wire23 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (emptyLeg (by decide)) (occupiedLeg (by decide)) (occupiedLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (1 : Fin 3) 2 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire23]
  split_ifs <;> first | rfl | contradiction

/-- The third and first factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire31 (n : ℕ) :
    ofRaw (ofThree (wire31 F n)) = ofRaw (Raw.maskDiagonal F ({2, 0} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {2, 0}
  let e : ∀ i, (ofThree (wire31 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (occupiedLeg (by decide)) (emptyLeg (by decide)) (occupiedLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (2 : Fin 3) 0 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire31]
  split_ifs <;> first | rfl | contradiction

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PlacedSpectralWires
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix multiplication wires at an injective placement

All three edge prices and the full diagonal price are evaluated at the same
three-site spectral point. This converts the binary metric-price law of a
spectral space into wire evaluations in every positive dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical NNReal
noncomputable section

section

open SiteTensor

/-- When every site is occupied, the masked diagonal is the full diagonal. -/
theorem SiteTensor.ofRaw_maskDiagonal_univ {I F : Type*} [Fintype I] [Field F]
    (α : Type) [Fintype α] :
    ofRaw (Raw.maskDiagonal F (Finset.univ : Finset I) α) = ofRaw (Raw.diagonal I F α) := by
  let e (i : I) : MaskLeg Finset.univ α i ≃ α :=
    { toFun := fun g => g (Finset.mem_univ i)
      invFun := fun a _ => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Raw.diagonal]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  apply propext
  constructor
  · rintro rfl
    rfl
  · exact fun h => funext (fun i => funext (fun _ => congrFun h i))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleWirePrice
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The price of a three-wire tensor

The cyclic basis presentation of the three wires is matrix multiplication in
the same three pairs of coordinates. Its spectral value factors into the
values on its three edges. A quadratic lower bound on its subrank therefore
bounds the price of the full diagonal by half the perimeter.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor Foundation
open scoped NNReal Classical

/-- The cyclic three-wire basis tensor in the fixed pair-coordinate format is
the matrix multiplication tensor. -/
theorem triangleWire_class (K : Type*) [Field K] (q : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (triangleWireTerm q)) =
      ofRaw (ofThree (matrixTensor K q q q)) := by
  classical
  let e : ∀ i : Fin 3, (Fin q × Fin q) ≃ (ofThree (matrixTensor K q q q)).Leg i :=
    Fin.cons (Equiv.refl _) (Fin.cons (Equiv.refl _) (Fin.cons (Equiv.refl _) (fun i ↦ i.elim0)))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (show
    (if (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1
     then (1 : K) else 0) = _ from ?_)
  swap
  · unfold ofThree matrixTensor Tensor.matrixCoefficients
    congr 1
  simp only [Crossing.basisTensor]
  let s := ((x 0).1, (x 0).2, (x 1).2)
  have he (t : Fin q × Fin q × Fin q) : x = triangleWireTerm q t ↔
      (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1 ∧ t = s := by
    constructor
    · intro h
      subst x
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨h₁, h₂, h₃, rfl⟩
      funext i
      fin_cases i
      · rfl
      · exact Prod.ext h₁.symm rfl
      · exact Prod.ext h₂.symm h₃
  simp_rw [he]
  by_cases h₁ : (x 0).2 = (x 1).1 <;> by_cases h₂ : (x 1).2 = (x 2).1 <;>
    by_cases h₃ : (x 2).2 = (x 0).1 <;> simp [h₁, h₂, h₃]

/-- Evaluating the cyclic basis tensor is multiplication of all three wire values. -/
theorem triangleWire_value (K : Type*) [Field K] (q : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm q)) =
      φ.val (ofRaw (Raw.maskDiagonal K {0,1} (Fin q))) *
        φ.val (ofRaw (Raw.maskDiagonal K {1,2} (Fin q))) *
        φ.val (ofRaw (Raw.maskDiagonal K {2,0} (Fin q))) := by
  rw [coeffValue, triangleWire_class, ← ofRaw_ofThree_wire12, ← ofRaw_ofThree_wire23,
    ← ofRaw_ofThree_wire31]
  let ψ := rankFunctionalOfSpectrum φ
  change ψ.value (matrixTensor K q q q) = ψ.value (wire12 K q) * ψ.value (wire23 K q) *
    ψ.value (wire31 K q)
  rw [matrixTensor_eq_wireProduct, ψ.pullback_equiv, ψ.product, ψ.product]

/-- If the three-wire tensor of order `2r` yields a diagonal of dimension
`r²` geometrically, its three binary edge log prices sum to at least two. -/
theorem two_le_sum_binary_wire_logs {K : Type*} [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (hbound : ∀ r : ℕ, (r : ℝ≥0) ^ 2 ≤
      coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm (2 * r)))) :
    let D (i j : Fin 3) := Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ)
    2 ≤ D 0 1 + D 1 2 + D 2 0 := by
  let D (i j : Fin 3) (q : ℕ) := (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin q))) : ℝ)
  let b := Real.logb 2 (D 0 1 2) + Real.logb 2 (D 1 2 2) + Real.logb 2 (D 2 0 2)
  change 2 ≤ b
  have hb (n : ℕ) : 2 * (n : ℝ) ≤ b * (n+1) := by
    let r := 2 ^ n
    let q := 2 * r
    have hr : 0 < r := by positivity
    have hq : 0 < q := by positivity
    have h := hbound r
    rw [triangleWire_value] at h
    have h' : (r : ℝ)^2 ≤ D 0 1 q * D 1 2 q * D 2 0 q := by exact_mod_cast h
    have hpos (i j : Fin 3) : 0 < D i j q := by
      let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
      have hne := Raw.maskDiagonal_ne_zero (K := K) {i,j} (Finset.insert_nonempty _ _) (Fin q)
      have hone := φ.property.2.2.2.2 _ _ (show (1 : TensorClass.{0} (Fin 3) K) ≤ ofRaw (Raw.maskDiagonal K {i,j} (Fin q)) from
        Raw.one_restricts_of_nonzero _ hne)
      rw [φ.property.2.1] at hone
      exact_mod_cast zero_lt_one.trans_le hone
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h'
    have logr : Real.logb 2 r = n := by simp [r, Real.logb_pow]
    have logq : Real.logb 2 q = n+1 := by
      simp [q, Nat.cast_mul, Real.logb_mul, hr.ne', logr, add_comm]
    have scale (i j : Fin 3) : Real.logb 2 (D i j q) = Real.logb 2 (D i j 2) * (n+1) := by
      rw [← logq]
      exact maskDiagonal_log_price φ {i,j} (Finset.insert_nonempty _ _) hq
    rw [Real.logb_pow, logr, Real.logb_mul (mul_pos (hpos 0 1) (hpos 1 2)).ne' (hpos 2 0).ne',
      Real.logb_mul (hpos 0 1).ne' (hpos 1 2).ne', scale, scale, scale] at hlog
    simpa only [b, add_mul, Nat.cast_ofNat] using hlog
  by_contra! hsmall
  obtain ⟨n, hn⟩ := exists_nat_gt (b / (2-b))
  have := (div_lt_iff₀ (sub_pos.mpr hsmall)).mp hn
  linarith [hb n]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleSemiperimeter
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The triangle diagonal is bounded above by its semiperimeter

A common-label diagonal of dimension `r²` is geometrically extractable
from the three wires of dimension `2r`. Evaluating at the point of a
placement and letting the label dimension grow gives the inequality for
every field and all three points, including repeated points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical NNReal

section

open SiteTensor

/-- The three wire prices in a normalized point sum to at least two. -/
theorem two_le_sum_wire_logs (K : Type*) [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    let D (i j : Fin 3) := Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ)
    2 ≤ D 0 1 + D 1 2 + D 2 0 := by
  apply two_le_sum_binary_wire_logs φ
  intro r
  have h := triangleDiagonal_value_le K r φ
  change φ.val (ofRaw (Raw.diagonal (Fin 3) K (Fin r × Fin r))) ≤ _ at h
  rw [ofRaw_diagonal_eq_natCast] at h
  change normalizedSpectrum.toRingHom φ _ ≤ _ at h
  simpa [map_natCast, pow_two] using h

/-- The price of a triangle diagonal in any spectral space is at most half
the sum of its three wire distances. -/
theorem SpectralPlacementPrices.diagonal_triangle_le_half_perimeter {K X : Type*}
    [Field K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X) (a b c : X) :
    P.diagonal {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2 := by
  classical
  by_cases hab : a = b
  · subst b
    simp [P.diagonal_pair, dist_comm c a]
  by_cases hbc : b = c
  · subst c
    simp [P.diagonal_pair, dist_comm b a]
  by_cases hca : c = a
  · subst c
    rw [show ({a, b, a} : Finset X) = {a,b} by ext; simp; tauto, P.diagonal_pair]
    rw [dist_self, dist_comm b a]
    linarith
  let p : Fin 3 → X := ![a,b,c]
  have hp : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [p] at h; grind)
  let e : Fin 3 ↪ X := ⟨p,hp⟩
  obtain ⟨φ,d,hd,h⟩ := P.exists_point_diagonal_map e
  have hfull : P.diagonal {a,b,c} = d := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
    have he := h Finset.univ Finset.univ_nonempty
    rw [ofRaw_maskDiagonal_univ, ofRaw_diagonal_fin_eq_natCast] at he
    have hv := map_natCast (normalizedSpectrum.toRingHom φ) 2
    change φ.val (2 : TensorClass.{0} (Fin 3) K) = 2 at hv
    simpa [hu, Finset.map_insert, e, p, hv] using he
  have hedge (i j : Fin 3) :
      d * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ) =
        dist (p i) (p j) := by
    rw [← h {i,j} (by simp), Finset.map_insert, Finset.map_singleton, P.diagonal_pair]
    rfl
  have hm := mul_le_mul_of_nonneg_left (two_le_sum_wire_logs K φ) hd
  dsimp only at hm
  rw [mul_add, mul_add, hedge, hedge, hedge] at hm
  rw [hfull]
  change d * 2 ≤ dist a b + dist b c + dist c a at hm
  linarith

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PlaneCopying
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Copying a common basis label in the spectral plane

A label present on two legs can be appended at a third site at a cost bounded
by half the extra path length times the logarithm of its dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {K : Type*} [Field K]

/-- If the receiving site is the center of two opposite points, copying the
common label there has zero extra price. -/
theorem PlaneCopying.copy_midpoint {P : SpectralPlacementPrices K Plane} (hc : PlaneCopying P)
    {I : Type} [Fintype I] [Nonempty I] (T : Raw.{0} I K) (x : I → Plane) (σ : Fin 3 → I)
    {q : ℕ} (hq : 0 < q) (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ z, T.coeff z ≠ 0 → hA (z (σ 0)) = hB (z (σ 1)))
    (hopp : x (σ 1) = -x (σ 0)) (horig : x (σ 2) = 0) :
    P.price (T.appendLabel (σ 2) (Fin q) (fun z ↦ hA (z (σ 0)))) x ≤ P.price T x := by
  have h := hc T x σ hq hA hB hmatch
  have hd (v : Plane) : dist v (-v) = 2 * ‖v‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul]
    norm_num
  simpa only [hopp, horig, dist_zero_right, norm_neg, hd, ← two_mul, sub_self, zero_div,
    zero_mul, add_zero] using h

noncomputable local instance planeCopyingDecidableEq_rb705be_1 : DecidableEq Plane := Classical.decEq _
private theorem diagonal_price_three_le (P : SpectralPlacementPrices K Plane) (y : Fin 3 → Plane) :
    P.price (Raw.diagonal (Fin 3) K (Fin 2)) y ≤ (dist (y 0) (y 1) + dist (y 1) (y 2) +
      dist (y 0) (y 2)) / 2 := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [P.price_binaryDiagonal_eq, hu, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    dist_comm (y 0) (y 2)]
  exact P.diagonal_triangle_le_half_perimeter _ _ _


/-- The copying degeneration and the triangle semiperimeter upper bound
give formula (geo:copy) over every field and at every placement. -/
theorem planeCopying_of_spectralPrices (P : SpectralPlacementPrices K Plane) : PlaneCopying P := by
  intro I _ _ T x σ q hq hA hB hm
  apply (P.copyLabel_price_le T x σ hq hA hB hm).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (Real.logb_nonneg (by norm_num) (by exact_mod_cast hq))
  have h := diagonal_price_three_le P (x ∘ σ)
  simp only [Function.comp_apply] at h
  linarith

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CopyMove
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moving matching phase labels by copying

When a label at one index is determined by an index at a second position, it
can be copied to a third position and the old copy erased by a local map.
The row and column labels of a controlled phase admit two such moves.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J] [Field K]

/-- Erase the old index after its label has been appended at its destination.
The local coefficient sums have just one contributing tuple: all other old
coordinates are fixed by the output, and the appended label fixes the moved
coordinate by injectivity. -/
theorem move_restricts_appendLabel (T : Raw.{0} I K) (p q : I → J) (i₀ : I)
    (hagree : ∀ i, i ≠ i₀ → p i = q i) {D : Type} [Fintype D] (e : T.Leg i₀ ↪ D) :
    (T.group q).Restricts ((T.group p).appendLabel (q i₀) D
      (fun z ↦ e (z (p i₀) ⟨i₀, rfl⟩))) := by
  let S := (T.group p).appendLabel (q i₀) D (fun z ↦ e (z (p i₀) ⟨i₀,rfl⟩))
  let ok (j : J) (x : (T.group q).Leg j) (y : S.Leg j) : Prop :=
    (∀ i, i ≠ i₀ → ∀ (h : p i = j) (h' : q i = j), y.1 ⟨i,h⟩ = x ⟨i,h'⟩) ∧
    ∀ h : q i₀ = j, y.2 ⟨(),h⟩ = e (x ⟨i₀,h⟩)
  refine ⟨fun j x y ↦ if ok j x y then 1 else 0, fun x ↦ ?_⟩
  let v (i : I) := x (q i) ⟨i,rfl⟩
  let keep (j : J) : S.Leg j := (fun i ↦ v i.val, fun _ ↦ e (v i₀))
  have hok (j : J) : ok j (x j) (keep j) := by
    refine ⟨?_, ?_⟩
    · rintro i _ _ rfl
      rfl
    · rintro rfl
      rfl
  let matchLabel (y : ∀ j, S.Leg j) :=
    (y (q i₀)).2 ⟨(),rfl⟩ = e ((y (p i₀)).1 ⟨i₀,rfl⟩)
  have hcoeff (y : ∀ j, S.Leg j) : S.coeff y = if matchLabel y then
      T.coeff (fun i ↦ (y (p i)).1 ⟨i,rfl⟩) else 0 := rfl
  change T.coeff v = ∑ y : ∀ j, S.Leg j, S.coeff y * ∏ j, if ok j (x j) (y j) then 1 else 0
  have hprod (y : ∀ j, S.Leg j) : (∏ j, if ok j (x j) (y j) then (1 : K) else 0) =
      if ∀ j, ok j (x j) (y j) then 1 else 0 := Fintype.prod_boole
  simp_rw [hprod]
  rw [Finset.sum_eq_single keep]
  · rw [hcoeff, ite_eq_left (show matchLabel keep from rfl), ite_eq_left hok, mul_one]
  · intro y _ hy
    by_cases hm : matchLabel y
    · by_cases ho : ∀ j, ok j (x j) (y j)
      · exfalso
        apply hy
        have hlabel := (ho (q i₀)).2 rfl
        funext j
        apply Prod.ext
        · funext ⟨i, hi⟩
          subst j
          by_cases h : i = i₀
          · subst i
            exact e.injective (hm.symm.trans hlabel)
          · have transport (j : J) (hj : q i = j) : x j ⟨i,hj⟩ = v i := by
              subst j; rfl
            exact ((ho _).1 i h rfl (hagree i h).symm).trans (transport _ _)
        · funext ⟨_, hj⟩
          subst j
          exact hlabel
      · simp [ho]
    · simp [hcoeff, hm]
  · simp

/-- Copying a matching label between three positions and then forgetting the
old copy moves one basis-indexed register. The second endpoint is retained. -/
theorem PlaneCopying.move_matched {P : SpectralPlacementPrices K Plane} (hc : PlaneCopying P)
    (T : Raw.{0} I K) (a b : I) {d : ℕ} (hd : 0 < d) (e : T.Leg a ↪ Fin d)
    (e' : T.Leg b → Fin d) (hmatch : ∀ z, T.coeff z ≠ 0 → e (z a) = e' (z b))
    (u v : I → Plane) (hmove : ∀ i, i ≠ a → v i = u i) :
    P.price T v ≤ P.price T u +
      (dist (u a) (v a) + dist (u b) (v a) - dist (u a) (u b)) / 2 * Real.logb 2 d := by
  let p (i : I) : Option I := some i
  let q (i : I) : Option I := if i = a then none else some i
  let y (j : Option I) := j.elim (v a) u
  let σ : Fin 3 → Option I := ![some a, some b, none]
  let hA (z : (T.group p).Leg (σ 0)) := e (z ⟨a, rfl⟩)
  let hB (z : (T.group p).Leg (σ 1)) := e' (z ⟨b, rfl⟩)
  have ho : y ∘ p = u := rfl
  have hn : y ∘ q = v := by
    funext i
    by_cases hi : i = a <;> simp [q,y,hi,hmove]
  have h₁ := hc (T.group p) y σ hd hA hB (fun z ht ↦
    hmatch (fun i ↦ z (p i) ⟨i,rfl⟩) ht)
  have hloc := move_restricts_appendLabel T p q a (fun i hi ↦ by simp [p,q,hi]) e
  have h₂ := placed_price_mono P y hloc
  have hq : q a = none := by simp [q]
  rw [hq] at h₂
  rw [show y (σ 0) = u a from rfl, show y (σ 1) = u b from rfl,
    show y (σ 2) = v a from rfl] at h₁
  calc
    P.price T v = P.price (T.group q) y := by simpa only [hn] using P.group T q y
    _ ≤ P.price (T.group p) y + _ := h₂.trans h₁
    _ = _ := by rw [← P.group T p y, ho]

variable {G : Type} [Fintype G] [Nonempty G]

/-- The long-move copying estimate for the phase tensor of a square matrix.
Its row and column indices each have `card G` labels. -/
theorem fourierPhasePrice_longMove {P : SpectralPlacementPrices K Plane} (hc : PlaneCopying P)
    (M : Matrix G G K) (A B A' B' X Y : Plane) :
    fourierPhasePrice P M ![X, Y, A', B'] ≤ fourierPhasePrice P M ![A, B, A', B'] +
      Real.logb 2 (Fintype.card G) / 2 *
        (‖X-A‖ + ‖X-A'‖ - ‖A-A'‖ + ‖Y-B‖ + ‖Y-B'‖ - ‖B-B'‖) := by
  let e := Fintype.equivFin G
  have hmatch (z : ∀ i, (phaseRaw M).Leg i) (hz : (phaseRaw M).coeff z ≠ 0) :
      z 0 = z 2 ∧ z 1 = z 3 := by
    by_contra h
    apply hz
    rw [phaseRaw_coeff M z]
    exact ite_eq_right (fun h' ↦ False.elim (h h'))
  have hr := hc.move_matched (phaseRaw M) 0 2 Fintype.card_pos e.toEmbedding e
    (fun z hz ↦ congrArg e (hmatch z hz).1) ![A,B,A',B'] ![X,B,A',B']
    (fun i hi ↦ by fin_cases i <;> simp_all)
  have hd := hc.move_matched (phaseRaw M) 1 3 Fintype.card_pos e.toEmbedding e
    (fun z hz ↦ congrArg e (hmatch z hz).2) ![X,B,A',B'] ![X,Y,A',B']
    (fun i hi ↦ by fin_cases i <;> simp_all)
  change P.price (phaseRaw M) ![X,B,A',B'] ≤ P.price (phaseRaw M) ![A,B,A',B'] +
    (dist A X + dist A' X - dist A A') / 2 * Real.logb 2 (Fintype.card G) at hr
  change P.price (phaseRaw M) ![X,Y,A',B'] ≤ P.price (phaseRaw M) ![X,B,A',B'] +
    (dist B Y + dist B' Y - dist B B') / 2 * Real.logb 2 (Fintype.card G) at hd
  change P.price (phaseRaw M) _ ≤ P.price (phaseRaw M) _ + _
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
  rw [dist_comm X A, dist_comm X A', dist_comm Y B, dist_comm Y B']
  linarith only [hr, hd]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_SwapPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four-leg tensor of a weighted swap

The extra basis coordinate at the center records the pair of output
labels. When these two labels have been copied there, a single local
functional changes all nonzero swap weights to one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {G : Type} {K : Type*} [Field K] [Fintype G]

theorem swapRaw_coeff (w : G × G → K) (z : ∀ i, phaseLeg G G i) :
    (swapRaw w).coeff z = weightedSwapEntry w (z 0) (z 1) (z 2) (z 3) := rfl

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_SwapWeights
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Price of the unweighted swap

The swap of two independent registers is the product of identity wires from
the first input to the second output and from the second input to the first
output. Its price therefore counts these two distances with the logarithm of
the register dimension as their common weight.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {G : Type} [Fintype G]

/-- On the four legs `(input row, input column, output row, output column)`
the plain swap is equivalent to the product of the two crossing identity wires. -/
theorem swapRaw_one_equivalent :
    (swapRaw (fun _ : G × G ↦ (1 : K))).Equivalent
      ((Raw.maskDiagonal K ({0,3} : Finset (Fin 4)) G).mul
        (Raw.maskDiagonal K ({1,2} : Finset (Fin 4)) G)) := by
  let A : Finset (Fin 4) := {0,3}
  let B : Finset (Fin 4) := {1,2}
  let four {F : Fin 4 → Type} (a : F 0) (b : F 1) (c : F 2) (d : F 3) : ∀ i, F i :=
    Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i ↦ i.elim0))))
  let e := four (F := fun i ↦ phaseLeg G G i ≃ MaskLeg A G i × MaskLeg B G i)
    (leftWireLeg (A := A) (B := B) (i := 0) (by decide) (by decide))
    (rightWireLeg (A := A) (B := B) (i := 1) (by decide) (by decide))
    (rightWireLeg (A := A) (B := B) (i := 2) (by decide) (by decide))
    (leftWireLeg (A := A) (B := B) (i := 3) (by decide) (by decide))
  apply Raw.reindex_equivalent e
  intro z
  change weightedSwapEntry (fun _ : G × G ↦ (1 : K)) (z 0) (z 1) (z 2) (z 3) =
    (Raw.maskDiagonal K A G).coeff (fun i ↦ (e i (z i)).1) *
    (Raw.maskDiagonal K B G).coeff (fun i ↦ (e i (z i)).2)
  rw [Raw.maskDiagonal_coeff_at (K := K) A (i₀ := 0) (by decide),
      Raw.maskDiagonal_coeff_at (K := K) B (i₀ := 1) (by decide)]
  have hA : (∀ i (h : i ∈ A), (e i (z i)).1 h = (e 0 (z 0)).1 (by decide)) ↔ z 0 = z 3 := by
    constructor
    · exact fun h ↦ (h 3 (by decide)).symm
    · intro h i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rfl
      · obtain rfl := Finset.mem_singleton.mp hi
        exact h.symm
  have hB : (∀ i (h : i ∈ B), (e i (z i)).2 h = (e 1 (z 1)).2 (by decide)) ↔ z 1 = z 2 := by
    constructor
    · exact fun h ↦ (h 2 (by decide)).symm
    · intro h i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rfl
      · obtain rfl := Finset.mem_singleton.mp hi
        exact h.symm
  simp [weightedSwapEntry, hA, hB, ite_and]
  change (if (z 0 : G) = z 3 then if (z 1 : G) = z 2 then (1 : K) else 0 else 0) =
    (if (z 1 : G) = z 2 then if (z 0 : G) = z 3 then (1 : K) else 0 else 0)
  split_ifs <;> rfl

variable {X : Type} [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- The arbitrary-dimensional identity wire costs its length times the base-two
logarithm of the label dimension, including coincident endpoints. -/
theorem placed_wire_price [Nonempty G] (x : Fin 2 → X) :
    P.price (Raw.diagonal (Fin 2) K G) x = dist (x 0) (x 1) * Real.logb 2 (Fintype.card G) := by
  rw [← P.wire x]
  rcases placed_price_normalized_or_collapsed P x with hc | ⟨φ,c,_,he⟩
  · simp only [hc, zero_mul]
  · simp only [he, rawLogPrice, ofRaw_diagonal_eq_natCast]
    have hcast (n : ℕ) : φ.val (n : TensorClass.{0} (Fin 2) K) = n := map_natCast (normalizedSpectrum.toRingHom φ) n
    rw [hcast, hcast]
    push_cast
    norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- Two-site support in an ambient list, including repeated placement points. -/
theorem placed_pair_mask_price {I : Type} [DecidableEq I] [Fintype I] [Nonempty I] [Nonempty G]
    (x : I → X) {a b : I} (hab : a ≠ b) :
    P.price (Raw.maskDiagonal K {a,b} G) x = dist (x a) (x b) * Real.logb 2 (Fintype.card G) := by
  let σ : Fin 2 ↪ I := ⟨![a,b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab, hab.symm]⟩
  have hs (i) : i ∈ ({a,b} : Finset I) ↔ ∃ j, σ j = i := by
    rw [Fin.exists_fin_two]
    change i ∈ ({a,b} : Finset I) ↔ a = i ∨ b = i
    simp only [Finset.mem_insert, Finset.mem_singleton, eq_comm]
  rw [← placed_price_class_eq P x (Raw.ofRaw_group_diagonal_eq_mask σ {a,b} hs G), ← P.group,
    placed_wire_price]
  rfl

/-- Exact price of the plain swap on any placement of four sites. -/
theorem swapRaw_one_price [Nonempty G] (x : Fin 4 → X) :
    P.price (swapRaw (fun _ : G × G ↦ (1 : K))) x =
      (dist (x 0) (x 3) + dist (x 1) (x 2)) * Real.logb 2 (Fintype.card G) := by
  rw [placed_price_class_eq P x (ofRaw_eq_iff.mpr swapRaw_one_equivalent),
    placed_price_mul P x _ _ (Raw.maskDiagonal_ne_zero _ (Finset.insert_nonempty ..) G)
      (Raw.maskDiagonal_ne_zero _ (Finset.insert_nonempty ..) G), add_mul]
  exact congrArg₂ (· + ·) (placed_pair_mask_price (G := G) P x (by decide : (0 : Fin 4) ≠ 3))
    (placed_pair_mask_price (G := G) P x (by decide : (1 : Fin 4) ≠ 2))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_SwapReweight
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reweighting two copied swap labels at a common site -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {I G : Type} {K : Type*} [Field K] [Fintype I] [Fintype G]

/-- Erasing the central leg with a functional is an actual tensor restriction,
including when the other four sites are subsequently identified. -/
theorem centralLabel_contracts (T : Raw.{0} I K) (C : Type) [Fintype C]
    (a : C → K) (b : C → (∀ i, T.Leg i) → K)
    (h : ∀ z, T.coeff z = ∑ j, b j z * a j) :
    (T.group some).Restricts (withCentralLabel T.Leg C b) := by
  classical
  let _ : DecidableEq (Option I) := Classical.decEq _
  let W := withCentralLabel T.Leg C b
  let A (i : Option I) : (T.group some).Leg i → W.Leg i → K :=
    match i with
    | none => fun _ z ↦ a z
    | some i => fun t z ↦ if z = t ⟨i,rfl⟩ then 1 else 0
  refine ⟨A, fun x ↦ ?_⟩
  let z : ∀ i, T.Leg i := fun i ↦ x (some i) ⟨i,rfl⟩
  let e := Equiv.piOptionEquivProd (β := W.Leg)
  change T.coeff z = _
  rw [h]
  trans ∑ y : C × (∀ i, T.Leg i), W.coeff (e.symm y) * ∏ i, A i (x i) (e.symm y i)
  swap
  · exact Fintype.sum_equiv e.symm
      (fun y ↦ W.coeff (e.symm y) * ∏ i, A i (x i) (e.symm y i))
      (fun y ↦ W.coeff y * ∏ i, A i (x i) (y i)) (fun _ ↦ rfl)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  change b j z * a j = ∑ y : ∀ i, T.Leg i, b j y * ∏ i, A i (x i) (e.symm (j,y) i)
  simp only [Fintype.prod_option]
  change b j z * a j = ∑ y : ∀ i, T.Leg i, b j y *
    ((a j) * ∏ i, (if y i = z i then (1:K) else 0))
  simp [Fintype.prod_boole, ← funext_iff, mul_ite]

/-- A nonzero local multiplier on the copied labels can erase the weights. -/
theorem unweightedSwap_restricts_copied (w : G × G → Kˣ) :
    ((swapRaw (fun _ : G × G ↦ (1:K))).group some).Restricts
      (copiedSwapRaw (fun j ↦ (w j : K))) := by
  apply centralLabel_contracts _ (G × G) (fun j ↦ ((w j : K)⁻¹))
  intro x
  let x₀ : G := x 0
  let x₁ : G := x 1
  let x₂ : G := x 2
  let x₃ : G := x 3
  have h (z₀ z₁ z₂ z₃ : G) :
      weightedSwapEntry (fun _ : G × G ↦ (1 : K)) z₀ z₁ z₂ z₃ =
      ∑ j : G × G, @ite K (j = (z₂,z₃)) (Classical.propDecidable _)
        (weightedSwapEntry (fun k ↦ (w k : K)) z₀ z₁ z₂ z₃) 0 * (w j : K)⁻¹ := by
    by_cases hz : z₀ = z₃ ∧ z₁ = z₂ <;> simp [weightedSwapEntry, hz, ite_mul]
  exact h x₀ x₁ x₂ x₃

/-- At the intersection of two diameter wires, deleting nonzero weights costs
at most the price of making copies of their labels at the intersection. -/
theorem unweightedSwap_price_le_copied (P : SpectralPlacementPrices K Plane)
    (w : G × G → Kˣ) (x : Fin 4 → Plane) (O : Plane) :
    P.price (swapRaw (fun _ : G × G ↦ (1:K))) x ≤
      P.price (copiedSwapRaw fun j ↦ (w j : K)) (fun j ↦ j.elim O x) := by
  let y (j : Option (Fin 4)) := j.elim O x
  calc
    _ = P.price ((swapRaw (fun _ : G × G ↦ (1:K))).group some) y := P.group _ some y
    _ ≤ _ := placed_price_mono P y (unweightedSwap_restricts_copied w)

/-- At a placement on two diameters, free copying of the matching labels to
the common center gives the lower bound by the price of the two wires. -/
theorem weightedSwap_diameter_lower [Nonempty G] (P : SpectralPlacementPrices K Plane)
    (w : G × G → Kˣ) {p r : Plane} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (hcopy : P.price (copiedSwapRaw fun j ↦ (w j : K))
        (fun j ↦ j.elim 0 (![p,r,-r,-p] : Fin 4 → Plane)) ≤
      P.price (swapRaw fun j ↦ (w j : K)) ![p,r,-r,-p]) :
    4 * Real.logb 2 (Fintype.card G) ≤ P.price (swapRaw fun j ↦ (w j : K)) ![p,r,-r,-p] := by
  have h := (unweightedSwap_price_le_copied P w ![p,r,-r,-p] 0).trans hcopy
  rw [swapRaw_one_price] at h
  change (dist p (-p) + dist r (-r)) * _ ≤ _ at h
  have he (v : Plane) (hv : ‖v‖ = 1) : dist v (-v) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, hv]
    norm_num
  simpa only [he _ hp, he _ hr, show (2:ℝ)+2=4 by norm_num] using h

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CopySwapCoordinates
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates of the two successive label copies on a weighted swap -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {G : Type} [Fintype G] {K : Type*} [Field K]

/-- Reindexing the two appended central coordinates recovers the copied swap. -/
theorem secondSwapCopy_equivalent (w : G × G → K) :
    (secondSwapCopy w).Equivalent (copiedSwapRaw w) := by
  apply Raw.reindex_equivalent (swapCopyLegEquiv w)
  intro x
  let z (i : Fin 4) := (x (some i)).1.1 ⟨i,rfl⟩
  let e := Fintype.equivFin G
  let a := (x none).2 ⟨(),rfl⟩
  let b := (x none).1.2 ⟨(),rfl⟩
  have agree (u v : G) (c : K) :
      (@ite K (a = e u) (Classical.propDecidable _)
        (@ite K (b = e v) (Classical.propDecidable _) c 0) 0) =
      @ite K ((e.symm a, e.symm b) = (u,v)) (Classical.propDecidable _) c 0 := by
    simp only [Prod.mk.injEq, Equiv.symm_apply_eq]
    by_cases ha : a = e u <;> simp [ha]
  exact agree (z 2) (z 3) ((swapRaw w).coeff z)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CopySwap
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Copying both swap labels to the center

The first and fourth legs share a label across the first diameter. Copying it
does not affect the label shared across the second diameter. A local change of
basis at the center then identifies the two copies with the ordered output pair.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {G : Type} [Fintype G] {K : Type*} [Field K]

private theorem swapRaw_support (w : G × G → K) (z : ∀ i, phaseLeg G G i)
    (hz : (swapRaw w).coeff z ≠ 0) : (z 0 : G) = z 3 ∧ (z 1 : G) = z 2 := by
  rw [swapRaw_coeff] at hz
  unfold weightedSwapEntry at hz
  split at hz
  · assumption
  · contradiction

/-- At the intersection of the two diameters, the pair of output labels
can both be copied to the central leg at zero extra price. -/
theorem copiedSwap_price_le (P : SpectralPlacementPrices K Plane) (hc : PlaneCopying P)
    (w : G × G → K) (p r : Plane) :
    P.price (copiedSwapRaw w) (fun j ↦ j.elim 0 (![p,r,-r,-p] : Fin 4 → Plane)) ≤
      P.price (swapRaw w) ![p,r,-r,-p] := by
  cases isEmpty_or_nonempty G with
  | inl =>
    have h₁ : (copiedSwapRaw w).coeff = 0 := funext fun z ↦ isEmptyElim (α := G) (z (some 0) : G)
    have h₂ : (swapRaw w).coeff = 0 := funext fun z ↦ isEmptyElim (α := G) (z 0 : G)
    rw [P.zero_tensor _ h₁, P.zero_tensor _ h₂]
  | inr =>
    let x : Fin 4 → Plane := ![p,r,-r,-p]
    let y (i : Option (Fin 4)) := i.elim 0 x
    let σ : Fin 3 → Option (Fin 4) := ![some 3, some 0, none]
    let τ : Fin 3 → Option (Fin 4) := ![some 2, some 1, none]
    let e := Fintype.equivFin G
    have h₁ : P.price (firstSwapCopy w) y ≤ P.price ((swapRaw w).group some) y := by
      apply hc.copy_midpoint ((swapRaw w).group some) y σ Fintype.card_pos (thirdSwapLabel w)
        (fun b ↦ e (b ⟨0,rfl⟩))
      · intro z hz
        have he := swapRaw_support w (fun i ↦ z (some i) ⟨i,rfl⟩) hz
        exact congrArg e he.1.symm
      · change p = - -p
        simp
      · rfl
    have h₂ : P.price (secondSwapCopy w) y ≤ P.price (firstSwapCopy w) y := by
      apply hc.copy_midpoint (firstSwapCopy w) y τ Fintype.card_pos (secondSwapLabel w)
        (fun b ↦ e (b.1 ⟨1,rfl⟩))
      · intro z hz
        let old (i : Option (Fin 4)) := (z i).1
        have hold : ((swapRaw w).group some).coeff old ≠ 0 := by
          intro h
          apply hz
          change @ite K _ (Classical.propDecidable _) (((swapRaw w).group some).coeff old) 0 = 0
          rw [h, ite_self]
        have he := swapRaw_support w (fun i ↦ old (some i) ⟨i,rfl⟩) hold
        exact congrArg e he.2.symm
      · change r = - -r
        simp
      · rfl
    calc
      _ = P.price (secondSwapCopy w) y :=
        placed_price_class_eq P y (ofRaw_eq_iff.mpr (secondSwapCopy_equivalent w)).symm
      _ ≤ P.price ((swapRaw w).group some) y := h₂.trans h₁
      _ = _ := (P.group _ some y).symm

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseCommonLabels
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Construction of a phase from two shared triangle labels

The fifth site receives both labels and evaluates the coefficient `M x y`.
The four terminal maps keep the two prescribed copies of each label. Grouping
permits the center to coincide with any terminal.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} {O I : Type} [Field K] [Fintype O] [Fintype I]

/-- The four-site phase padded by a trivial center is a restriction of the two
three-site common diagonals in their indicated local formats. -/
theorem phase_restricts_triangle_labels (M : Matrix O I K) :
    ((phaseRaw M).group Fin.castSucc).Restricts
      (((Raw.diagonal (Fin 3) K O).group rowTriangle).mul
        ((Raw.diagonal (Fin 3) K I).group colTriangle)) := by
  let T : Raw (Fin 5) K := ⟨PairLeg O I, inferInstance, Crossing.basisTensor pairTerm⟩
  have hprod : ofRaw T = ofRaw ((Raw.diagonal (Fin 3) K O).group rowTriangle) *
      ofRaw ((Raw.diagonal (Fin 3) K I).group colTriangle) := by
    rw [Raw.ofRaw_group_diagonal_eq_mask rowTriangle rows (by decide),
      Raw.ofRaw_group_diagonal_eq_mask colTriangle cols (by decide)]
    exact basisTensor_eq_maskDiagonal_mul rows cols pairTerm (fun _ ↦ Equiv.refl _) (fun _ _ _ ↦ rfl)
  apply ofRaw_le_iff.mp
  rw [ofRaw_mul, ← hprod]
  apply ofRaw_le_iff.mpr
  apply (Crossing.restriction_basisTensor_iff (pairTerm (O := O) (I := I)) _).mpr
  let G := (phaseRaw M).group Fin.castSucc
  let mat : ∀ j, G.Leg j → PairLeg O I j → K := five
    (fun r y ↦ if r ⟨0,rfl⟩ = y.1 (by decide) then 1 else 0)
    (fun r y ↦ if r ⟨1,rfl⟩ = y.2 (by decide) then 1 else 0)
    (fun r y ↦ if r ⟨2,rfl⟩ = y.1 (by decide) then 1 else 0)
    (fun r y ↦ if r ⟨3,rfl⟩ = y.2 (by decide) then 1 else 0)
    (fun _ y ↦ M (y.1 (by decide)) (y.2 (by decide)))
  refine ⟨mat, fun x ↦ ?_⟩
  let u : O := x 0 ⟨0,rfl⟩
  let v : I := x 1 ⟨1,rfl⟩
  let u' : O := x 2 ⟨2,rfl⟩
  let v' : I := x 3 ⟨3,rfl⟩
  change (phaseRaw M).coeff (fun i ↦ x i.castSucc ⟨i,rfl⟩) = _
  apply (phaseRaw_coeff M (fun i ↦ x i.castSucc ⟨i,rfl⟩)).trans
  change phaseEntry M u v u' v' = _
  rw [Fintype.sum_prod_type]
  rw [← phaseEntry_common_labels]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change _ = (if u = o then 1 else 0) * ((if v = i then 1 else 0) *
    ((if u' = o then 1 else 0) * ((if v' = i then 1 else 0) * M o i)))
  ring

private theorem triangle_diagonal_ne_zero (A : Type) [Fintype A] [Nonempty A] :
    (Raw.diagonal (Fin 3) K A).coeff ≠ 0 := by
  intro h
  have hh := congrFun h (fun _ ↦ Classical.arbitrary A)
  change (Raw.diagonal (Fin 3) K A).coeff _ = 0 at hh
  rw [Raw.diagonal_coeff_at (0 : Fin 3)] at hh
  simp at hh

/-- Sharing the two labels over triangles meeting at the origin yields the
common-label upper bound, also when some of the terminal positions coincide. -/
theorem phaseCommonLabel_le (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (S : Finset Plane) (hS : S.Nonempty), P.diagonal S = meanWidth S hS)
    (M : Matrix O I K) (hcard : Fintype.card I = Fintype.card O) (x : Fin 4 → Plane) :
    fourierPhasePrice P M x ≤ Real.logb 2 (Fintype.card O) / 2 *
      (dist (x 0) (x 2) + ‖x 0‖ + ‖x 2‖ + dist (x 1) (x 3) + ‖x 1‖ + ‖x 3‖) := by
  by_cases hn : Fintype.card O = 0
  · have hM : M = 0 := funext fun o ↦ (Fintype.card_eq_zero_iff.mp hn).false o |>.elim
    have hzero : (phaseRaw M).coeff = 0 := not_not.mp fun h ↦ phaseRaw_coeff_ne_zero.mp h hM
    simp [fourierPhasePrice, hn, P.zero_tensor _ hzero]
  let : Nonempty O := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
  let : Nonempty I := Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.pos_of_ne_zero hn)
  let sites : Fin 5 → Plane := Fin.lastCases 0 x
  have hsite : sites ∘ Fin.castSucc = x := by funext i; simp [sites]
  have hrow : sites ∘ rowTriangle = ![x 0,x 2,0] := by funext i; fin_cases i <;> rfl
  have hcol : sites ∘ colTriangle = ![x 1,x 3,0] := by funext i; fin_cases i <;> rfl
  have hr := ((Raw.diagonal (Fin 3) K O).group_ne_zero_iff rowTriangle).2 (triangle_diagonal_ne_zero O)
  have hc := ((Raw.diagonal (Fin 3) K I).group_ne_zero_iff colTriangle).2 (triangle_diagonal_ne_zero I)
  have h := placed_price_mono P sites (phase_restricts_triangle_labels M)
  rw [placed_price_mul P sites _ _ hr hc, ← P.group, ← P.group, ← P.group,
    hsite, hrow, hcol, triangle_label_price P hflat, triangle_label_price P hflat, hcard] at h
  simp only [dist_zero_right] at h
  exact h.trans_eq (by ring)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Force
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First-phase forces of a weighted swap

Positions and forces are ordered by input labels `A,B` and output labels
`A',B'`. A normalized force has been divided by the common leg capacity
`m = log₂ N`. The saturation and disk arguments use only real Euclidean
geometry and the two force properties of grouped, contracted tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem half_eq_of_sum_unit {u v : E} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2)
    (hsum : ‖u + v‖ = 1) : u = v := by
  have htri := norm_add_le u v
  exact eq_of_norm_eq_of_norm_add_eq (by linarith) (by linarith)

/-- A diameter-one disk through both `0` and a unit vector `u` must
be centered at `u/2`. -/
theorem InDiameterOneDisk.dist_half_le {u v : E} (h : InDiameterOneDisk u v)
    (hu : ‖u‖ = 1) : ‖v - (1 / 2 : ℝ) • u‖ ≤ 1 / 2 := by
  obtain ⟨c, hc, huc, hvc⟩ := h
  have hc' := half_eq_of_sum_unit hc huc (by simpa using hu)
  have heq : c = (1 / 2 : ℝ) • u := by
    calc
      c = (1 / 2 : ℝ) • (c + c) := by module
      _ = (1 / 2 : ℝ) • u := by
        conv_lhs => arg 2; right; rw [hc']
        simp
  simpa only [← heq] using hvc

/-- The internal forces of both phase tensors coincide with `(p+r)/2`.
The first disk is the grouping `A,A',(B,B')`, and the second is the grouping
`B',B,(A,A')`. -/
theorem internal_forces_eq_half {p r a b : E} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (hsum : a + b = p + r) (h₁ : InDiameterOneDisk p (p - a))
    (h₂ : InDiameterOneDisk (-p) (b - p)) :
    a = (1 / 2 : ℝ) • (p + r) ∧ b = (1 / 2 : ℝ) • (p + r) := by
  have ha := h₁.dist_half_le hp
  have hb := h₂.dist_half_le (by simpa using hp)
  rw [show p - a - (1 / 2 : ℝ) • p = -(a - (1 / 2 : ℝ) • p) by module, norm_neg] at ha
  rw [show b - p - (1 / 2 : ℝ) • (-p) = b - (1 / 2 : ℝ) • p by module] at hb
  have hab := half_eq_of_sum_unit ha hb (by
    rw [show a - (1 / 2 : ℝ) • p + (b - (1 / 2 : ℝ) • p) = (a + b) - p by module, hsum]
    simpa using hr)
  have heq : a = b := by simpa only [sub_left_inj] using hab
  subst b
  have half : a = (1 / 2 : ℝ) • (p + r) := by rw [← hsum]; module
  exact ⟨half, half⟩

/-- Each one of the four boundary forces in a saturated weighted swap must
point in the assigned unit direction. -/
theorem boundary_force_eq_of_saturated {g d : Fin 4 → E}
    (hg : ∀ i, ‖g i‖ ≤ 1) (hd : ∀ i, ‖d i‖ = 1)
    (hs : 4 ≤ ∑ i, ⟪g i, d i⟫_ℝ) : g = d := by
  have hle i : ⟪g i, d i⟫_ℝ ≤ 1 := by
    simpa [hd i] using (real_inner_le_norm (g i) (d i)).trans (mul_le_mul_of_nonneg_right
      (hg i) (norm_nonneg (d i)))
  funext i
  have heq : ⟪g i, d i⟫_ℝ = 1 := by
    have hpos j : 0 ≤ 1 - ⟪g j, d j⟫_ℝ := sub_nonneg.mpr (hle j)
    have hsingle := Finset.single_le_sum (f := fun j ↦ 1 - ⟪g j, d j⟫_ℝ)
      (fun j _ ↦ hpos j) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at hsingle
    simp at hsingle
    linarith [hle i]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real (g i) (d i)
  rw [hd i, heq] at h
  nlinarith [sq_le_sq₀ (norm_nonneg (g i)) zero_le_one |>.mpr (hg i),
    norm_nonneg (g i - d i)]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_ForceSupport
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Attainment and linear representation of spectral forces -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators
open Submodule

theorem SublinearPrice.zero {V : Type*} [AddCommGroup V] [Module ℝ V] {h : V → ℝ}
    (hs : SublinearPrice h) : h 0 = 0 := by simpa using hs.hom 0 (by norm_num) 0

/-- Hahn–Banach provides a supporting linear functional at any nonzero placement. -/
theorem SublinearPrice.exists_support {V : Type*} [AddCommGroup V] [Module ℝ V] {h : V → ℝ}
    (hs : SublinearPrice h) {u : V} (hu : u ≠ 0) :
    ∃ L : V →ₗ[ℝ] ℝ, L u = h u ∧ ∀ v, L v ≤ h v := by
  let L : V →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton u (h u) hu
  have hbound (v : L.domain) : L v ≤ h v := by
    obtain ⟨t, ht⟩ := mem_span_singleton.mp (show (v : V) ∈ ℝ ∙ u from v.2)
    obtain ⟨v, hv⟩ := v
    dsimp at ht
    subst v
    rw [show L ⟨t • u, hv⟩ = t * h u from LinearPMap.mkSpanSingleton'_apply ..]
    change t * h u ≤ h (t • u)
    rcases le_or_gt 0 t with ht | ht
    · rw [hs.hom _ ht]
    · have hop := hs.add_le u (-u)
      rw [add_neg_cancel, hs.zero] at hop
      rw [show t • u = (-t) • (-u) by simp, hs.hom _ (by linarith)]
      nlinarith [mul_nonneg (neg_nonneg.mpr ht.le) hop]
  obtain ⟨f, hext, hf⟩ := exists_extension_of_le_sublinear L h
    (fun t ht ↦ hs.hom t ht.le) hs.add_le hbound
  refine ⟨f, ?_, hf⟩
  exact (hext ⟨u, mem_span_singleton_self u⟩).trans (LinearPMap.mkSpanSingleton_apply ℝ ℝ hu (h u))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Each linear functional on the finite product of position spaces is a tuple
of Euclidean forces. -/
theorem exists_inner_tuple {ι : Type*} [Fintype ι] (L : (ι → E) →ₗ[ℝ] ℝ) :
    ∃ g : ι → E, ∀ x, L x = ∑ i, ⟪g i, x i⟫_ℝ := by
  classical
  let f (i : ι) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (L.comp (LinearMap.single ℝ (fun _ : ι ↦ E) i))
  let g i := (InnerProductSpace.toDual ℝ E).symm (f i)
  refine ⟨g, fun x ↦ ?_⟩
  have heq i (v : E) : ⟪g i, v⟫_ℝ = L (Pi.single i v) := by
    change (InnerProductSpace.toDual ℝ E (g i)) v = _
    rw [show InnerProductSpace.toDual ℝ E (g i) = f i from
      (InnerProductSpace.toDual ℝ E).apply_symm_apply _]
    rfl
  simp only [heq, ← map_sum, Finset.univ_sum_single]

/-- The bound on the price of a one-leg move bounds the norm of each force
at an attaining placement. -/
theorem exists_attaining_normalized_force {h : (Fin 4 → E) → ℝ}
    (hs : SublinearPrice h) {m : ℝ} (hm : 0 < m)
    (hleg : ∀ (i : Fin 4) (v : E), h (Pi.single i v) ≤ m * ‖v‖)
    {u : Fin 4 → E} (hu : u ≠ 0) :
    ∃ g : Fin 4 → E, (∀ i, ‖g i‖ ≤ 1) ∧
      m * (∑ i, ⟪g i, u i⟫_ℝ) = h u ∧ IsNormalizedForce m h g := by
  obtain ⟨L, hL, hsup⟩ := hs.exists_support hu
  obtain ⟨a, ha⟩ := exists_inner_tuple L
  let g i := m⁻¹ • a i
  have hg x : m * (∑ i, ⟪g i, x i⟫_ℝ) = L x := by
    rw [ha]
    simp [g, real_inner_smul_left, ← Finset.mul_sum, hm.ne']
  refine ⟨g, fun i ↦ ?_, (hg _).trans hL, fun x ↦ (hg x).le.trans (hsup x)⟩
  have h := (hg (Pi.single i (g i))).le.trans ((hsup _).trans (hleg _ _))
  have heq : (∑ j, ⟪g j, (Pi.single i (g i) : Fin 4 → E) j⟫_ℝ) = ‖g i‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  rw [heq] at h
  have hh := (mul_le_mul_iff_right₀ hm).mp h
  nlinarith [norm_nonneg (g i)]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_ForceLift
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lifting a force through a two-phase contraction

Hahn–Banach extends the boundary force from pairs of placements agreeing
on both internal wires. Testing the extended functional on one phase at a
time gives forces for both phases, and testing on glued legs gives cancellation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_scaled_inner_tuple (m : ℝ) (hm : 0 < m) (L : Placement E →ₗ[ℝ] ℝ) :
    ∃ k : Fin 4 → E, ∀ x, L x = m * ∑ i, ⟪k i, x i⟫_ℝ := by
  obtain ⟨g, hg⟩ := exists_inner_tuple L
  refine ⟨fun i ↦ m⁻¹ • g i, fun x ↦ ?_⟩
  simp [hg, real_inner_smul_left, ← Finset.mul_sum, hm.ne']

/-- The force-lifting property for two phases follows from the price bound for
contracting co-located legs and from sublinearity of the constituent prices. -/
theorem lift_two_phase_force {m : ℝ} (hm : 0 < m)
    {T H D : (Fin 4 → E) → ℝ} (hH : SublinearPrice H) (hD : SublinearPrice D)
    (hwire : ∀ A B U V C F, T ![A,B,C,F] ≤ H ![A,B,U,V] + D ![U,V,C,F])
    {g : Fin 4 → E} (hg : IsNormalizedForce m T g) :
    ∃ a b : E, IsNormalizedForce m H ![g 0,g 1,-a,-b] ∧
      IsNormalizedForce m D ![a,b,g 2,g 3] := by
  let L := (boundaryLinear m g).toPMap (glued E)
  let P := fun z : Placement E × Placement E ↦ H z.1 + D z.2
  have hsub : SublinearPrice P := by
    constructor
    · intro t ht x
      exact (congrArg₂ (·+·) (hH.hom t ht x.1) (hD.hom t ht x.2)).trans (mul_add ..).symm
    · intro x y
      dsimp [P]
      linarith [hH.add_le x.1 y.1, hD.add_le x.2 y.2]
  have hdom (z : L.domain) : L z ≤ P z := by
    obtain ⟨⟨u,v⟩, huv⟩ := z
    change u 2 = v 0 ∧ u 3 = v 1 at huv
    change m * (∑ i, ⟪g i, boundary (u,v) i⟫_ℝ) ≤ H u + D v
    have h := (hg _).trans (hwire (u 0) (u 1) (u 2) (u 3) (v 2) (v 3))
    have h₁ : ![u 0,u 1,u 2,u 3] = u := by funext i; fin_cases i <;> rfl
    have h₂ : ![u 2,u 3,v 2,v 3] = v := by
      rw [huv.1, huv.2]; funext i; fin_cases i <;> rfl
    simpa only [boundary, h₁, h₂] using h
  obtain ⟨K, hK, hk⟩ := exists_extension_of_le_sublinear L P
    (fun t ht ↦ hsub.hom t ht.le) hsub.add_le hdom
  obtain ⟨l, hl⟩ := exists_scaled_inner_tuple m hm (K.comp (LinearMap.inl ℝ _ _))
  obtain ⟨s, hs⟩ := exists_scaled_inner_tuple m hm (K.comp (LinearMap.inr ℝ _ _))
  change ∀ x, K (x,0) = _ at hl
  change ∀ x, K (0,x) = _ at hs
  have hlForce : IsNormalizedForce m H l := fun x ↦ by
    simpa only [P, hD.zero, add_zero, hl] using hk (x,0)
  have hsForce : IsNormalizedForce m D s := fun x ↦ by
    simpa only [P, hH.zero, zero_add, hs] using hk (0,x)
  have hid (A B U V C F : E) :
      ⟪l 0,A⟫_ℝ + ⟪l 1,B⟫_ℝ + ⟪l 2,U⟫_ℝ + ⟪l 3,V⟫_ℝ +
      (⟪s 0,U⟫_ℝ + ⟪s 1,V⟫_ℝ + ⟪s 2,C⟫_ℝ + ⟪s 3,F⟫_ℝ) =
      ⟪g 0,A⟫_ℝ + ⟪g 1,B⟫_ℝ + ⟪g 2,C⟫_ℝ + ⟪g 3,F⟫_ℝ := by
    let u := ![A,B,U,V]
    let v := ![U,V,C,F]
    have h := hK ⟨(u,v), ⟨rfl,rfl⟩⟩
    change K (u,v) = m * (∑ i, ⟪g i, boundary (u,v) i⟫_ℝ) at h
    rw [show (u,v) = (u,0) + (0,v) by simp, map_add, hl, hs, ← mul_add] at h
    apply (mul_left_cancel₀ hm.ne')
    simpa [u,v,boundary,Fin.sum_univ_four] using h
  have hl₀ : l 0 = g 0 := ext_inner_right ℝ fun t ↦ by simpa using hid t 0 0 0 0 0
  have hl₁ : l 1 = g 1 := ext_inner_right ℝ fun t ↦ by simpa using hid 0 t 0 0 0 0
  have hs₂ : s 2 = g 2 := ext_inner_right ℝ fun t ↦ by simpa using hid 0 0 0 0 t 0
  have hs₃ : s 3 = g 3 := ext_inner_right ℝ fun t ↦ by simpa using hid 0 0 0 0 0 t
  have hl₂ : l 2 = -s 0 := ext_inner_right ℝ fun t ↦ by
    rw [inner_neg_left]; apply eq_neg_of_add_eq_zero_left; simpa using hid 0 0 t 0 0 0
  have hl₃ : l 3 = -s 1 := ext_inner_right ℝ fun t ↦ by
    rw [inner_neg_left]; apply eq_neg_of_add_eq_zero_left; simpa using hid 0 0 0 t 0 0
  have hleq : l = ![g 0,g 1,-s 0,-s 1] := by
    funext i; fin_cases i <;> assumption
  have hseq : s = ![s 0,s 1,g 2,g 3] := by
    funext i; fin_cases i <;> first | rfl | assumption
  exact ⟨s 0,s 1,hleq ▸ hlForce,hseq ▸ hsForce⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_LongMove
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moving the two input legs of the first phase to infinity -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

open Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first-order distance correction when the input leg moves out along a unit ray. -/
theorem tendsto_norm_longMove_sub (p X : E) (hp : ‖p‖ = 1) :
    Tendsto (fun R : ℝ ↦ ‖R • p - X‖ - R) atTop (𝓝 (-⟪p, X⟫)) := by
  have hi : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hd : Tendsto (fun R : ℝ ↦ ‖p - R⁻¹ • X‖ + 1) atTop (𝓝 (1 + 1 : ℝ)) := by
    simpa [hp] using ((tendsto_const_nhds.sub (hi.smul_const X)).norm.add_const 1 :
      Tendsto (fun R : ℝ ↦ ‖p - R⁻¹ • X‖ + 1) atTop (𝓝 (‖p - (0 : ℝ) • X‖ + 1)))
  have hn : Tendsto (fun R : ℝ ↦ R⁻¹ * ‖X‖ ^ 2 - 2 * ⟪p, X⟫) atTop (𝓝 (-2 * ⟪p, X⟫)) := by
    simpa using (hi.mul_const (‖X‖ ^ 2)).sub_const (2 * ⟪p, X⟫)
  have hlim := hn.div hd (by norm_num)
  convert hlim.congr' _ using 1
  · simp <;> ring
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hnorm : ‖p - R⁻¹ • X‖ = R⁻¹ * ‖R • p - X‖ := by
    have hh : p - R⁻¹ • X = R⁻¹ • (R • p - X) := by
      rw [smul_sub, inv_smul_smul₀ hR.ne']
    rw [hh, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hnorm2 := norm_sub_sq_real (R • p) X
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hp, mul_one, real_inner_smul_left] at hnorm2
  have hdpos : 0 < ‖p - R⁻¹ • X‖ + 1 := by positivity
  simp only [Pi.div_apply]
  rw [div_eq_iff hdpos.ne', hnorm]
  field_simp
  nlinarith

/-- Doubling the total copying cost and subtracting the leading `4R` isolates its
finite correction at the original four sites. -/
private theorem tendsto_longMove_cost (p r A B A' B' : E) (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) :
    Tendsto (fun R : ℝ ↦
      (‖R • p - A‖ - R) + (‖R • p - A'‖ - R) - ‖A - A'‖ +
      (‖R • r - B‖ - R) + (‖R • r - B'‖ - R) - ‖B - B'‖) atTop
      (𝓝 (-⟪p,A⟫ + -⟪p,A'⟫ - ‖A-A'‖ + -⟪r,B⟫ + -⟪r,B'⟫ - ‖B-B'‖)) :=
  (((((tendsto_norm_longMove_sub p A hp).add
    (tendsto_norm_longMove_sub p A' hp)).sub_const _).add
      (tendsto_norm_longMove_sub r B hr)).add (tendsto_norm_longMove_sub r B' hr)).sub_const _

private theorem exists_unit_direction [Nontrivial E] (x : E) :
    ∃ p : E, ‖p‖ = 1 ∧ ⟪p, x⟫ = ‖x‖ := by
  by_cases hx : x = 0
  · obtain ⟨y, hy⟩ := exists_ne (0 : E)
    exact ⟨NormedSpace.normalize y, NormedSpace.norm_normalize hy, by simp [hx]⟩
  · exact ⟨NormedSpace.normalize x, NormedSpace.norm_normalize hx, by
      simp [NormedSpace.normalize, real_inner_smul_left,
        sq, norm_ne_zero_iff.mpr hx]⟩

/-- The long-move implication in the price-forced-by-a-swap proposition. The
force bound may use a different sequence of first matrices for each pair of
unit directions. The `price` can thus be the supremum of the family prices. -/
theorem fourLeg_lowerBound_of_force_and_copy [Nontrivial E] (m : ℝ)
    (price : (Fin 4 → E) → ℝ) (A B A' B' : E)
    (force : ∀ p r : E, ‖p‖ = 1 → ‖r‖ = 1 → ∀ R : ℝ, 0 < R →
      m * (2 * R - (1 / 2 : ℝ) * ⟪p + r, A' + B'⟫) ≤ price ![R • p, R • r, A', B'])
    (copy : ∀ x y : E, price ![x, y, A', B'] ≤ price ![A, B, A', B'] + m / 2 *
      (‖x-A‖ + ‖x-A'‖ - ‖A-A'‖ + ‖y-B‖ + ‖y-B'‖ - ‖B-B'‖)) :
    m / 2 * (‖A-A'‖ + ‖B-B'‖ + ‖A-B'‖ + ‖B-A'‖) ≤ price ![A,B,A',B'] := by
  obtain ⟨p, hp, hpX⟩ := exists_unit_direction (A - B')
  obtain ⟨r, hr, hrX⟩ := exists_unit_direction (B - A')
  have hl := ((tendsto_longMove_cost p r A B A' B' hp hr).const_mul (m / 2)).add_const
    (price ![A, B, A', B'])
  have hh := ge_of_tendsto hl (b := - (m / 2) * ⟪p + r, A' + B'⟫) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h := (force p r hp hr R hR).trans (copy (R • p) (R • r))
    change - (m / 2) * ⟪p + r, A' + B'⟫ ≤ _
    linarith only [h])
  rw [inner_sub_right] at hpX hrX
  simp only [inner_add_left, inner_add_right] at hh
  rw [← hpX, ← hrX]
  linarith only [hh]

/-- The four-leg lower bound for a family, from the limiting normalized force
and the pointwise copying bound. Only the original-placement family price
needs a finite upper bound. -/
theorem family_fourLeg_lowerBound [Nontrivial E] {ι : Type*} [Nonempty ι]
    (m : ℝ) (P : ι → (Fin 4 → E) → ℝ) (A B A' B' : E)
    (hb : BddAbove (Set.range fun j ↦ P j ![A, B, A', B']))
    (hforce : ∀ p r : E, ‖p‖ = 1 → ‖r‖ = 1 →
      IsNormalizedForce m (fun x ↦ ⨆ j, P j x)
        ![p, r, -((1 / 2 : ℝ) • (p+r)), -((1 / 2 : ℝ) • (p+r))])
    (hcopy : ∀ j (x y : E), P j ![x, y, A', B'] ≤ P j ![A, B, A', B'] + m / 2 *
      (‖x-A‖ + ‖x-A'‖ - ‖A-A'‖ + ‖y-B‖ + ‖y-B'‖ - ‖B-B'‖)) :
    m / 2 * (‖A-A'‖ + ‖B-B'‖ + ‖A-B'‖ + ‖B-A'‖) ≤ ⨆ j, P j ![A,B,A',B'] := by
  apply fourLeg_lowerBound_of_force_and_copy m (fun x ↦ ⨆ j, P j x)
  · intro p r hp hr R _
    have h := hforce p r hp hr ![R • p, R • r, A', B']
    rw [Fin.sum_univ_four] at h
    change m * (⟪p, R • p⟫ + ⟪r, R • r⟫ + ⟪-((1 / 2 : ℝ) • (p + r)), A'⟫ +
      ⟪-((1 / 2 : ℝ) • (p + r)), B'⟫) ≤ _ at h
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hp, hr, one_pow,
      mul_one, inner_neg_left, real_inner_smul_left] at h
    rw [inner_add_right]
    linarith only [h]
  · intro x y
    exact ciSup_le fun j ↦ (hcopy j x y).trans (add_le_add_left (le_ciSup hb j) _)

/-- A semiperimeter upper bound and a unit boundary force place the next
partial sum in the disk having diameter `[0,p]`. -/
theorem force_mem_diameter_disk_of_semiperimeter (p a : E) (hp : ‖p‖ = 1)
    (h : ∀ (R : ℝ), 0 < R → ∀ v : E,
      R + ⟪a, v⟫ ≤ (‖R • p + v‖ + ‖v‖ + R) / 2) :
    ‖a - (1 / 2 : ℝ) • p‖ ≤ 1 / 2 := by
  let v := a - (1 / 2 : ℝ) • p
  have hlim := (tendsto_norm_longMove_sub p (-v) hp).add_const ‖v‖
  have hbound := ge_of_tendsto hlim (b := 2 * ⟪a, v⟫) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [sub_neg_eq_add]
    linarith only [h R hR v])
  simp only [inner_neg_right, neg_neg] at hbound
  have hsq : ‖v‖ ^ 2 = ⟪a, v⟫ - (1/2 : ℝ) * ⟪p, v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold v
    rw [inner_sub_left, real_inner_smul_left]
  change ‖v‖ ≤ 1 / 2
  nlinarith

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_FirstPhase
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The first force of an exact two-phase weighted swap

The rank bounds for the two three-site groupings enter only as semiperimeter
inequalities. They give the diameter-disk restrictions on the internal
forces directly by testing a remote placement in the saturated direction.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Saturated boundary forces and the two grouped semiperimeter bounds
determine the internal forces. This formulation also applies after passing
to the limit in a sequence of phase constructions. -/
theorem internal_eq_of_grouped_bounds {m : ℝ} (hm : 0 < m) {p r a b : E}
    (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (hfirst : ∀ A U A' : E,
      m * (⟪p,A⟫_ℝ + ⟪r,U⟫_ℝ + ⟪-a,A'⟫_ℝ + ⟪-b,U⟫_ℝ) ≤
      m / 2 * (‖A-A'‖ + ‖A'-U‖ + ‖U-A‖))
    (hsecond : ∀ B U B' : E,
      m * (⟪a,U⟫_ℝ + ⟪b,B⟫_ℝ + ⟪-r,U⟫_ℝ + ⟪-p,B'⟫_ℝ) ≤
      m / 2 * (‖B'-B‖ + ‖B-U‖ + ‖U-B'‖)) :
    a = (1 / 2 : ℝ) • (p + r) ∧ b = (1 / 2 : ℝ) • (p + r) := by
  have hbalance : a + b = p + r := by
    let v := p + r - (a + b)
    have h : ⟪v,v⟫_ℝ ≤ 0 := by
      have hh := hfirst v v v
      simp only [sub_self, norm_zero, add_zero, mul_zero, inner_neg_left] at hh
      change ⟪p + r - (a + b),v⟫_ℝ ≤ 0
      simp only [inner_sub_left, inner_add_left]
      nlinarith only [hh, hm]
    have hv : p + r - (a + b) = 0 := by
      apply (@inner_self_eq_zero ℝ E _ _ _ _).mp
      exact le_antisymm h real_inner_self_nonneg
    exact (sub_eq_zero.mp hv).symm
  have ha := force_mem_diameter_disk_of_semiperimeter p a hp (by
    intro R hR v
    have h := hfirst (R • p) 0 (-v)
    simp only [inner_zero_right, inner_neg_left, inner_neg_right, neg_neg, add_zero,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one, sub_neg_eq_add,
      sub_zero, norm_neg, zero_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h
    nlinarith only [h, hm])
  have hb := force_mem_diameter_disk_of_semiperimeter p b hp (by
    intro R hR v
    have h := hsecond v 0 (-(R • p))
    rw [show -(R • p) - v = -(R • p + v) by abel] at h
    simp only [inner_zero_right, inner_neg_left, inner_neg_right, neg_neg, zero_add, add_zero,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one, sub_zero,
      norm_neg, zero_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h
    nlinarith only [h, hm])
  have hhalf : ‖(1 / 2 : ℝ) • p‖ ≤ 1 / 2 := by simp [norm_smul, hp]
  apply internal_forces_eq_half hp hr hbalance
  · refine ⟨(1 / 2 : ℝ) • p, hhalf, ?_, ?_⟩
    · rwa [show p - (1 / 2 : ℝ) • p = (1 / 2 : ℝ) • p by module]
    · rwa [show p - a - (1 / 2 : ℝ) • p = -(a - (1 / 2 : ℝ) • p) by module, norm_neg]
  · refine ⟨-((1 / 2 : ℝ) • p), by simpa using hhalf, ?_, ?_⟩
    · rwa [show -p - -((1 / 2 : ℝ) • p) = -((1 / 2 : ℝ) • p) by module, norm_neg]
    · rwa [show b - p - -((1 / 2 : ℝ) • p) = b - (1 / 2 : ℝ) • p by module]

/-- Exact weighted-swap case of the first-phase force extraction. The hypotheses
are the price of the weighted swap, the single-leg movement bound, the contraction
price bound, and the two three-legged rank bounds written as triangle prices. -/
theorem exact_swap_first_phase_force [FiniteDimensional ℝ E] {m : ℝ} (hm : 0 < m)
    {T H D : (Fin 4 → E) → ℝ} (hT : SublinearPrice T) (hH : SublinearPrice H)
    (hD : SublinearPrice D) (hleg : ∀ i v, T (Pi.single i v) ≤ m * ‖v‖)
    (hwire : ∀ A B U V C F, T ![A,B,C,F] ≤ H ![A,B,U,V] + D ![U,V,C,F])
    (h₁ : ∀ A U A' : E, H ![A,U,A',U] ≤ m / 2 * (‖A-A'‖ + ‖A'-U‖ + ‖U-A‖))
    (h₂ : ∀ B U B' : E, D ![U,B,U,B'] ≤ m / 2 * (‖B'-B‖ + ‖B-U‖ + ‖U-B'‖))
    {p r : E} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) (hswap : 4 * m ≤ T ![p,r,-r,-p]) :
    IsNormalizedForce m H
      ![p,r,-((1 / 2 : ℝ) • (p + r)),-((1 / 2 : ℝ) • (p + r))] := by
  let u : Fin 4 → E := ![p,r,-r,-p]
  have hne : u ≠ 0 := by
    intro hu
    have hp0 : p = 0 := congrFun hu 0
    simp [hp0] at hp
  obtain ⟨g, hg, hv, hf⟩ := exists_attaining_normalized_force hT hm hleg hne
  have hd i : ‖u i‖ = 1 := by fin_cases i <;> simp [u, hp, hr]
  have hmatch : g = u := boundary_force_eq_of_saturated hg hd (by
    change 4 * m ≤ T u at hswap
    nlinarith)
  obtain ⟨a,b,hA,hB⟩ := lift_two_phase_force hm hH hD hwire hf
  subst g
  have hfirst (A U A' : E) := (hA ![A,U,A',U]).trans (h₁ A U A')
  have hsecond (B U B' : E) := (hB ![U,B,U,B']).trans (h₂ B U B')
  simp only [Fin.sum_univ_four] at hfirst hsecond
  obtain ⟨ha,hb⟩ := internal_eq_of_grouped_bounds hm hp hr hfirst hsecond
  change IsNormalizedForce m H ![p,r,-a,-b] at hA
  simpa only [ha,hb] using hA

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseKernel
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The kernel of a two-phase construction

The rows index the output registers and the columns index the input registers.
Expanding the two intermediate pairs of labels gives the contraction used
in the first-phase price estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical Kronecker

variable {G K : Type*} [Fintype G] [Field K]

/-- Expanding the circuit over the two intermediate register pairs. -/
theorem twoPhaseKernel_apply (H D A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) (x y : G × G) :
    twoPhaseKernel H D A₀ B₀ A₁ B₁ A₂ B₂ x y =
      ∑ i : G × G, ∑ j : G × G, D j.1 j.2 * H i.1 i.2 *
        A₀ i.1 y.1 * B₀ i.2 y.2 * A₁ j.1 i.1 * B₁ j.2 i.2 * A₂ x.1 j.1 * B₂ x.2 j.2 := by
  rw [twoPhaseKernel, phaseWidthZero_eq_diagonal, phaseWidthZero_eq_diagonal, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  simp only [Matrix.kroneckerMap_apply]
  ring

/-- The Kronecker product of the two coordinate matrices realizes the product
of local changes of basis from the swap construction. -/
theorem localProduct_mulVec (A B : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) :
    (A.toLinearMap.toMatrix' ⊗ₖ B.toLinearMap.toMatrix').mulVec v = localProduct A B v := by
  have act (Q : (G → K) ≃ₗ[K] (G → K)) (u : G → K) (i : G) :
      Q u i = ∑ j, Q.toLinearMap.toMatrix' i j * u j :=
    congrFun (LinearMap.toMatrix'_mulVec Q.toLinearMap u).symm i
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    localProduct, onFirst, onSecond, act A, act B, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multiplication by the kernel is the action of the two controlled phases
interleaved with the independent changes of basis. -/
theorem twoPhaseKernel_mulVec (H D : Matrix G G K)
    (A₀ B₀ A₁ B₁ A₂ B₂ : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) :
    (twoPhaseKernel H D A₀.toLinearMap.toMatrix' B₀.toLinearMap.toMatrix'
      A₁.toLinearMap.toMatrix' B₁.toLinearMap.toMatrix'
      A₂.toLinearMap.toMatrix' B₂.toLinearMap.toMatrix').mulVec v =
      localProduct A₂ B₂ (controlledPhase D
        (localProduct A₁ B₁ (controlledPhase H (localProduct A₀ B₀ v)))) := by
  simp only [twoPhaseKernel, ← Matrix.mulVec_mulVec, localProduct_mulVec, phaseWidthZero_mulVec]

/-- An exact two-phase weighted swap has a kernel supported on the swapped
register pairs, with its prescribed nonzero output weight on that support. -/
theorem TwoPhasesGiveWeightedSwap.exists_kernel_eq {M : Matrix G G K}
    (h : TwoPhasesGiveWeightedSwap M) :
    ∃ (A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) (w : G × G → Kˣ),
      twoPhaseKernel M M A₀ B₀ A₁ B₁ A₂ B₂ =
        fun x y ↦ if y.1 = x.2 ∧ y.2 = x.1 then (w x : K) else 0 := by
  obtain ⟨A₀, B₀, A₁, B₁, A₂, B₂, w, hw⟩ := h
  refine ⟨A₀.toLinearMap.toMatrix', B₀.toLinearMap.toMatrix', A₁.toLinearMap.toMatrix',
    B₁.toLinearMap.toMatrix', A₂.toLinearMap.toMatrix', B₂.toLinearMap.toMatrix', w, ?_⟩
  ext x y
  have heq := congrFun (twoPhaseKernel_mulVec M M A₀ B₀ A₁ B₁ A₂ B₂
    (Pi.single y (1 : K))) x
  rw [Matrix.mulVec_single_one, hw] at heq
  refine heq.trans ?_
  by_cases hxy : y = x.swap
  · subst y
    simp
  · have h' : ¬ (y.1 = x.2 ∧ y.2 = x.1) := by simpa [Prod.ext_iff] using hxy
    simp [h', Pi.single_eq_of_ne (Ne.symm hxy)]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseContraction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local contraction of two controlled phases

The six sites carry the four outer legs and the two internal register wires.
At an internal site the local functional pairs the output of the first
phase with the input of the second through the intermediate basis change.
At an outer site it applies the given input or output matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical BigOperators

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {K : Type*} [Field K] {G : Type} [Fintype G]

private theorem sum_phase (M : Matrix G G K) (F : Full G → K) :
    ∑ a : Full G, (phaseRaw M).coeff a * F a =
      ∑ p : G × G, M p.1 p.2 * F (matching p) := by
  rw [← (fullEquiv G).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single p]
  · change phaseEntry M p.1 p.2 p.1 p.2 * _ = _
    rw [show phaseEntry M p.1 p.2 p.1 p.2 = M p.1 p.2 by simp [phaseEntry]]
    rfl
  · intro q _ hq
    have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun h ↦ hq (Prod.ext h.1 h.2)
    change (if q.1 = p.1 ∧ q.2 = p.2 then _ else 0) * _ = _
    simp [hne]
  · simp

private theorem sum_pair_phases (M D : Matrix G G K)
    (w : (∀ i, (phaseRaw M).Leg i) → (∀ i, (phaseRaw D).Leg i) → K) :
    (∑ a, ∑ b, (phaseRaw M).coeff a * (phaseRaw D).coeff b * w a b) =
      ∑ i : G × G, ∑ j : G × G, M i.1 i.2 * (D j.1 j.2 * w (matching i) (matching j)) := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hf (T : Matrix G G K) (f : (∀ i, (phaseRaw T).Leg i) → K) :
      (∑ a, (phaseRaw T).coeff a * f a) = ∑ p : G × G, T p.1 p.2 * f (matching p) := by
    exact sum_phase T f
  simp_rw [hf D, hf M]

private theorem sum_grouped_mul {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (σ τ : I → J)
    (T U : Raw.{0} I K) (w : (∀ j, ((T.group σ).mul (U.group τ)).Leg j) → K) :
    (∑ q, ((T.group σ).mul (U.group τ)).coeff q * w q) =
      ∑ a, ∑ b, T.coeff a * U.coeff b * w (pairGrouping σ τ T U (a,b)) := by
  let f := fun q ↦ ((T.group σ).mul (U.group τ)).coeff q * w q
  change (∑ q, f q) = _
  calc
    _ = ∑ z, f (pairGrouping σ τ T U z) :=
      ((pairGrouping σ τ T U).sum_comp f).symm
    _ = _ := (Fintype.sum_prod_type _).trans (by rfl)

/-- The product of the two phase tensors supplies the complete network
operator by six local linear maps, including arbitrary maps on each
register before, between and after the phases. -/
theorem twoPhase_operatorRaw_restricts {W : Matrix (G × G) (G × G) K}
    (M D A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K)
    (hW : ∀ x y, W x y = ∑ i : G × G, ∑ j : G × G, D j.1 j.2 * M i.1 i.2 *
      A₀ i.1 y.1 * B₀ i.2 y.2 * A₁ j.1 i.1 * B₁ j.2 i.2 * A₂ x.1 j.1 * B₂ x.2 j.2) :
    ((operatorRaw W).group phaseBoundarySites).Restricts
      (((phaseRaw M).group phaseInputSites).mul ((phaseRaw D).group phaseOutputSites)) := by
  let act := localContraction A₀ B₀ A₁ B₁ A₂ B₂
  refine ⟨act, fun x ↦ ?_⟩
  let e := pairGrouping phaseInputSites phaseOutputSites (phaseRaw M) (phaseRaw D)
  let Wt (a b : Full G) := ∏ j, act j (x j) (e (a,b) j)
  apply Eq.trans _ (sum_grouped_mul phaseInputSites phaseOutputSites (phaseRaw M) (phaseRaw D)
    (fun q ↦ ∏ j, act j (x j) (q j))).symm
  apply Eq.trans _ (sum_pair_phases M D Wt).symm
  change W _ _ = _
  rw [hW]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Wt, Fin.prod_univ_six]
  change _ = M i.1 i.2 * (D j.1 j.2 *
    (A₀ i.1 (x 0 ⟨0,rfl⟩) * B₀ i.2 (x 1 ⟨1,rfl⟩) *
      A₁ j.1 i.1 * B₁ j.2 i.2 * A₂ (x 4 ⟨2,rfl⟩) j.1 * B₂ (x 5 ⟨3,rfl⟩) j.2))
  change D j.1 j.2 * M i.1 i.2 * A₀ i.1 (x 0 ⟨0,rfl⟩) * B₀ i.2 (x 1 ⟨1,rfl⟩) *
    A₁ j.1 i.1 * B₁ j.2 i.2 * A₂ (x 4 ⟨2,rfl⟩) j.1 * B₂ (x 5 ⟨3,rfl⟩) j.2 = _
  ring

/-- The price of a two-phase kernel is bounded by the sum of the phase prices
for any intermediate positions, even when some of the six sites coincide. -/
theorem twoPhase_price_le (P : SpectralPlacementPrices K Plane)
    (M D A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) (hM : M ≠ 0) (hD : D ≠ 0)
    (A B U V C F : Plane) :
    P.price (operatorRaw (twoPhaseKernel M D A₀ B₀ A₁ B₁ A₂ B₂)) ![A,B,C,F] ≤
      fourierPhasePrice P M ![A,B,U,V] + fourierPhasePrice P D ![U,V,C,F] := by
  let x : Fin 6 → Plane := ![A,B,U,V,C,F]
  have hext : x ∘ phaseBoundarySites = ![A,B,C,F] := by funext i; fin_cases i <;> rfl
  have hin : x ∘ phaseInputSites = ![A,B,U,V] := by funext i; fin_cases i <;> rfl
  have hout : x ∘ phaseOutputSites = ![U,V,C,F] := by funext i; fin_cases i <;> rfl
  let W := twoPhaseKernel M D A₀ B₀ A₁ B₁ A₂ B₂
  have hl := twoPhase_operatorRaw_restricts (W := W) M D A₀ B₀ A₁ B₁ A₂ B₂
    (twoPhaseKernel_apply M D A₀ B₀ A₁ B₁ A₂ B₂)
  have h := placed_price_mono P x hl
  rw [placed_price_mul P x _ _ (((phaseRaw M).group_ne_zero_iff _).mpr (phaseRaw_coeff_ne_zero.mpr hM))
    (((phaseRaw D).group_ne_zero_iff _).mpr (phaseRaw_coeff_ne_zero.mpr hD)),
    ← P.group, ← P.group, ← P.group, hext, hin, hout] at h
  exact h

/-- A concrete two-phase realization gives one weighted swap whose price is
bounded by those of the phases at every placement of the internal registers. -/
theorem TwoPhasesGiveWeightedSwap.exists_price_le {M : Matrix G G K}
    (h : TwoPhasesGiveWeightedSwap M) (P : SpectralPlacementPrices K Plane) (hM : M ≠ 0) :
    ∃ w : G × G → Kˣ, ∀ A B U V C F : Plane,
      P.price (swapRaw (fun t ↦ (w t : K))) ![A,B,C,F] ≤
        fourierPhasePrice P M ![A,B,U,V] + fourierPhasePrice P M ![U,V,C,F] := by
  obtain ⟨A₀,B₀,A₁,B₁,A₂,B₂,w,hw⟩ := h.exists_kernel_eq
  change twoPhaseKernel M M A₀ B₀ A₁ B₁ A₂ B₂ = weightedSwapMatrix (fun t ↦ (w t : K)) at hw
  refine ⟨w, fun A B U V C F ↦ ?_⟩
  simpa only [hw, swapRaw] using twoPhase_price_le P M M A₀ B₀ A₁ B₁ A₂ B₂ hM hM A B U V C F

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseTriangleBounds
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_empty _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Single-leg and grouped bounds for phase placements

Transporting one tensor leg from a collapsed placement costs at most its
distance times the base-two logarithm of the leg dimension. For a controlled
phase with a repeated site, choosing that site as the common center reduces
the two triangle bounds to a single semiperimeter.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks

variable {E K : Type*} [NormedAddCommGroup E] [Field K]

/-- The actual one-leg transport estimate, for any finite tensor format. -/
theorem spectralPrice_single_le {I : Type} [Fintype I] [DecidableEq I]
    (P : SpectralPlacementPrices K E) (T : SiteTensor.Raw.{0} I K)
    (i : I) (v : E) :
    P.price T (Pi.single i v) ≤ Real.logb 2 (Fintype.card (T.Leg i)) * ‖v‖ := by
  have h := P.transport T (Pi.single i v) (fun _ ↦ 0)
  rw [P.collapsed, Real.dist_0_eq_abs] at h
  refine (le_abs_self _).trans (h.trans_eq ?_)
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- A common upper bound on log leg dimensions gives the one-leg hypothesis
in the first-phase force estimate. -/
theorem spectralPrice_single_le_of_logCard_le {I : Type} [Fintype I] [DecidableEq I]
    (P : SpectralPlacementPrices K E) (T : SiteTensor.Raw.{0} I K) {m : ℝ}
    (hdim : ∀ i, Real.logb 2 (Fintype.card (T.Leg i)) ≤ m) (i : I) (v : E) :
    P.price T (Pi.single i v) ≤ m * ‖v‖ :=
  (spectralPrice_single_le P T i v).trans
    (mul_le_mul_of_nonneg_right (hdim i) (norm_nonneg _))

/-- Subadditivity and the collapsed placement law allow the common-label
upper bound at the origin to be used at any center. -/
theorem common_labels_le_at_center {P : (Fin 4 → E) → ℝ} {m : ℝ}
    (hadd : ∀ x y, P (x + y) ≤ P x + P y)
    (hcollapse : ∀ U, P (fun _ ↦ U) = 0)
    (hcommon : ∀ x, P x ≤ m / 2 *
      (dist (x 0) (x 2) + ‖x 0‖ + ‖x 2‖ + dist (x 1) (x 3) + ‖x 1‖ + ‖x 3‖))
    (x : Fin 4 → E) (U : E) :
    P x ≤ m / 2 * (dist (x 0) (x 2) + dist (x 0) U + dist (x 2) U +
      dist (x 1) (x 3) + dist (x 1) U + dist (x 3) U) := by
  let c : Fin 4 → E := fun _ ↦ U
  have h := hadd (x - c) c
  rw [sub_add_cancel, show P c = 0 from hcollapse U, add_zero] at h
  simpa [c, dist_eq_norm, sub_sub_sub_cancel_right] using h.trans (hcommon (x - c))

/-- In either three-site grouping the triangle on the collapsed pair has
zero perimeter. The two bounds are ordered as in the first-phase argument. -/
theorem grouped_phase_semiperimeters {P : (Fin 4 → E) → ℝ} {m : ℝ}
    (hcommon : ∀ x (U : E), P x ≤ m / 2 *
      (dist (x 0) (x 2) + dist (x 0) U + dist (x 2) U +
        dist (x 1) (x 3) + dist (x 1) U + dist (x 3) U)) :
    (∀ A U A' : E, P ![A,U,A',U] ≤ m / 2 * (‖A-A'‖ + ‖A'-U‖ + ‖U-A‖)) ∧
    (∀ B U B' : E, P ![U,B,U,B'] ≤ m / 2 * (‖B'-B‖ + ‖B-U‖ + ‖U-B'‖)) := by
  constructor
  · intro A U A'
    simpa [dist_eq_norm, norm_sub_rev U A, add_comm, add_left_comm, add_assoc] using
      hcommon ![A,U,A',U] U
  · intro B U B'
    simpa [dist_eq_norm, norm_sub_rev B' B, norm_sub_rev U B', add_comm, add_left_comm, add_assoc] using
      hcommon ![U,B,U,B'] U

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Saturation
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rectangle saturation for the finite abelian character table

The weighted swap supplied by the two character-table phases fixes their
boundary forces. The copying bounds allow the two input labels of the first
phase to move independently. Together these give the exact rectangle price.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical RealInnerProductSpace

variable {G : Type} {K : Type*} [Field K] [Fintype G] [Nonempty G]

/-- The rank and support endpoints, the network contraction and the weighted
swap all use the same actual field tensor price. The hypotheses here are the
two copying estimates and the planar sublinearity and common-label bounds. -/
theorem rectanglePrice_eq_of_twoPhases (P : SpectralPlacementPrices K Plane)
    {M : Matrix G G K} (hM : M ≠ 0) (hph : TwoPhasesGiveWeightedSwap M)
    (hsub : ∀ T : Raw.{0} (Fin 4) K, SublinearPrice (P.price T))
    (hcommon : ∀ x : Fin 4 → Plane, fourierPhasePrice P M x ≤
      Real.logb 2 (Fintype.card G)/2 *
        (dist (x 0) (x 2) + ‖x 0‖ + ‖x 2‖ + dist (x 1) (x 3) + ‖x 1‖ + ‖x 3‖))
    (hcopySwap : ∀ (w : G × G → Kˣ) (p r : Plane), ‖p‖ = 1 → ‖r‖ = 1 →
      P.price (copiedSwapRaw fun j ↦ (w j : K)) (fun j ↦ j.elim 0 (![p,r,-r,-p] : Fin 4 → Plane))
        ≤ P.price (swapRaw fun j ↦ (w j : K)) ![p,r,-r,-p])
    (hmove : ∀ A B A' B' x y : Plane, fourierPhasePrice P M ![x,y,A',B'] ≤
      fourierPhasePrice P M ![A,B,A',B'] + Real.logb 2 (Fintype.card G)/2 *
      (‖x-A‖ + ‖x-A'‖ - ‖A-A'‖ + ‖y-B‖ + ‖y-B'‖ - ‖B-B'‖))
    {L W : ℝ} (hL : 0 ≤ L) :
    rectanglePrice (fourierPhasePrice P) M L W =
      (L + Real.sqrt (L^2 + W^2)) * Real.logb 2 (Fintype.card G) := by
  let m := Real.logb 2 (Fintype.card G)
  let H := fourierPhasePrice P M
  have dims (i : Fin 4) : Fintype.card (phaseLeg G G i) = Fintype.card G := by
    fin_cases i <;> rfl
  have hu := rectanglePrice_le_of_common_labels (W := W) hL hcommon
  have hm : 0 ≤ m := Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := G))
  rcases hm.eq_or_lt with hzero | hpos
  · have h := P.transport (phaseRaw M) (rectangleSites L W) (fun _ ↦ 0)
    rw [P.collapsed] at h
    change dist (rectanglePrice (fourierPhasePrice P) M L W) 0 ≤
      ∑ i, dist _ _ * Real.logb 2 (Fintype.card (phaseLeg G G i)) at h
    simp only [dims, ← show (0:ℝ) = Real.logb 2 (Fintype.card G) from hzero,
      mul_zero, Finset.sum_const_zero] at h ⊢
    exact dist_le_zero.mp h
  obtain ⟨w, hnet⟩ := hph.exists_price_le P hM
  let S := swapRaw (fun j ↦ (w j : K))
  have hgroups := grouped_phase_semiperimeters
    (common_labels_le_at_center (hsub (phaseRaw M)).add_le (P.collapsed (phaseRaw M)) hcommon)
  have hforce (p r : Plane) (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) :
      IsNormalizedForce m H ![p,r,-((1/2 : ℝ) • (p+r)),-((1/2 : ℝ) • (p+r))] := by
    apply exact_swap_first_phase_force hpos (hsub S) (hsub (phaseRaw M)) (hsub (phaseRaw M))
      (spectralPrice_single_le_of_logCard_le P S (fun i ↦ by
        change Real.logb 2 (Fintype.card (phaseLeg G G i)) ≤ m
        rw [dims])) hnet hgroups.1 hgroups.2 hp hr
    exact weightedSwap_diameter_lower P w hp hr (hcopySwap w p r hp hr)
  apply rectanglePrice_eq_of_four_legs hL hu
  intro x
  let xs : Fin 4 → Plane := ![x 0,x 1,x 2,x 3]
  have he : xs = x := by funext j; fin_cases j <;> rfl
  have hf := family_fourLeg_lowerBound m (fun _ : Unit ↦ H) (x 0) (x 1) (x 2) (x 3)
    (by simp) (by simpa only [ciSup_const] using hforce) (fun _ a b ↦ hmove _ _ _ _ a b)
  change _ ≤ ⨆ _ : Unit, H xs at hf
  simpa only [ciSup_const, he, dist_eq_norm] using hf

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CharacterSaturation
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The character-table price on every rectangle

This section applies the spectral plane and copying hypotheses of the
manuscript to the actual full Fourier matrix over the input field. All
aspect ratios, including collapsed sides, are allowed.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {G : Type} [AddCommGroup G] [Fintype G]

/-- Over a field in any universe, enumerating the characters by `G` gives a
four-leg tensor in the finite index universe of spectral placement prices. -/
theorem enumerated_fourier_rectanglePrice (P : SpectralPlacementPrices K Plane)
    (hP : FourierPlaneLaws P) (h : Admissible G K) (e : G ≃ Character G K)
    {L W : ℝ} (hL : 0 ≤ L) :
    rectanglePrice (fourierPhasePrice P) ((fourierMatrix G K).submatrix e id) L W =
      (L + Real.sqrt (L^2 + W^2)) * Real.logb 2 (Fintype.card G) := by
  let M := (fourierMatrix G K).submatrix e id
  have hM : M ≠ 0 := by
    intro hz
    have he := congrFun (congrFun hz (e.symm 1)) 0
    simp [M, fourierMatrix] at he
  apply rectanglePrice_eq_of_twoPhases P hM
    (twoPhases_characterTable_weightedSwap h.1 (card_character G K h) e) hP.sublinear
    (phaseCommonLabel_le P hP.flat M rfl)
    (fun w p r _ _ ↦ copiedSwap_price_le P (planeCopying_of_spectralPrices P) (fun j ↦ (w j : K)) p r)
    (fourierPhasePrice_longMove (planeCopying_of_spectralPrices P) M) hL

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.HyperbolicGroups_CATZero
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap

noncomputable section
namespace HyperbolicObstruction
namespace CATZero

variable {X : Type*} [MetricSpace X]

theorem segment_cn (h : CATZero X) (x y z : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist z (segment h x y t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (h x y).choose_spec.2 z t ht

/-- CAT(0) comparison applies to any point with the prescribed division
    distances, rather than just to the initially chosen segment. -/
theorem eq_segment_of_dist (h : CATZero X) {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : dist x p = t * dist x y)
    (hy : dist p y = (1 - t) * dist x y) :
    p = segment h x y t := by
  have hc := segment_cn h x y p ht
  rw [dist_comm p x, hx, hy] at hc
  have hz : dist p (segment h x y t) ^ 2 ≤ 0 := by nlinarith [hc]
  have hn : 0 ≤ dist p (segment h x y t) := dist_nonneg
  exact dist_eq_zero.mp (by nlinarith)

end CATZero
end HyperbolicObstruction

end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_DiagonalMonotonicity
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Monotonicity under adjoining sites

To forget some recipients of a common label, locally forget the corresponding
basis indices. The restriction inequality at a point on the larger site set then
compares the two diagonal prices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

open SiteTensor

namespace SpectralPlacementPrices

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- The price of a binary diagonal is monotone in its finite set of recipients. -/
theorem diagonal_mono : Monotone P.diagonal := by
  intro S T hST
  by_cases he : S = ∅
  · subst S
    rw [P.diagonal_empty]
    exact P.diagonal_nonneg T
  have hS := Finset.nonempty_iff_ne_empty.mpr he
  have hT := hS.mono hST
  cases subsingleton_or_nontrivial T with
  | inl hs =>
    obtain ⟨s, hsS⟩ := hS
    have hTS : T ⊆ S := fun t ht ↦ by
      have hts : t = s := congrArg Subtype.val (Subsingleton.elim (⟨t, ht⟩ : T) ⟨s,hST hsS⟩)
      exact hts.symm ▸ hsS
    rw [Finset.Subset.antisymm hST hTS]
  | inr hnt =>
    let e : T ↪ X := Function.Embedding.subtype _
    let U : Finset T := Finset.univ.filter (fun i ↦ i.val ∈ S)
    have hU : U.Nonempty := by
      obtain ⟨x,hx⟩ := hS
      exact ⟨⟨x,hST hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    have hUS : U.map e = S := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hi).2
      · exact fun hx ↦ Finset.mem_map.mpr ⟨⟨x,hST hx⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hx⟩, rfl⟩
    have hUT : (Finset.univ : Finset T).map e = T := by ext; simp [e]
    obtain ⟨φ, c, hc, hm⟩ := P.exists_point_diagonal_map e
    have hle := rawLogPrice_mono φ hc
      (Raw.maskDiagonal_restricts_of_subset (K := K) (Finset.subset_univ U) (Fin 2))
    change c * Real.logb 2 _ ≤ c * Real.logb 2 _ at hle
    rw [← hm U hU, ← hm Finset.univ Finset.univ_nonempty, hUS, hUT] at hle
    exact hle

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_AffinePatch
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Centering a Euclidean patch in its affine span -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty convex patch admits affine Euclidean coordinates centered at a
relative interior point. This also applies to a singleton in its zero-dimensional span. -/
theorem exists_centered_affinePatch {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) :
    ∃ i : (affineSpan ℝ C).direction →ᵃⁱ[ℝ] E,
      C ⊆ range i ∧ (0 : (affineSpan ℝ C).direction) ∈ interior (i ⁻¹' C) := by
  let A := affineSpan ℝ C
  obtain ⟨x, hx⟩ := hne
  let : Nonempty A := ⟨⟨x, subset_affineSpan ℝ C hx⟩⟩
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := Set.Nonempty.intrinsicInterior hC (show C.Nonempty from ⟨x, hx⟩)
  let e : A.direction ≃ᵃⁱ[ℝ] A := AffineIsometryEquiv.vaddConst ℝ z
  let i := A.subtypeₐᵢ.comp e.toAffineIsometry
  refine ⟨i, ?_, ?_⟩
  · intro y hy
    let y' : A := ⟨y, subset_affineSpan ℝ C hy⟩
    obtain ⟨v, hv⟩ := e.surjective y'
    exact ⟨v, congrArg Subtype.val hv⟩
  · let B : Set A := Subtype.val ⁻¹' C
    change 0 ∈ interior (e.toHomeomorph ⁻¹' B)
    rw [← e.toHomeomorph.preimage_interior]
    change e 0 ∈ interior B
    simpa [e] using hz

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_AngularWidth
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian and spherical forms of mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Translation adds a linear function to the support. Its Gaussian expectation vanishes. -/
theorem meanWidth_translate [DecidableEq E] (T : Finset E) (hT : T.Nonempty) (a : E) :
    meanWidth (T.image (· + a)) (hT.image _) = meanWidth T hT := by
  have heq (u : E) : support (T.image (· + a)) (hT.image _) u =
      support T hT u + ⟪u, a⟫ := by
    simp only [support, Finset.sup'_image, Function.comp_apply, inner_add_right,
      Finset.sup'_add]
  have hlin : (∫ u, ⟪u, a⟫ ∂stdGaussian E) = 0 := by
    simpa only [innerSL_apply_apply, real_inner_comm a] using
      integral_strongDual_stdGaussian (innerSL ℝ a)
  simp only [meanWidth, heq, integral_add (integrable_support T hT)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const a), hlin, add_zero]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Embedding the sites linearly and isometrically preserves their mean width,
including when the ambient dimension increases. -/
theorem meanWidth_linearIsometry [DecidableEq F] (i : E →ₗᵢ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  let p := ContinuousLinearMap.adjoint i.toContinuousLinearMap
  have hmap : (stdGaussian F).map p = stdGaussian E := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, integral_map p.continuous.aemeasurable (by fun_prop)]
    simp only [p, ContinuousLinearMap.adjoint_inner_left]
    change charFun (stdGaussian F) (i t) = charFun (stdGaussian E) t
    simp [charFun_stdGaussian]
  have heq (u : F) : support (T.image i) (hT.image _) u = support T hT (p u) := by
    simp only [support, Finset.sup'_image, Function.comp_apply, p,
      ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
  have h := integral_map p.continuous.aemeasurable
    (f := support T hT) (μ := stdGaussian F) (by
      rw [hmap]
      exact (integrable_support T hT).aestronglyMeasurable)
  rw [hmap] at h
  simp only [meanWidth, heq, h]

/-- The support-integral mean width is invariant under affine isometric embeddings. -/
theorem meanWidth_affineIsometry [DecidableEq F] (i : E →ᵃⁱ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  have heq : T.image i = (T.image i.linearIsometry).image (· + i 0) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simpa using i.map_vadd (0 : E) x
  rw [show meanWidth (T.image i) (hT.image _) =
      meanWidth ((T.image i.linearIsometry).image (· + i 0)) ((hT.image _).image _) by simp only [← heq],
    meanWidth_translate _ (hT.image _) _, meanWidth_linearIsometry i.linearIsometry T hT]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PlacementConvexity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Consequences of convexity of placed diagonal prices

A finite list of synchronized straight-line interpolations is recorded by its
finite set of endpoint pairs. Duplicates at an occupied site have no effect
on the diagonal price. In a homogeneous flat, the midpoint inequality for
all pairs of vertices implies subadditivity for Minkowski addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- On a homogeneous flat, interpolating a list indexed by the full product of
two vertex sets gives the subadditive inequality for their Minkowski sum. -/
theorem price_add_le_of_jointConvex (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    δ (S + T) ≤ δ S + δ T := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have h := hjoint (S ×ˢ T) (hS.product hT) r r hr.le hr.le (by norm_num [r])
  have himage : (S ×ˢ T).image (fun p ↦ r • p.1 + r • p.2) = (S + T).image (r • ·) := by
    simp only [Finset.add_def, Finset.image_image, Function.comp_def, smul_add]
  rw [himage, hscale _ (hS.add hT) r hr, Finset.product_image_fst hT,
    Finset.product_image_snd hS] at h
  dsimp [r] at h
  linarith

omit [Module ℝ E] in
/-- Adding a singleton gives a translate, and adding its negative translates back. -/
theorem price_translate_of_add_le (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsingle : ∀ x : E, δ {x} = 0) (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {v}) = δ S := by
  apply le_antisymm
  · simpa [hsingle] using hsubadd S {v} hS (Finset.singleton_nonempty _)
  · have h := hsubadd (S + {v}) {-v} (hS.add (Finset.singleton_nonempty _))
        (Finset.singleton_nonempty _)
    simpa only [add_assoc, Finset.singleton_add_singleton, add_neg_cancel, hsingle, add_zero,
      show ({0} : Finset E) = 0 by rfl] using h

/-- Adjoining a point in the convex hull leaves a monotone, jointly convex
diagonal price unchanged. -/
theorem price_insert_of_mem_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) :
    δ (insert z S) = δ S := by
  refine le_antisymm (?_ : z ∈ {w : E | δ (insert w S) ≤ δ S})
    (hmono hS (Finset.subset_insert _ _))
  apply convexHull_min (t := {w : E | δ (insert w S) ≤ δ S}) _ _ hz
  · intro x hx
    simp [Finset.insert_eq_of_mem hx]
  · intro x hx y hy a b ha hb hab
    let P := S.image (fun s ↦ (s, s))
    have h := hjoint (insert (x, y) P) (Finset.insert_nonempty _ _) a b ha hb hab
    have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
    simp [P, Finset.image_image, Function.comp_def, hid] at h
    change δ (insert (a • x + b • y) S) ≤ δ S
    change δ (insert x S) ≤ δ S at hx
    change δ (insert y S) ≤ δ S at hy
    calc
      _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
      _ ≤ a * δ S + b * δ S := add_le_add
        (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

/-- Adjoining a finite family of points in the convex hull preserves price. -/
theorem price_union_of_subset_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hzS := hT (Finset.mem_insert_self z T)
    have hT' := fun y (hy : y ∈ T) ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    rw [Finset.union_insert, price_insert_of_mem_convexHull δ hjoint hmono _
      (hS.mono Finset.subset_union_left) (convexHull_mono hsub hzS), ih hT']

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TangentPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One-sided tangent prices of convex dilation profiles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

/-- At the center of a dilation the price vanishes. Nonnegativity then bounds
its increasing secant slopes from below, giving a finite tangent price. -/
theorem exists_tangentPrice {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hconv : ConvexOn ℝ (Icc 0 R) f) (hzero : f 0 = 0)
    (hnonneg : ∀ h ∈ Icc 0 R, 0 ≤ f h) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D) := by
  have hm : MonotoneOn (slope f 0) (Ioo 0 R) :=
    (hconv.monotoneOn_slope_gt ⟨le_rfl, hR.le⟩).mono
      (fun _ hh ↦ ⟨Ioo_subset_Icc_self hh, hh.1⟩)
  have hl : 0 ∈ lowerBounds (slope f 0 '' Ioo 0 R) := by
    rintro _ ⟨h, hh, rfl⟩
    simpa only [slope_def_field, hzero, sub_zero] using
      div_nonneg (hnonneg _ (Ioo_subset_Icc_self hh)) hh.1.le
  have hne : (Ioo 0 R).Nonempty := nonempty_Ioo.mpr hR
  refine ⟨_, le_csInf (hne.image _) hl, ?_⟩
  simpa only [slope_fun_def_field, hzero, sub_zero] using
    hm.tendsto_nhdsWithin_Ioo_right hne ⟨0, hl⟩

/-- Dilating the configuration by a positive factor multiplies its tangent
price by the same factor. -/
theorem tangentPrice_rescale {f : ℝ → ℝ} {D t : ℝ}
    (hf : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D)) (ht : 0 < t) :
    Tendsto (fun h ↦ f (t * h) / h) (𝓝[>] 0) (𝓝 (t * D)) := by
  have hscale : Tendsto (fun h ↦ t * h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero ht).ge
  apply ((hf.comp hscale).const_mul t).congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  dsimp
  field_simp

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PatchPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices on a Euclidean patch and their infinitesimal limits

The synchronized convexity inequality can be used within a bounded patch.
At an interior point every fixed finite configuration lies in the patch
after a sufficiently small dilation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Classical Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eventually_patch_image_subset {C : Set E} {y : E} (hy : y ∈ interior C) (S : Finset E) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (S.image (fun w ↦ y + h • w) : Set E) ⊆ C := by
  have hx (x : E) : Tendsto (fun h : ℝ ↦ y + h • x) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have hc : Continuous (fun h : ℝ ↦ y + h • x) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [(eventually_all_finset S).mpr fun x _ ↦ (hx x) (mem_interior_iff_mem_nhds.mp hy)]
    with h hh
  intro z hz
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hz
  exact hh x hx'

/-- Synchronized interpolation specializes to convexity in the dilation parameter
on any interval for which the dilated sites stay in the patch. -/
theorem JointlyConvexPriceOn.convexOn_dilation {C : Set E} {δ : Finset E → ℝ}
    (hc : JointlyConvexPriceOn C δ) (S : Finset E) (hS : S.Nonempty) (y : E) {I : Set ℝ}
    (hI : Convex ℝ I) (hloc : ∀ t ∈ I, ∀ x ∈ S, y + t • x ∈ C) :
    ConvexOn ℝ I (fun t ↦ δ (S.image (fun x ↦ y + t • x))) := by
  refine ⟨hI, ?_⟩
  intro t ht s hs a b ha hb hab
  let P := S.image (fun x ↦ (y + t • x, y + s • x))
  have hP : ∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hloc t ht x hx, hloc s hs x hx⟩
  have h := hc P (hS.image _) hP a b ha hb hab
  have haff (x : E) : a • (y + t • x) + b • (y + s • x) = y + (a * t + b * s) • x := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
      hab, one_smul, add_smul]
  simpa only [P, Finset.image_image, Function.comp_def, haff, smul_eq_mul] using h

/-- The tangent price exists simultaneously on all finite configurations at an
interior point. Nonnegativity bounds the convex secant slopes from below. -/
theorem exists_tangentPriceAt {C : Set E} {δ : Finset E → ℝ} (hc : JointlyConvexPriceOn C δ)
    {y : E} (hy : y ∈ interior C) (hy0 : δ {y} = 0)
    (hnonneg : ∀ (S : Finset E), S.Nonempty → (S : Set E) ⊆ C → 0 ≤ δ S) :
    ∃ D : Finset E → ℝ, IsTangentPriceAt δ y D := by
  have hex (S : Finset E) (hS : S.Nonempty) :
      ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
        (𝓝[>] 0) (𝓝 l) := by
    obtain ⟨R, hR, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_patch_image_subset hy S)
    have hI (t : ℝ) (ht : t ∈ Icc 0 R) : (S.image (fun x ↦ y + t • x) : Set E) ⊆ C := by
      rcases ht.1.eq_or_lt with h | h
      · subst t
        simpa [Finset.image_const hS] using interior_subset hy
      · exact hsub ⟨h, ht.2⟩
    apply exists_tangentPrice hR (hc.convexOn_dilation S hS y (convex_Icc _ _)
      (fun t ht x hx ↦ hI t ht (Finset.mem_image_of_mem _ hx)))
    · simpa [Finset.image_const hS] using hy0
    · exact fun t ht ↦ hnonneg _ (hS.image _) (hI t ht)
  refine ⟨fun S ↦ if hS : S.Nonempty then (hex S hS).choose else 0, ?_⟩
  intro S hS
  simpa [hS] using (hex S hS).choose_spec.2

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_EuclideanPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal price inequalities on an embedded Euclidean patch

These properties are the inputs to the geometric part of the flat
diagonal law. Joint convexity and the metric bounds are only needed within
the embedded patch. Monotonicity and intersecting submodularity are properties
of the price on finite collections of sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace DiagonalPriceLawsOn

variable {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)

include H

theorem singleton {a : E} (ha : a ∈ C) : δ {a} = 0 := by
  simpa using H.wire a ha a ha

theorem pair {a b : E} (ha : a ∈ C) (hb : b ∈ C) : δ {a,b} = dist a b := by
  exact H.wire a ha b hb

theorem nonneg (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) : 0 ≤ δ S := by
  obtain ⟨x, hx⟩ := hS
  exact (H.singleton (hSC hx)).symm.le.trans (H.monotone (Finset.singleton_subset_iff.mpr hx))

end DiagonalPriceLawsOn

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ConvexPatch
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering a convex dilation profile from its one-sided slopes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped Topology

private theorem convexPatch_tendsto_increment {f : ℝ → ℝ} {t : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (ht : t ∈ Ioo 0 1) :
    Tendsto (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) (𝓝 (derivWithin f (Ioi t) t)) := by
  have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
  have hd := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hti
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact lt_add_of_pos_right t hh
  simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd).comp hshift

/-- The last real-variable step of the flat diagonal law. Here `f t` is the price
of the configuration dilated by `t` and `W` is its normalized mean width. -/
theorem convexPatch_price_eq_of_increment_limsup {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1,
      limsup (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) ≤ W) :
    f 1 = W := by
  have hderiv₀ : HasDerivWithinAt f W (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
    change Tendsto (fun h ↦ slope f 0 h) _ _
    simpa only [slope_def_field, hzero, sub_zero] using htangent
  have hline : EqOn f (fun t ↦ W * t) (Ioo 0 1) := by
    intro t ht
    have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
    have hlim := convexPatch_tendsto_increment hconv ht
    have hupper := hinc t ht
    rw [hlim.limsup_eq] at hupper
    have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hlo := hconv.le_slope_of_hasDerivWithinAt_Ioi h₀ (interior_subset hti) ht.1 hderiv₀
    have hhi := (hconv.slope_le_leftDeriv_of_mem_interior h₀ hti ht.1).trans
      ((hconv.leftDeriv_le_rightDeriv_of_mem_interior hti).trans hupper)
    have heq := le_antisymm hhi hlo
    simp only [slope_def_field, hzero, sub_zero] at heq
    exact (div_eq_iff ht.1.ne').mp heq
  have hclosed := hline.of_subset_closure hcont (continuous_const.mul continuous_id).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  simpa using hclosed (right_mem_Icc.mpr zero_le_one)

/-- Version of the convex patch argument using an eventual epsilon bound for
each interior difference quotient. -/
theorem convexPatch_price_eq_of_eventually_increment_le {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1, ∀ ε > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (f (t + h) - f t) / h ≤ W + ε) :
    f 1 = W := by
  apply convexPatch_price_eq_of_increment_limsup hconv hcont hzero htangent
  intro t ht
  have hlim := convexPatch_tendsto_increment hconv ht
  rw [hlim.limsup_eq]
  exact le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto hlim (hinc t ht ε hε)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PatchIncrement
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding the price of an insertion by its price on an inner patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

/-- Monotonicity extends the one-site inequality to insertions already present in the
larger configuration. -/
theorem price_increment_le_of_subset {α : Type*} (δ : Finset α → ℝ)
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {I A : Finset α}
    (hI : I.Nonempty) (hIA : I ⊆ A) (z : α) :
    δ (insert z A) - δ A ≤ δ (insert z I) - δ I := by
  by_cases hz : z ∈ A
  · rw [Finset.insert_eq_of_mem hz, sub_self, sub_nonneg]
    exact hmono hI (Finset.subset_insert z I)
  · exact intersectingSubmodular_iff_diminishingIncrements.mp hsub hI hIA hz

/-- If every point of the patch lies in the convex hull of the configuration,
its insertion cost bounds the insertion cost for the whole configuration. -/
theorem price_increment_le_of_hull_patch {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    {S P : Finset E}
    (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) → δ (S ∪ T) = δ S)
    (hP : P.Nonempty)
    (hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E)) (z : E) :
    δ (insert z S) - δ S ≤ δ (insert z P) - δ P := by
  have h := price_increment_le_of_subset δ hmono hsub hP (Finset.subset_union_right (s₁ := S)) z
  rw [hhull P hPS] at h
  exact (sub_le_sub_right (hmono (Finset.insert_nonempty z S)
    (Finset.insert_subset_insert z Finset.subset_union_left)) _).trans h

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GaussianTies
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniqueness of projections of a finite set in a Gaussian direction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A tie between two distinct points has Gaussian measure zero, since their
difference gives a one-dimensional projection of positive variance. -/
theorem measure_projection_tie_eq_zero {x y : E} (hxy : x ≠ y) :
    stdGaussian E {u : E | ⟪u, x⟫ = ⟪u, y⟫} = 0 := by
  let L : StrongDual ℝ E := innerSL ℝ (x - y)
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have : NullSingletonClass ((stdGaussian E).map L) := by
    rw [IsGaussian.map_eq_gaussianReal]
    apply nullSingletonClass_gaussianReal
    rw [variance_dual_stdGaussian, ne_eq, Real.toNNReal_eq_zero, not_le]
    simpa only [L, innerSL_apply_norm] using sq_pos_of_pos hnorm
  have hzero := measure_singleton (μ := (stdGaussian E).map L) (0 : ℝ)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hzero
  convert hzero using 2
  all_goals try with_reducible_and_instances rfl
  ext u
  change ⟪u, x⟫ = ⟪u, y⟫ ↔ ⟪x - y, u⟫ = 0
  rw [real_inner_comm u (x - y), inner_sub_right, sub_eq_zero]

/-- Almost every Gaussian direction separates every pair in a finite point set. -/
theorem ae_no_ties (S : Finset E) :
    ∀ᵐ u ∂stdGaussian E, ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y := by
  apply (ae_ball_iff S.countable_toSet).2
  intro x _
  apply (ae_ball_iff S.countable_toSet).2
  intro y _
  by_cases hxy : x = y
  · exact Filter.Eventually.of_forall fun _ _ ↦ hxy
  have h : ∀ᵐ u ∂stdGaussian E, ⟪u, x⟫ ≠ ⟪u, y⟫ := by
    simpa only [ae_iff, not_not] using measure_projection_tie_eq_zero hxy
  filter_upwards [h] with u hu heq using False.elim (hu heq)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_WidthPartition
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Splitting mean width over the maximizing sites

The normal cones cover all directions and have Gaussian-null pairwise overlaps.
This yields the sum of the marginal integrals at the end of the flat diagonal law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mem_normalConeAtZero_centeredSites (S : Finset E) (v u : E) :
    u ∈ normalConeAtZero (centeredSites S v) ↔ ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := by
  simp [normalConeAtZero, centeredSites, inner_sub_right]

theorem sum_normalCone_indicators {S : Finset E} (h0 : 0 ∈ S) (u : E)
    (htie : ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y) :
    ∑ v ∈ S, (normalConeAtZero (centeredSites S v)).indicator (fun g ↦ max ⟪g, v⟫ 0) u =
      support S ⟨0, h0⟩ u := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' (s := S) ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)
  change support S ⟨0, h0⟩ u = ⟪u, v⟫ at hmax
  have hu : ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := fun w hw ↦
    (S.le_sup' (fun x ↦ ⟪u, x⟫) hw).trans_eq hmax
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [Set.indicator_of_mem ((mem_normalConeAtZero_centeredSites S v u).mpr hu)]
    exact (max_eq_left ((support_nonneg_of_zero_mem h0 u).trans_eq hmax)).trans hmax.symm
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro h
    have hle := (mem_normalConeAtZero_centeredSites S w u).mp h v hv
    exact hne (htie w hw v hv (le_antisymm (hu w hw) hle))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Summing over all original sites gives the width exactly when the origin is
among the sites. The Gaussian hyperplanes on which the maximizer ties are null. -/
theorem sum_normalCone_marginals {S : Finset E} (h0 : 0 ∈ S) :
    ∑ v ∈ S, Real.sqrt (2 * Real.pi) *
      ∫ u in normalConeAtZero (centeredSites S v), max ⟪u, v⟫ 0 ∂stdGaussian E =
      meanWidth S ⟨0, h0⟩ := by
  rw [← Finset.mul_sum]
  unfold meanWidth
  congr 1
  simp_rw [← integral_indicator (measurableSet_normalConeAtZero _)]
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((ae_no_ties S).mono fun u hu ↦ sum_normalCone_indicators h0 u hu)
  · intro v _
    exact ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) v |>.sup
      (integrable_const 0)).indicator (measurableSet_normalConeAtZero _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_LocalPatch
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local comparison at a site of a convex Euclidean patch

To estimate the increment when a new site separates from an old one, shrink
the configuration about the old site. The contracted points lie in its convex
hull. On dividing by the step size, the prices of the contracted configurations
converge to the tangent mean widths. Taking the dilation to infinity isolates
the directions that support the original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (δ : Finset E → ℝ)
  (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
  (hsub : IntersectingSubmodular δ)
  {S : Finset E}
  (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) →
    δ (S ∪ T) = δ S)

include hmono hsub hhull

omit [BorelSpace E] in
/-- At a fixed dilation `M`, the price increment at a site is bounded to
first order by the width increment of the centered dilate. -/
theorem eventually_price_increment_div_le_dilated {y : E} (hy : y ∈ S) (v : E)
    (htangent : HasTangentMeanWidth δ y) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    let U := (centeredSites S y).image (M • ·)
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      meanWidth (insert v U) (Finset.insert_nonempty _ _) -
      meanWidth U ((Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _) + ε := by
  let U := (centeredSites S y).image (M • ·)
  have hU : U.Nonempty := (Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _
  have hlim := (htangent (insert v U) (Finset.insert_nonempty _ _)).sub (htangent U hU)
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM), happ] with h hh hbound
  let P := U.image (fun w ↦ y + h • w)
  have hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rw [smul_smul]
    apply segment_subset_convexHull (s := (S : Set E)) hy ha
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨mul_nonneg hh.1.le hM.le, ((lt_div_iff₀ hM).mp hh.2).le⟩
  have hinc := price_increment_le_of_hull_patch δ hmono hsub hhull (hU.image _) hPS
    (y + h • v)
  simp only [Finset.image_insert, ← sub_div] at hbound
  exact (div_le_div_of_nonneg_right hinc hh.1.le).trans hbound.le

/-- Upper right marginal price at a site in terms of the positive part of the
motion projected onto directions supporting that site. -/
theorem eventually_price_increment_div_le_normalCone {y : E} (hy : y ∈ S)
    (v : E) (htangent : HasTangentMeanWidth δ y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      Real.sqrt (2 * Real.pi) *
        (∫ u in normalConeAtZero (centeredSites S y), max ⟪u, v⟫ 0 ∂stdGaussian E) + ε := by
  have h0 : 0 ∈ centeredSites S y := Finset.mem_image.mpr ⟨y, hy, sub_self y⟩
  have hlim := tendsto_meanWidth_insert_smul_sub h0 v
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨M, hM, hnear⟩ := ((eventually_gt_atTop (0 : ℝ)).and happ).exists
  filter_upwards [eventually_price_increment_div_le_dilated δ hmono hsub hhull hy v htangent
    hM (half_pos hε)] with h hbound
  linarith

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_FlatPatch
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from interior tangent prices to the price of a Euclidean patch

At a positive dilation, the marginal bound at each occupied site involves its
normal cone. These cones partition the Gaussian directions up to null sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dilation about the origin preserves the normal cone at the corresponding site. -/
theorem normalConeAtZero_centeredSites_smul (S : Finset E) (v : E) {t : ℝ} (ht : 0 < t) :
    normalConeAtZero (centeredSites (S.image (t • ·)) (t • v)) =
      normalConeAtZero (centeredSites S v) := by
  ext u
  simp [mem_normalConeAtZero_centeredSites, real_inner_smul_right, ht]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The collective dilation increment is at most the sum of the individual
normal-cone marginals, even when several of the new sites coincide. -/
private theorem eventually_dilation_increment_div_le
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (t : ℝ)
    (hlocal : ∀ v ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (insert (t • v + h • v) (S.image (t • ·))) - δ (S.image (t • ·))) / h ≤
        marginal S v + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (S.image ((t + h) • ·)) - δ (S.image (t • ·))) / h ≤ meanWidth S ⟨0, h0⟩ + ε := by
  intro ε hε
  have hS : S.Nonempty := ⟨0, h0⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset S).mpr
    (fun v hv ↦ hlocal v hv (ε / S.card) (div_pos hε hcard))]
    with h (hh : 0 < h) hbound
  have hc := conditioning_image_le hmono hsub (hS.image (t • ·)) S ((t + h) • ·)
  calc
    _ ≤ (∑ v ∈ S, (δ (insert ((t + h) • v) (S.image (t • ·))) - δ (S.image (t • ·)))) / h :=
      div_le_div_of_nonneg_right (by linarith only [hc]) hh.le
    _ = ∑ v ∈ S, (δ (insert (t • v + h • v) (S.image (t • ·))) -
        δ (S.image (t • ·))) / h := by rw [Finset.sum_div]; simp_rw [add_smul]
    _ ≤ ∑ v ∈ S, (marginal S v + ε / S.card) := Finset.sum_le_sum hbound
    _ = meanWidth S ⟨0, h0⟩ + ε := by
      rw [Finset.sum_add_distrib, show ∑ v ∈ S, marginal S v = meanWidth S ⟨0, h0⟩ from
        sum_normalCone_marginals h0, Finset.sum_const, nsmul_eq_mul]
      field_simp

/-- The patch reduction of the flat diagonal law. Translate a relative interior
site to the origin and include it in `S`. The tangent hypothesis is used only at
strictly interior dilations of its vertices. The hull condition concerns the
dilated configurations inside the given patch. -/
theorem flatDiagonalLaw_of_tangentMeanWidth
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (hzero : δ {0} = 0)
    (hhull : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ T : Finset E,
      (T : Set E) ⊆ convexHull ℝ (S.image (t • ·) : Set E) →
      δ (S.image (t • ·) ∪ T) = δ (S.image (t • ·)))
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ δ (S.image (t • ·))))
    (hcont : ContinuousOn (fun t : ℝ ↦ δ (S.image (t • ·))) (Icc 0 1))
    (htan : ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ S, HasTangentMeanWidth δ (t • v)) :
    δ S = meanWidth S ⟨0, h0⟩ := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have htan₀ : HasTangentMeanWidth δ 0 := by simpa using htan 0 ⟨le_rfl, zero_lt_one⟩ 0 h0
  have h := convexPatch_price_eq_of_eventually_increment_le hconv hcont
    (by simpa [Finset.image_const hS] using hzero) (by simpa using htan₀ S hS) ?_
  · simpa using h
  · intro t ht
    apply eventually_dilation_increment_div_le δ hmono hsub h0 t
    intro v hv ε hε
    have hy := Finset.mem_image_of_mem (t • ·) hv
    have hlocal := eventually_price_increment_div_le_normalCone δ
      (fun _ _ _ h ↦ hmono h) hsub (hhull t ht) hy v
      (htan t ⟨ht.1.le, ht.2⟩ v hv) hε
    simpa only [marginal, normalConeAtZero_centeredSites_smul S v ht.1] using hlocal

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PriceContinuity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform support bounds control polytope prices

A fixed polytope containing the unit ball absorbs errors in support values.
Separation of a point from a finite convex hull detects inclusion by testing
against unit vectors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped RealInnerProductSpace Classical Pointwise
open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mem_hull_of_forall_unit (T : Finset E) (hT : T.Nonempty) (x : E)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ y ∈ convexHull ℝ (T : Set E), ⟪u, x⟫ ≤ ⟪u, y⟫) :
    x ∈ convexHull ℝ (T : Set E) := by
  by_contra hx
  obtain ⟨f, c, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (T.finite_toSet.isClosed_convexHull ℝ) hx
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (y : E) : ⟪w, y⟫ = f y := InnerProductSpace.toDual_symm_apply
  have hpos : 0 < ‖w‖ := by
    by_contra! hn
    have hw0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hz (y : E) : f y = 0 := by simpa [hw0] using (hw y).symm
    obtain ⟨t, ht⟩ := hT
    exact (lt_irrefl (0 : ℝ)) (by simpa [hz] using (hf t (subset_convexHull ℝ _ ht)).trans hfx)
  obtain ⟨y, hy, hxy⟩ := h (‖w‖⁻¹ • w) (by simp [norm_smul, hpos.ne'])
  simp only [real_inner_smul_left, hw] at hxy
  exact (not_le.mpr ((hf y hy).trans hfx)) (le_of_mul_le_mul_left hxy (inv_pos.mpr hpos))

private theorem subset_hull_add_of_support_le (S T Q : Finset E) (hS : S.Nonempty)
    (hT : T.Nonempty) (hQ : Q.Nonempty)
    (hball : closedBall (0 : E) 1 ⊆ convexHull ℝ (Q : Set E))
    (ε : ℝ)
    (h : ∀ u ∈ sphere (0 : E) 1, support S hS u ≤ support T hT u + ε) :
    (S : Set E) ⊆ convexHull ℝ ((T + Q.image (ε • ·) : Finset E) : Set E) := by
  intro x hx
  apply mem_hull_of_forall_unit _ (hT.add (hQ.image _))
  intro u hu
  have hus : u ∈ sphere (0 : E) 1 := by simpa using hu
  obtain ⟨y, hy, hsup⟩ := T.exists_mem_eq_sup' hT (fun y ↦ ⟪u, y⟫)
  refine ⟨y + ε • u, ?_, ?_⟩
  · rw [Finset.coe_add, Finset.coe_image, convexHull_add]
    have hscale : ε • u ∈ convexHull ℝ ((fun y : E ↦ ε • y) '' (Q : Set E)) := by
      change ε • u ∈ convexHull ℝ (ε • (Q : Set E))
      rw [convexHull_smul]
      exact Set.smul_mem_smul_set (hball (sphere_subset_closedBall hus))
    exact Set.add_mem_add (subset_convexHull ℝ (T : Set E) hy) hscale
  · have hl : ⟪u, x⟫ ≤ support S hS u := S.le_sup' _ hx
    have hr : support T hT u = ⟪u, y⟫ := hsup
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, hr] using hl.trans (h u hus)

/-- Uniform support approximation on the unit sphere bounds the price error by
the same error times the price of a fixed polytope containing the unit ball. -/
theorem exists_price_lipschitz_of_jointConvex (δ : Finset E → ℝ)
    (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) :
    ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
          |δ S - δ T| ≤ C * ε := by
  obtain ⟨Q, hQball, _⟩ := (convex_closedBall (0 : E) 1).exists_subset_interior_convexHull_finset_of_isCompact
    (isCompact_closedBall _ _) (t := Set.univ) Filter.univ_mem
  have hball := hQball.trans interior_subset
  have hQ : Q.Nonempty := by
    by_contra! h
    subst Q
    simpa using hball (show (0 : E) ∈ closedBall 0 1 by simp)
  refine ⟨δ Q, ?_⟩
  intro ε he S T hS hT h
  have hdir (A B : Finset E) (hA : A.Nonempty) (hB : B.Nonempty)
      (hAB : ∀ u ∈ sphere (0 : E) 1, support A hA u ≤ support B hB u + ε) :
      δ A ≤ δ B + ε * δ Q := by
    let P := B + Q.image (ε • ·)
    have hP : P.Nonempty := hB.add (hQ.image _)
    have hsub := subset_hull_add_of_support_le A B Q hA hB hQ hball ε hAB
    calc
      δ A ≤ δ (P ∪ A) := hmono hA Finset.subset_union_right
      _ = δ P := price_union_of_subset_convexHull δ hjoint hmono P A hP hsub
      _ ≤ δ B + δ (Q.image (ε • ·)) := price_add_le_of_jointConvex δ hjoint hscale
        B _ hB (hQ.image _)
      _ = _ := by rw [hscale Q hQ ε he]
  have hST := hdir S T hS hT (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).2])
  have hTS := hdir T S hT hS (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).1])
  rw [mul_comm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SegmentAdditivity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adding a segment to a polytope

The homogeneous-flat part of the flat diagonal law glues together translated
vertex lists along the direction of a segment. Intersecting submodularity
controls the price of every successive translate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

private theorem subset_translates (S : Finset E) (v : E) (n : ℕ) :
    S ⊆ translates S v n := by
  cases n with
  | zero => rfl
  | succ n => exact Finset.subset_union_left

private theorem mem_lastTranslate {S : Finset E} {x : E} (hx : x ∈ S) (v : E) (n : ℕ) :
    x + n • v ∈ translates S v n := by
  induction n with
  | zero => simpa [translates] using hx
  | succ n ih =>
    apply Finset.mem_union_right
    rw [succ_nsmul, ← add_assoc]
    exact Finset.add_mem_add ih (Finset.mem_singleton_self _)

private theorem price_translates_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ) (S : Finset E) (hS : S.Nonempty) (v : E) (n : ℕ) :
    δ (translates S v n) ≤ δ S + n * (δ (S ∪ (S + {v})) - δ S) := by
  induction n with
  | zero => simp [translates]
  | succ n ih =>
    let P := translates S v n
    have hSP : S ⊆ P := subset_translates S v n
    have hP := hS.mono hSP
    let X := P + {v}
    let B := S ∪ (S + {v})
    have hSX : S + {v} ⊆ X := Finset.add_subset_add_right hSP
    have hSB : S + {v} ⊆ B := Finset.subset_union_right
    have hSI : S + {v} ⊆ X ∩ B := Finset.subset_inter hSX hSB
    have hS' : (S + {v}).Nonempty := hS.add (Finset.singleton_nonempty _)
    have hU : X ∪ B = translates S v (n+1) := by
      change X ∪ (S ∪ (S + {v})) = S ∪ X
      ext x
      simp only [Finset.mem_union]
      grind
    have hstep := hsubmod (A := X) (B := B) (hS'.mono hSI)
    have hinter := hmono hS' hSI
    have hX : δ X = δ P := htrans P hP v
    rw [hU, hX] at hstep
    rw [htrans S hS v] at hinter
    dsimp [B, P] at hstep
    push_cast
    linarith

variable [NormedSpace ℝ E]

/-- For a translation-invariant, monotone, intersecting-submodular price which is
subadditive for Minkowski addition and agrees with distance on pairs, adding
a segment of displacement `v` increases the price by exactly `‖v‖`. -/
theorem price_add_segment (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hpair : ∀ x y : E, δ {x, y} = dist x y)
    (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ := by
  have hseg : S + {0, v} = S ∪ (S + {v}) := by
    rw [show ({0, v} : Finset E) = {0} ∪ {v} by simp, Finset.add_union]
    change S + 0 ∪ (S + {v}) = _
    rw [add_zero]
  apply le_antisymm
  · simpa [hpair] using hsubadd S {0, v} hS (Finset.insert_nonempty _ _)
  rw [hseg]
  obtain ⟨x, hx⟩ := hS
  by_contra! hlt
  have hgap : 0 < ‖v‖ - (δ (S ∪ (S + {v})) - δ S) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (δ S / (‖v‖ - (δ (S ∪ (S + {v})) - δ S)))
  have hlarge := (div_lt_iff₀ hgap).mp hn
  have hupper := price_translates_le δ hmono htrans hsubmod S ⟨x, hx⟩ v n
  have hmem : ({x, x + n • v} : Finset E) ⊆ translates S v n := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨subset_translates S v n hx, mem_lastTranslate hx v n⟩
  have hlower := hmono (Finset.insert_nonempty _ _) hmem
  rw [hpair, dist_eq_norm', add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_natCast] at hlower
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleAdditivity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adding a triangle to a polytope

Adding a triangle and then its negative has the same effect as adding the
segments along its three oriented edges. Segment additivity and the planar
triangle law therefore force additivity upon just the first addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

/-- Differences of triangle vertices are precisely the subset sums of the three
oriented edge vectors. The identity also holds for degenerate triangles. -/
theorem triangle_add_neg_eq_segments (x y z : E) :
    ({x, y, z} : Finset E) + {-x, -y, -z} =
      ({0, y - x} : Finset E) + {0, z - y} + {0, x - z} := by
  ext t
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, zero_add, add_zero]
  simp only [or_and_right, exists_or, exists_eq_left']
  abel_nf
  tauto

/-- For a subadditive price with exact segment additivity and the planar triangle
law, Minkowski addition of a triangle is exactly additive. -/
theorem price_add_triangle (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsegment : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {0, v}) = δ S + ‖v‖)
    (htriangle : ∀ x y z : E, δ {x, y, z} = (dist x y + dist y z + dist z x) / 2)
    (S : Finset E) (hS : S.Nonempty) (x y z : E) :
    δ (S + {x, y, z}) = δ S + δ {x, y, z} := by
  let T : Finset E := {x, y, z}
  let U : Finset E := {-x, -y, -z}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  have hsum : δ ((S + T) + U) = δ S + (dist x y + dist y z + dist z x) := by
    rw [add_assoc, triangle_add_neg_eq_segments, ← add_assoc, ← add_assoc]
    repeat rw [hsegment _ _ _]
    · simp only [dist_eq_norm']
      ring
    all_goals repeat first | apply Finset.Nonempty.add | exact Finset.insert_nonempty _ _ | exact hS
  have h₂ := hsubadd (S + T) U (hS.add hT) hU
  rw [hsum] at h₂
  have hpriceT := htriangle x y z
  have hpriceU := htriangle (-x) (-y) (-z)
  simp only [dist_neg_neg] at hpriceU
  change δ (S + T) = δ S + δ T
  change δ T = _ at hpriceT
  change δ U = _ at hpriceU
  exact le_antisymm (hsubadd S T hS hT) (by linarith)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_MinkowskiSupport
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support functions of Minkowski sums and continuity of Gaussian mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support functions add under Minkowski addition of finite configurations. -/
theorem support_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (fun v ↦ ⟪u, v⟫) hx) (T.le_sup' (fun v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' hS (fun v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' hT (fun v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (fun v ↦ ⟪u, v⟫) (Finset.add_mem_add hx hy)

theorem sphereSupport_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    sphereSupport (S + T) (hS.add hT) = sphereSupport S hS + sphereSupport T hT := by
  ext u
  exact support_add S T hS hT u

theorem sphereSupport_zero : sphereSupport ({0} : Finset E) (Finset.singleton_nonempty _) = 0 := by
  ext u
  simp [sphereSupport, support]

theorem support_smul_direction (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support S hS (a • u) = a * support S hS u := by
  unfold support
  simpa only [real_inner_smul_left, Function.comp_def] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

/-- Adjoining sites in the convex hull preserves the support function. -/
theorem support_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) (u : E) :
    support (S ∪ T) (hS.mono Finset.subset_union_left) u = support S hS u := by
  have hc : Convex ℝ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hbound : (S : Set E) ⊆ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    fun _ hx ↦ Finset.le_sup' (fun w : E ↦ ⟪u, w⟫) hx
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hbound h
    · exact convexHull_min hbound hc (hT h)
  · apply Finset.sup'_le
    intro x hx
    exact Finset.le_sup' _ (Finset.mem_union_left T hx)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Adjoining finitely many points in the convex hull preserves mean width. -/
theorem meanWidth_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    meanWidth (S ∪ T) (hS.mono Finset.subset_union_left) = meanWidth S hS := by
  simp only [meanWidth, funext (support_union_of_subset_convexHull hS hT)]

theorem meanWidth_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth (S + T) (hS.add hT) = meanWidth S hS + meanWidth T hT := by
  simp only [meanWidth, support_add S T hS hT, integral_add (integrable_support S hS) (integrable_support T hT),
    mul_add]

/-- Uniform error on unit directions bounds the error in Gaussian mean width. -/
theorem abs_meanWidth_sub_le (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ}
    (hclose : ∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) :
    |meanWidth S hS - meanWidth T hT| ≤
      (Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E) * ε := by
  have pointwise (u : E) : |support S hS u - support T hT u| ≤ ε * ‖u‖ := by
    by_cases hu : u = 0
    · simp [hu, support]
    let w := NormedSpace.normalize u
    have hw : w ∈ sphere (0 : E) 1 := by simp [w, NormedSpace.norm_normalize hu]
    have heq : ‖u‖ • w = u := NormedSpace.norm_smul_normalize u
    calc
      _ = ‖u‖ * |support S hS w - support T hT w| := by
        conv_lhs => rw [← heq]
        rw [support_smul_direction _ _ _ (norm_nonneg u), support_smul_direction _ _ _ (norm_nonneg u),
          ← mul_sub, abs_mul, abs_norm]
      _ ≤ ε * ‖u‖ := (mul_le_mul_of_nonneg_left (hclose w hw) (norm_nonneg u)).trans_eq (mul_comm _ _)
  have integralBound := norm_integral_le_of_norm_le
    (f := fun u ↦ support S hS u - support T hT u)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.const_mul ε)
    (Eventually.of_forall pointwise)
  simp only [Real.norm_eq_abs, integral_const_mul] at integralBound
  rw [meanWidth, meanWidth, ← mul_sub, ← integral_sub (integrable_support S hS) (integrable_support T hT),
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left integralBound (Real.sqrt_nonneg _)).trans_eq (by ring)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_RieszSplit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decomposition of a real continuous functional into positive functionals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem norm_sup_zero_add_le (f g : C(X, ℝ)) :
    ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |max (f x + g x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have hf := (f ⊔ 0).apply_le_norm x
    have hg := (g ⊔ 0).apply_le_norm x
    change max (f x) 0 ≤ _ at hf
    change max (g x) 0 ≤ _ at hg
    exact add_le_add ((le_max_left _ _).trans hf) ((le_max_left _ _).trans hg)
  · positivity

private theorem norm_sup_zero_smul (c : ℝ) (hc : 0 ≤ c) (f : C(X, ℝ)) :
    ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
  have h : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    ext x
    change max (c * f x) 0 = c * max (f x) 0
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem norm_le_parts (f : C(X, ℝ)) : ‖f‖ ≤ ‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have hf := (f ⊔ 0).apply_le_norm x
  have hn := ((-f) ⊔ 0).apply_le_norm x
  change max (f x) 0 ≤ _ at hf
  change max (-f x) 0 ≤ _ at hn
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (-f x) 0, norm_nonneg (f ⊔ 0)]
  · linarith [le_max_left (f x) 0, norm_nonneg ((-f) ⊔ 0)]

/-- Every real continuous functional on continuous functions on a compact space
is the difference of two positive linear maps. -/
theorem exists_positiveLinearMap_sub (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f, L f = P f - N f := by
  let D : Submodule ℝ (C(X, ℝ) × C(X, ℝ)) :=
    { carrier := {p | p.1 = p.2}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ congrArg₂ (· + ·) ha hb
      smul_mem' := fun c _ ha ↦ congrArg (c • ·) ha }
  let F : (C(X, ℝ) × C(X, ℝ)) →ₗ.[ℝ] ℝ :=
    ⟨D, L.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp D.subtype)⟩
  let B (p : C(X, ℝ) × C(X, ℝ)) := ‖L‖ * (‖p.1 ⊔ 0‖ + ‖(-p.2) ⊔ 0‖)
  obtain ⟨G, hdiag, hG⟩ := exists_extension_of_le_sublinear F B
    (by
      intro c hc p
      change ‖L‖ * (‖(c • p.1) ⊔ 0‖ + ‖(-(c • p.2)) ⊔ 0‖) = c * B p
      rw [← smul_neg, norm_sup_zero_smul c hc.le, norm_sup_zero_smul c hc.le]
      dsimp [B]
      ring)
    (by
      intro p q
      change ‖L‖ * (‖(p.1 + q.1) ⊔ 0‖ + ‖(-(p.2 + q.2)) ⊔ 0‖) ≤ B p + B q
      rw [neg_add]
      dsimp [B]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
      linarith [norm_sup_zero_add_le p.1 q.1, norm_sup_zero_add_le (-p.2) (-q.2)])
    (by
      intro p
      have hp : p.val.1 = p.val.2 := p.property
      change L p.val.1 ≤ ‖L‖ * (‖p.val.1 ⊔ 0‖ + ‖(-p.val.2) ⊔ 0‖)
      rw [← hp]
      exact (le_abs_self _).trans <| (L.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (norm_le_parts _) L.opNorm_nonneg)
  let P := G.comp (LinearMap.inl ℝ C(X, ℝ) C(X, ℝ))
  let N := -G.comp (LinearMap.inr ℝ C(X, ℝ) C(X, ℝ))
  have hP (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ P f := by
    have h := hG (-f, 0)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    have hneg : (-f, (0 : C(X, ℝ))) = -(f, 0) := by simp
    have hbound : B (-f, 0) = 0 := by simp [B, sup_eq_right.mpr hf']
    rw [hbound, hneg, map_neg, neg_nonpos] at h
    exact h
  have hN (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ N f := by
    have h := hG (0, f)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    simpa [B, sup_eq_right.mpr hf', N] using h
  refine ⟨{ P with monotone' := fun a b h ↦ ?_ }, { N with monotone' := fun a b h ↦ ?_ }, ?_⟩
  · simpa using hP (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · simpa using hN (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · intro f
    have h := (hdiag ⟨(f, f), rfl⟩).symm
    change L f = G (f, 0) - -G (0, f)
    change L f = G (f, f) at h
    rw [h, sub_neg_eq_add, ← map_add]
    simp

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IntervalMoments
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moment determinacy for measures concentrated on a bounded interval -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-- Two finite measures concentrated on a bounded interval and having equal moments
in every natural degree are equal. -/
theorem measure_eq_of_moments_of_mem_Icc {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  have hdom (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      integrableExpSet id ξ = univ :=
    eq_univ_of_forall fun _ ↦ integrable_exp_mul_of_mem_Icc aemeasurable_id hξ
  have hhol (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      AnalyticOnNhd ℂ (complexMGF id ξ) univ := by
    simpa [hdom ξ hξ] using (analyticOnNhd_complexMGF (X := id) (μ := ξ))
  have hder (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) (n : ℕ) :
      iteratedDeriv n (complexMGF id ξ) 0 = ((∫ x, x ^ n ∂ξ : ℝ) : ℂ) := by
    rw [iteratedDeriv_complexMGF (by simp [hdom ξ hξ])]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal]
  apply Measure.ext_of_complexMGF_id_eq
  apply (hhol μ hμ).eq_of_eventuallyEq (hhol ν hν) (z₀ := 0)
  have hμseries := ((hhol μ hμ) 0 (mem_univ _)).hasFPowerSeriesAt
  have hνseries := ((hhol ν hν) 0 (mem_univ _)).hasFPowerSeriesAt
  simp_rw [hder μ hμ, hm] at hμseries
  simp_rw [hder ν hν] at hνseries
  filter_upwards [hμseries.eventually_hasSum_sub, hνseries.eventually_hasSum_sub] with z hz hz'
  exact hz.unique hz'

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SphereProjections
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Determining a sphere measure from half-line projections -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric Set
open scoped InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1

/-- The projected laws on closed negative hemispheres determine a finite sphere measure.
The opposite direction recovers the positive hemisphere. -/
theorem sphereMeasure_eq_of_negative_projection (ξ η : Measure S)
    [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (h : ∀ z : E, (ξ.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)
      = (η.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)) :
    ξ = η := by
  let p (z : E) (x : S) := ⟪(x : E), z⟫_ℝ
  have hp (z : E) : Measurable (p z) := (continuous_subtype_val.inner continuous_const).measurable
  have hneg (z : E) : (ξ.map (p z)).restrict (Iic 0) = (η.map (p z)).restrict (Iic 0) := by
    rw [Measure.restrict_map (hp z) measurableSet_Iic, Measure.restrict_map (hp z) measurableSet_Iic]
    simpa [p, preimage, Iic] using h z
  have hpos (z : E) : (ξ.map (p z)).restrict (Ici 0) = (η.map (p z)).restrict (Ici 0) := by
    have H := congrArg (Measure.map (fun t : ℝ ↦ -t)) (h (-z))
    rw [Measure.map_map measurable_neg (hp (-z)), Measure.map_map measurable_neg (hp (-z))] at H
    rw [Measure.restrict_map (hp z) measurableSet_Ici, Measure.restrict_map (hp z) measurableSet_Ici]
    simpa [p, Function.comp_def, preimage, Ici] using H
  have hproj (z : E) : ξ.map (p z) = η.map (p z) := by
    have H := Measure.restrict_union_congr.mpr ⟨hneg z, hpos z⟩
    simpa using H
  apply (MeasurableEmbedding.subtype_coe (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).map_injective
  apply Measure.ext_of_charFun
  funext z
  rw [ProbabilityTheory.charFun_map_eq_charFun_map_inner_one measurable_subtype_coe.aemeasurable,
    ProbabilityTheory.charFun_map_eq_charFun_map_inner_one (μ := η) measurable_subtype_coe.aemeasurable]
  exact congrArg (fun μ : Measure ℝ ↦ charFun μ 1) (hproj z)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_HemisphereMoments
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovery of a sphere measure from even moments on hemispheres

On the negative hemisphere for a given projection, the squared projection determines
the projection by the negative square root. Its law is compactly supported, so
its moments determine its law. The scalar projections then determine the measure.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Set
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem negativeProjection_eq_of_even_moments
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η] (z : E)
    (hmom : ∀ j : ℕ,
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    (ξ.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) =
    (η.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) := by
  let p (x : Metric.sphere (0 : E) 1) := ⟪(x : E), z⟫
  let H := {x | p x ≤ 0}
  let q := fun x ↦ p x ^ 2
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hH : MeasurableSet H := measurableSet_le hp measurable_const
  have hq : Measurable q := hp.pow_const 2
  have hbound (μ : Measure (Metric.sphere (0 : E) 1)) :
      ∀ᵐ s ∂μ.map q, s ∈ Icc 0 (‖z‖ ^ 2) := by
    apply (ae_map_iff hq.aemeasurable measurableSet_Icc).2
    refine ae_of_all _ fun x ↦ ⟨sq_nonneg _, ?_⟩
    have hpx : |p x| ≤ ‖z‖ := by simpa [p] using abs_real_inner_le_norm (x : E) z
    simpa only [q, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpx 2
  have heq : (ξ.restrict H).map q = (η.restrict H).map q := by
    apply measure_eq_of_moments_of_mem_Icc (hbound _) (hbound _)
    intro j
    rw [integral_map hq.aemeasurable (by fun_prop), integral_map hq.aemeasurable (by fun_prop)]
    simpa only [q, p, H, ← pow_mul] using hmom j
  have hrecover (μ : Measure (Metric.sphere (0 : E) 1)) :
      ((μ.restrict H).map q).map (fun t : ℝ ↦ - Real.sqrt t) = (μ.restrict H).map p := by
    rw [Measure.map_map (by fun_prop) hq]
    refine Measure.map_congr ((ae_restrict_mem hH).mono fun x hx ↦ ?_)
    change -Real.sqrt (p x ^ 2) = p x
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hx, neg_neg]
  exact (hrecover ξ).symm.trans ((congrArg (Measure.map (fun t : ℝ ↦ -Real.sqrt t)) heq).trans
    (hrecover η))

/-- Even projection moments on all closed hemispheres determine a finite measure
on the sphere. -/
theorem sphereMeasure_eq_of_hemisphere_even_moments [FiniteDimensional ℝ E]
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (hmom : ∀ (z v : E) (j : ℕ),
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    ξ = η := by
  apply sphereMeasure_eq_of_negative_projection
  intro z
  exact negativeProjection_eq_of_even_moments ξ η z (hmom z z)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleDensity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian smoothing of the absolute projections in the triangle-density argument -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ContDiff

section

private theorem gaussianAbsProfile_hasDerivAt (a : ℝ) :
    HasDerivAt gaussianAbsProfile (1 - 2 * (gaussianReal 0 1).real (Iic (-a))) a := by
  let μ := gaussianReal 0 1
  let s := Iic (-a)
  let q := s.indicator (fun _ => (2 : ℝ))
  have hms : MeasurableSet s := measurableSet_Iic
  have hq : Integrable q μ := (integrable_const (2 : ℝ)).indicator hms
  have hqint : ∫ x, (1 - q x) ∂μ = 1 - 2 * μ.real s := by
    rw [integral_sub (integrable_const _) hq, integral_indicator hms]
    simp [mul_comm]
  rw [← hqint]
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (F := fun t x : ℝ => |x + t|)
    (F' := fun x => 1 - q x) (bound := fun _ => (1 : ℝ)) (s := univ)
    univ_mem ?_ ?_ ?_ ?_ (integrable_const 1) ?_).2
  · exact Eventually.of_forall fun t => by fun_prop
  · exact (IsGaussian.integrable_id.add (integrable_const a)).abs
  · exact (integrable_const (1 : ℝ) |>.sub hq).aestronglyMeasurable
  · refine ae_of_all _ fun x => LipschitzOnWith.of_dist_le_mul ?_
    intro t ht u hu
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (x + t) (x + u)
  · let : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    filter_upwards [μ.ae_ne (-a)] with x hx
    have H := (hasDerivAt_id a).const_add x
    rcases lt_or_gt_of_ne hx with hl | hl
    · have hmem : x ∈ s := hl.le
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_neg (show x + a < 0 by linarith)).comp a H
    · have hmem : x ∉ s := not_le_of_gt hl
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_pos (show 0 < x + a by linarith)).comp a H

private theorem stdGaussian_cdf_hasDerivAt (a : ℝ) :
    HasDerivAt (fun t => (gaussianReal 0 1).real (Iic t)) (gaussianPDFReal 0 1 a) a := by
  let p := gaussianPDFReal 0 1
  have hp : Continuous p := by unfold p gaussianPDFReal; fun_prop
  have hpint : Integrable p := integrable_gaussianPDFReal 0 1
  have heq : (fun t => (gaussianReal 0 1).real (Iic t)) =
      fun t => (∫ x in Iic 0, p x) + ∫ x in (0 : ℝ)..t, p x := by
    funext t
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x),
      ← intervalIntegral.integral_Iic_sub_Iic hpint.integrableOn hpint.integrableOn]
    ring
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
    hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt).const_add _

/-- Differentiating the smoothed absolute value twice gives twice the standard Gaussian density. -/
theorem gaussianAbsProfile_hasDerivAt_deriv (a : ℝ) :
    HasDerivAt (deriv gaussianAbsProfile) (2 * gaussianPDFReal 0 1 a) a := by
  have hdf := funext fun t => (gaussianAbsProfile_hasDerivAt t).deriv
  rw [hdf]
  have h := (hasDerivAt_const a (1 : ℝ)).sub
    (((stdGaussian_cdf_hasDerivAt (-a)).comp a (hasDerivAt_id a).neg).const_mul 2)
  simpa [Function.comp_def, gaussianPDFReal] using! h

theorem gaussianAbsProfile_smooth : ContDiff ℝ ∞ gaussianAbsProfile := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun a => (gaussianAbsProfile_hasDerivAt a).differentiableAt, ?_⟩
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun a => (gaussianAbsProfile_hasDerivAt_deriv a).differentiableAt, ?_⟩
  rw [funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
  unfold gaussianPDFReal
  fun_prop

/-- All even derivatives at the origin detect a moment, including the constant moment. -/
theorem gaussianAbsProfile_even_deriv_ne_zero (j : ℕ) :
    iteratedDeriv (2 * j) gaussianAbsProfile 0 ≠ 0 := by
  cases j with
  | zero =>
    simp only [Nat.mul_zero, iteratedDeriv_zero, gaussianAbsProfile, add_zero]
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    apply ne_of_gt
    rw [integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) IsGaussian.integrable_id.abs]
    have hs : Function.support (fun x : ℝ => |x|) = ({0} : Set ℝ)ᶜ := by ext x; simp
    simp [hs, measure_compl]
  | succ k =>
    rw [show 2 * (k+1) = 2 * k + 1 + 1 by omega,
      iteratedDeriv_succ', iteratedDeriv_succ',
      funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
    have hp : (fun a => 2 * gaussianPDFReal 0 1 a) =
        fun a : ℝ => (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-(a^2 / 2)) := by
      funext a
      simp [gaussianPDFReal, div_eq_mul_inv, mul_assoc]
    rw [hp, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,
      ← Polynomial.coeff_zero_eq_aeval_zero']
    have hc := Polynomial.coeff_hermite_explicit k 0
    simp at hc
    rw [hc]
    simp [Nat.doubleFactorial_pos _ |>.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Differentiation on compact parameter sets with an integrable signed weight.
The bound on the derivative comes from the continuous kernel on a compact rectangle. -/
private theorem integral_weightedKernel_hasDerivAt {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) (K K' : ℝ × X → ℝ)
    (hK : Continuous K) (hK' : Continuous K')
    (hd : ∀ t x, HasDerivAt (fun s => K (s,x)) (K' (t,x)) t) (a : ℝ) :
    HasDerivAt (fun t => ∫ x, w x * K (t,x) ∂μ) (∫ x, w x * K' (a,x) ∂μ) a := by
  let s := Icc (a - 1) (a + 1)
  have hs : s ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a - 1) (b := a + 1)).prod (isCompact_univ (X := X))).bddAbove_image
    (f := fun p : ℝ × X => |K' p|) hK'.abs.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_univ (X := X)).bddAbove_image
    (f := fun x : X => |K (a,x)|) (hK.comp (continuous_const.prodMk continuous_id)).abs.continuousOn
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => w x * K (t,x)) μ :=
    hw.aestronglyMeasurable.mul (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => w x * K (t,x)) (F' := fun t x => w x * K' (t,x))
    (bound := fun x => |w x| * M) hs (.of_forall hm) ?_ ?_ ?_ (hw.abs.mul_const M) ?_).2
  · apply (hw.abs.mul_const N).mono' (hm a)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hN ⟨x, mem_univ _, rfl⟩) (abs_nonneg _)
  · exact hw.aestronglyMeasurable.mul
      (hK'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ae_of_all _ fun x t ht => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨(t,x), ⟨ht, mem_univ _⟩, rfl⟩) (abs_nonneg _)
  · exact ae_of_all _ fun x t _ => (hd t x).const_mul (w x)

/-- The Gaussian averages used in the proof of triangle density determine every even
moment of a bounded continuous projection. An integrable real weight allows signed measures. -/
theorem even_moments_zero_of_gaussianAbsProfile {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) {u : X → ℝ} (hu : Continuous u)
    (hann : ∀ t : ℝ, ∫ x, w x * gaussianAbsProfile (t * u x) ∂μ = 0) (j : ℕ) :
    ∫ x, w x * u x ^ (2 * j) ∂μ = 0 := by
  let K (n : ℕ) (p : ℝ × X) :=
    u p.2 ^ n * iteratedDeriv n gaussianAbsProfile (p.1 * u p.2)
  have hc (n : ℕ) : Continuous (K n) :=
    ((hu.comp continuous_snd).pow n).mul
      ((gaussianAbsProfile_smooth.continuous_iteratedDeriv n (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
        (continuous_fst.mul (hu.comp continuous_snd)))
  have hz (n : ℕ) : ∀ t : ℝ, ∫ x, w x * K n (t,x) ∂μ = 0 := by
    induction n with
    | zero => simpa [K] using hann
    | succ n ih =>
      intro t
      have hd (a : ℝ) (x : X) : HasDerivAt (fun s => K n (s,x)) (K (n+1) (a,x)) a := by
        have hl := (gaussianAbsProfile_smooth.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)
          (a * u x)).hasDerivAt
        convert! ((hl.comp a ((hasDerivAt_id a).mul_const (u x))).const_mul (u x ^ n)) using 1
        all_goals try with_reducible_and_instances rfl
        simp [K, iteratedDeriv_succ, pow_succ]
        ring
      have H := integral_weightedKernel_hasDerivAt hw (K n) (K (n+1)) (hc n) (hc (n+1)) hd t
      rw [funext ih] at H
      simpa using H.deriv.symm
  have H := hz (2 * j) 0
  simp only [K, zero_mul, ← mul_assoc, integral_mul_const, mul_eq_zero] at H
  exact H.resolve_right (gaussianAbsProfile_even_deriv_ne_zero j)

open scoped RealInnerProductSpace

/-- A finite signed weight on unit vectors annihilating all absolute projections
also annihilates every even power of every linear projection. -/
theorem even_moments_zero_of_abs_projections {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → ℝ} (hw : Integrable w μ) {u : X → E} (hu : Continuous u)
    (hunit : ∀ x, ‖u x‖ = 1) (hann : ∀ g : E, ∫ x, w x * |⟪u x, g⟫| ∂μ = 0)
    (z : E) (j : ℕ) : ∫ x, w x * ⟪u x, z⟫ ^ (2 * j) ∂μ = 0 := by
  apply even_moments_zero_of_gaussianAbsProfile hw (hu.inner continuous_const) _ j
  intro t
  let γ := stdGaussian E
  let F (x : X) (g : E) := w x * |⟪u x, g + t • z⟫|
  have hdist (x : X) : γ.map (innerSL ℝ (u x)) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal]
    simp only [γ, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm, hunit, one_pow, Real.toNNReal_one]
  have hinner (x : X) : w x * gaussianAbsProfile (t * ⟪u x, z⟫) = ∫ g, F x g ∂γ := by
    unfold F gaussianAbsProfile
    rw [← hdist x, integral_map (by fun_prop) (by fun_prop), integral_const_mul]
    simp [inner_add_right, real_inner_smul_right, innerSL_apply_apply ℝ]
  simp_rw [hinner]
  have hFi : Integrable (Function.uncurry F) (μ.prod γ) := by
    refine (hw.abs.mul_prod ((IsGaussian.integrable_id (μ := γ)).norm.add
      (integrable_const ‖t • z‖))).mono' ?_ ?_
    · apply hw.aestronglyMeasurable.comp_fst.mul
      exact ((hu.comp continuous_fst).inner
        (continuous_snd.add continuous_const) (𝕜 := ℝ)).abs.aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      change ‖w p.1 * |⟪u p.1, p.2 + t • z⟫|‖ ≤ |w p.1| * (‖p.2‖ + ‖t • z‖)
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ‖u p.1‖ * ‖p.2 + t • z‖ := abs_real_inner_le_norm _ _
        _ = ‖p.2 + t • z‖ := by rw [hunit, one_mul]
        _ ≤ _ := norm_add_le _ _
  rw [integral_integral_swap hFi]
  simp only [F, hann, integral_zero]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleMeasure
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hemisphere projections determined by triangle supports -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Sph" => Metric.sphere (0 : E) 1

private theorem integrable_sphere {ρ : Measure Sph} [IsFiniteMeasure ρ]
    {f : Sph → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hemisphere_hinge_limit (ρ : Measure Sph) [IsFiniteMeasure ρ] (v w : E) :
    Tendsto (fun a : ℝ => ∫ x : Sph, max (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫ -
      max 0 (a * ⟪(x:E), v⟫) ∂ρ) atTop
      (𝓝 (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ)) := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hH]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Sph => |⟪(x:E), w⟫|)
  · exact .of_forall fun a => by fun_prop
  · refine .of_forall fun a => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    calc
      _ ≤ max 0 ⟪(x:E), w⟫ := by grind
      _ ≤ _ := max_le (abs_nonneg _) (le_abs_self _)
  · exact integrable_sphere (by fun_prop)
  · refine ae_of_all _ fun x => ?_
    by_cases hx : ⟪(x:E), v⟫ ≤ 0
    · rw [indicator_of_mem (show x ∈ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hx)]
    · rw [indicator_of_notMem (show x ∉ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⟪(x:E), w⟫ / ⟪(x:E), v⟫)] with a ha
      have hle := (div_le_iff₀ (lt_of_not_ge hx)).mp ha
      simp [max_eq_left (hle.trans (le_max_right 0 _))]

private theorem abs_projection_hemisphere_eq {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (v w : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂ν := by
  have hinge (b : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂ν := by
    refine tendsto_nhds_unique (hemisphere_hinge_limit μ v b)
      ((hemisphere_hinge_limit ν v b).congr fun a => ?_)
    rw [integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop))]
    have h0 := h (a • v) 0
    simp only [inner_zero_right, max_eq_left (le_max_left _ _), real_inner_smul_right] at h0
    simpa only [real_inner_smul_right, h0] using congrArg
      (· - ∫ x : Sph, max 0 (a * ⟪(x:E), v⟫) ∂ν) (h (a • v) b).symm
  have ha (x : Sph) : |⟪(x:E), w⟫| = max 0 ⟪(x:E), w⟫ + max 0 ⟪(x:E), -w⟫ := by
    rw [inner_neg_right]
    rcases le_total 0 ⟪(x:E), w⟫ with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr, abs_of_nonpos, abs_of_nonneg]
  simp_rw [ha]
  rw [integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)), hinge, hinge]

/-- Finite triangle integrals determine every even moment of the projections of
each closed hemisphere restriction. -/
theorem hemisphere_moments_eq_of_triangle_integrals {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (z v : E) (j : ℕ) :
    (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂μ) =
    ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂ν := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  let α := μ.restrict H
  let β := ν.restrict H
  let ρ := α + β
  let : IsFiniteMeasure α := inferInstanceAs (IsFiniteMeasure (μ.restrict H))
  let : IsFiniteMeasure β := inferInstanceAs (IsFiniteMeasure (ν.restrict H))
  let : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (α + β))
  let : α.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite α ρ
  let : β.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite β ρ
  let w (x : Sph) := (α.rnDeriv ρ x).toReal - (β.rnDeriv ρ x).toReal
  have hα : α ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hβ : β ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hw : Integrable w ρ := by
    have ha := (integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_const (1:ℝ))
    have hb := (integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_const (1:ℝ))
    simpa [w, Pi.sub_def] using ha.sub hb
  have hd {f : Sph → ℝ} (hf : Continuous f) :
      (∫ x, w x * f x ∂ρ) = (∫ x, f x ∂α) - ∫ x, f x ∂β := by
    simp only [w, sub_mul]
    rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_sphere hf))
      ((integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_sphere hf)),
      integral_toReal_rnDeriv_mul hα, integral_toReal_rnDeriv_mul hβ]
  have he := even_moments_zero_of_abs_projections (u := fun x : Sph => (x:E)) hw
    continuous_subtype_val (fun x => by simp) (fun g => ?_) z j
  · rw [hd (by fun_prop)] at he
    exact sub_eq_zero.mp he
  · rw [hd (by fun_prop)]
    exact sub_eq_zero.mpr (abs_projection_hemisphere_eq h v g)

theorem eq_of_triangle_integrals (μ ν : Measure Sph)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν) : μ = ν :=
  sphereMeasure_eq_of_hemisphere_even_moments μ ν (hemisphere_moments_eq_of_triangle_integrals h)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleSpan
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform density from separation of finite Borel measures -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set MeasureTheory
open scoped CompactlySupported

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem exists_measure_of_positiveLinearMap (P : C(X, ℝ) →ₚ[ℝ] ℝ) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂μ = P f := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ P f.toContinuousMap
      map_add' := fun f g ↦ P.map_add _ _
      map_smul' := fun c f ↦ P.map_smul _ _
      monotone' := fun _ _ h ↦ P.monotone h }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f ↦ ?_⟩
  let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure Λ fc

/-- A family which determines finite Borel measures on a compact Hausdorff
space spans a uniformly dense subspace of the real continuous functions. -/
theorem dense_span_of_separates_measures (S : Set C(X, ℝ))
    (hsep : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f ∈ S, ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν) :
    Dense (Submodule.span ℝ S : Set C(X, ℝ)) := by
  intro f
  by_contra hf
  let M := (Submodule.span ℝ S).topologicalClosure
  have hf' : f ∉ M := hf
  obtain ⟨L, c, hM, hfc⟩ := geometric_hahn_banach_closed_point M.convex
    (Submodule.isClosed_topologicalClosure _) hf'
  have hzero (g : C(X, ℝ)) (hg : g ∈ M) : L g = 0 := by
    by_contra h
    have hc := hM ((c / L g) • g) (M.smul_mem _ hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at hc
    exact hc.false
  obtain ⟨P, N, hL⟩ := exists_positiveLinearMap_sub L
  obtain ⟨μ, hμ, hP⟩ := exists_measure_of_positiveLinearMap P
  obtain ⟨ν, hν, hN⟩ := exists_measure_of_positiveLinearMap N
  have heq := hsep μ ν fun g hg ↦ by
    rw [hP, hN]
    exact sub_eq_zero.mp ((hL g).symm.trans
      (hzero g ((Submodule.span ℝ S).le_topologicalClosure (Submodule.subset_span hg))))
  have hLf : L f = 0 := by rw [hL, ← hP, ← hN, heq, sub_self]
  have h0 := hM 0 M.zero_mem
  simp only [map_zero] at h0
  exact (h0.trans hfc).ne' hLf

section

open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Triangle support functions, including degenerate triangles, span a uniformly
dense subspace of the continuous functions on the unit sphere. -/
theorem dense_span_triangleSupports :
    Dense (Submodule.span ℝ (triangleSupports E) : Set C(Metric.sphere (0 : E) 1, ℝ)) := by
  apply dense_span_of_separates_measures
  intro μ ν _ _ h
  apply eq_of_triangle_integrals μ ν
  intro v w
  have htri := h _ ⟨0, v, w, rfl⟩
  simpa only [sphereSupport, ContinuousMap.coe_mk, support,
    Finset.sup'_insert (Finset.insert_nonempty _ _), Finset.sup'_insert (Finset.singleton_nonempty _),
    Finset.sup'_singleton, inner_zero_right, max_assoc] using htri

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_MinkowskiDensity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From triangle support density to the homogeneous flat diagonal law

Subtracting Gaussian mean width from the price leaves a function unchanged by
addition of triangles. Every linear combination of triangle support functions is
the difference of support functions of two finite Minkowski sums of triangles.
The Lipschitz bound in the support norm then determines the price on every
polytope.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Metric MeasureTheory ProbabilityTheory Filter
open scoped Pointwise Classical Topology

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem invariantUnder_zero (D : (S : Finset E) → S.Nonempty → ℝ) :
    InvariantUnder D {0} (Finset.singleton_nonempty _) := by
  intro S hS
  simp [show ({0} : Finset E) = 0 from rfl]

omit [InnerProductSpace ℝ E] in
private theorem invariantUnder_add {D : (S : Finset E) → S.Nonempty → ℝ}
    {P Q : Finset E} {hP : P.Nonempty} {hQ : Q.Nonempty}
    (hp : InvariantUnder D P hP) (hq : InvariantUnder D Q hQ) :
    InvariantUnder D (P + Q) (hP.add hQ) := by
  intro S hS
  simpa only [add_assoc] using (hq (S + P) (hS.add hP)).trans (hp S hS)

private theorem span_difference_of_triangles (D : (S : Finset E) → S.Nonempty → ℝ)
    (htri : ∀ a b c : E, InvariantUnder D {a, b, c} (Finset.insert_nonempty _ _))
    {f : C(sphere (0 : E) 1, ℝ)} (hf : f ∈ Submodule.span ℝ (triangleSupports E)) :
    ∃ (P M : Finset E) (hP : P.Nonempty) (hM : M.Nonempty),
      InvariantUnder D P hP ∧ InvariantUnder D M hM ∧
        f = sphereSupport P hP - sphereSupport M hM := by
  induction hf using Submodule.closure_induction with
  | zero =>
    refine ⟨{0}, {0}, _, _, invariantUnder_zero D, invariantUnder_zero D, ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨P, M, hP, hM, p, m, rfl⟩ := hx
    obtain ⟨Q, N, hQ, hN, q, n, rfl⟩ := hy
    refine ⟨P + Q, M + N, hP.add hQ, hM.add hN, invariantUnder_add p q, invariantUnder_add m n, ?_⟩
    rw [sphereSupport_add P Q hP hQ, sphereSupport_add M N hM hN]
    abel
  | smul_mem r g hg =>
    obtain ⟨a, b, c, rfl⟩ := hg
    let T : Finset E := {a, b, c}
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    have scaled (s : ℝ) (hs : 0 ≤ s) :
        s • sphereSupport T hT =
          sphereSupport {s • a, s • b, s • c} (Finset.insert_nonempty _ _) := by
      ext u
      have h := support_smul T hT (u : E) hs
      change s * support T hT (u : E) = support {s • a, s • b, s • c} (Finset.insert_nonempty _ _) (u : E)
      simpa [T, Finset.image_insert] using h.symm
    by_cases hr : 0 ≤ r
    · refine ⟨{r • a, r • b, r • c}, {0}, _, _, htri _ _ _, invariantUnder_zero D, ?_⟩
      rw [sphereSupport_zero, sub_zero]
      exact scaled r hr
    · refine ⟨{0}, {-r • a, -r • b, -r • c}, _, _, invariantUnder_zero D, htri _ _ _, ?_⟩
      rw [sphereSupport_zero, zero_sub, ← scaled (-r) (by linarith)]
      simp [T]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Triangle additivity identifies a support-Lipschitz price on the homogeneous
flat once the continuous triangle supports have dense linear span. -/
theorem price_eq_meanWidth_of_dense_triangleSupports
    (hdense : Dense (Submodule.span ℝ (triangleSupports E) : Set C(sphere (0 : E) 1, ℝ)))
    (δ : Finset E → ℝ)
    (htriangle : ∀ a b c : E, δ {a, b, c} = (dist a b + dist b c + dist c a) / 2)
    (hadd : ∀ (S : Finset E), S.Nonempty → ∀ a b c : E,
      δ (S + {a, b, c}) = δ S + δ {a, b, c})
    (hL : ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
        |δ S - δ T| ≤ C * ε)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  let D (P : Finset E) (hP : P.Nonempty) := δ P - meanWidth P hP
  have tri (a b c : E) : InvariantUnder D {a, b, c} (Finset.insert_nonempty _ _) := by
    intro Q hQ
    simp only [D, hadd Q hQ, htriangle, meanWidth_add Q _ hQ (Finset.insert_nonempty _ _),
      meanWidth_triangle]
    ring
  have h0 : D {0} (Finset.singleton_nonempty _) = 0 := by
    have hp := htriangle (0 : E) 0 0
    have hw := meanWidth_triangle (0 : E) 0 0
    simp at hp hw
    simp [D, hp, hw]
  obtain ⟨C, hC⟩ := hL
  let A := Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E
  have hbound (ε : ℝ) (hε : 0 < ε) : |D S hS| ≤ (C + A) * ε := by
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp (hdense (sphereSupport S hS)) ε hε
    obtain ⟨P, M, hP, hM, p, m, rfl⟩ := span_difference_of_triangles D tri hg
    have hclose (u : E) (hu : u ∈ sphere (0 : E) 1) :
        |support (S + M) (hS.add hM) u - support P hP u| ≤ ε := by
      let v : sphere (0 : E) 1 := ⟨u, hu⟩
      rw [dist_eq_norm] at hd
      have h := ((sphereSupport S hS - (sphereSupport P hP - sphereSupport M hM)).norm_coe_le_norm v).trans hd.le
      change |support S hS u - (support P hP u - support M hM u)| ≤ ε at h
      rw [support_add S M hS hM]
      convert h using 2
      all_goals try with_reducible_and_instances rfl
      ring
    have hp : D P hP = 0 := by
      have h := (p {0} (Finset.singleton_nonempty _)).trans h0
      simpa only [show ({0} : Finset E) = 0 from rfl, zero_add] using h
    have hm := m S hS
    have hpclose := hC ε hε (S + M) P (hS.add hM) hP hclose
    have hwclose := abs_meanWidth_sub_le (S + M) P (hS.add hM) hP hclose
    calc
      |D S hS| = |(δ (S + M) - δ P) -
          (meanWidth (S + M) (hS.add hM) - meanWidth P hP)| := by
        rw [← hm]
        unfold D at hp ⊢
        congr 1
        linarith
      _ ≤ _ := by
        rw [add_mul]
        exact (abs_sub _ _).trans (add_le_add hpclose hwclose)
  have hz : |D S hS| ≤ 0 := by
    apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε ↦ (C + A) * ε)
    · simpa using (tendsto_const_nhds (x := C + A)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hbound ε hε
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

/-- For a homogeneous price, wire normalization and the half-perimeter upper
bound suffice for the flat diagonal law. The three edge segments of a triangle
sum to its difference body, forcing the upper bound to be attained. -/
theorem homogeneousFlatLaw_of_triangle_le
    (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsubmod : IntersectingSubmodular δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S)
    (hpair : ∀ a b : E, δ {a, b} = dist a b)
    (hupper : ∀ a b c : E, δ {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  have hsingle (x : E) : δ {x} = 0 := by simpa using hpair x x
  have hsum := price_add_le_of_jointConvex δ hjoint hscale
  have htrans := price_translate_of_add_le δ hsum hsingle
  have hseg := price_add_segment δ hmono htrans hsubmod hsum hpair
  have htriangle (a b c : E) : δ {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
    apply le_antisymm (hupper a b c)
    have hab : ({0, b - a} : Finset E).Nonempty := Finset.insert_nonempty _ _
    have hbc : ({0, c - b} : Finset E).Nonempty := Finset.insert_nonempty _ _
    have hbody : δ (({a, b, c} : Finset E) + {-a, -b, -c}) =
        dist a b + dist b c + dist c a := by
      rw [triangle_add_neg_eq_segments, hseg _ (hab.add hbc), hseg _ hab, hpair]
      simp [dist_eq_norm']
    have hbound := hsum {a, b, c} {-a, -b, -c} (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
    rw [hbody] at hbound
    have hneg := hupper (-a) (-b) (-c)
    simp only [dist_neg_neg] at hneg
    linarith
  exact price_eq_meanWidth_of_dense_triangleSupports dense_span_triangleSupports δ htriangle
    (price_add_triangle δ hsum hseg htriangle)
    (exists_price_lipschitz_of_jointConvex δ hjoint hmono hscale) S hS

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PatchContinuity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Continuity of the price of moving sites

An extra site can inherit a binary common label from any occupied site for the
cost of a single wire. Summing these relocation costs gives continuity even
when sites collide or approach the boundary of a convex patch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Classical Topology
section

variable {E ι : Type*} [PseudoMetricSpace E] {C : Set E}

private theorem patchPrice_sub_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    δ (S.image y) - δ (S.image x) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  let B := S.image x
  have he : S.image y ⊆ B ∪ S.image y := Finset.subset_union_right
  have hupper := (hmono (hS.image _) he).trans
    (conditioning_union_image_le_of_nonempty hmono hsub (hS.image x) S y)
  refine (sub_le_iff_le_add'.mpr hupper).trans (Finset.sum_le_sum fun i hi => ?_)
  have hxi : {x i} ⊆ B := Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hi)
  have hsingle : δ {x i} = 0 := by simpa using hpair _ (hx i hi) _ (hx i hi)
  have h := price_increment_le_of_subset δ hmono hsub (Finset.singleton_nonempty _) hxi (y i)
  simpa only [hpair _ (hy i hi) _ (hx i hi), hsingle, sub_zero, dist_comm (y i)] using h

/-- Transport bound for a list of sites moving within the patch, with repetitions allowed. -/
theorem patchPrice_dist_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    dist (δ (S.image x)) (δ (S.image y)) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [patchPrice_sub_le δ hmono hsub hpair S hS x y hx hy]
  · simpa only [dist_comm] using patchPrice_sub_le δ hmono hsub hpair S hS y x hy hx

/-- A finite configuration moving continuously in a patch has a continuous diagonal price. -/
theorem continuousOn_price_image {A : Type*} [TopologicalSpace A] {I : Set A}
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (f : ι → A → E)
    (hC : ∀ i ∈ S, ∀ t ∈ I, f i t ∈ C) (hf : ∀ i ∈ S, ContinuousOn (f i) I) :
    ContinuousOn (fun t => δ (S.image fun i => f i t)) I := by
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g := fun s => ∑ i ∈ S, dist (f i s) (f i t))
    (.of_forall fun _ => dist_nonneg)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact patchPrice_dist_le δ hmono hsub hpair S hS (fun i => f i s) (fun i => f i t)
      (fun i hi => hC i hi s hs) (fun i hi => hC i hi t ht)
  · simpa using tendsto_finsetSum S (fun i hi => tendsto_iff_dist_tendsto_zero.mp (hf i hi t ht))

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PatchHull
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite convex hulls inside a patch

Keeping all occupied sites fixed and moving one extra index along a straight
segment yields the convexity of its price sublevel within the patch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ : Finset E → ℝ}

theorem JointlyConvexPriceOn.price_insert_of_mem_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) : δ (insert z S) = δ S := by
  have hzC := convexHull_min hSC hc hz
  have hsub : (↑(insert z S) : Set E) ⊆ C := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hzC hSC
  refine le_antisymm ?_ (hmono hS (Finset.subset_insert _ _) hsub)
  let L := {w : E | δ (insert w S) ≤ δ S}
  have hSL : (S : Set E) ⊆ C ∩ L := fun x hx ↦ ⟨hSC hx, by simp [L, Finset.insert_eq_of_mem hx]⟩
  suffices hCL : Convex ℝ (C ∩ L) from (convexHull_min hSL hCL hz).2
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  let P := S.image (fun s ↦ (s, s))
  have hin : ∀ p ∈ insert (x,y) P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hx.1, hy.1⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hSC hs, hSC hs⟩
  have h := hj (insert (x,y) P) (Finset.insert_nonempty _ _) hin a b ha hb hab
  have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
  simp [P, Finset.image_image, Function.comp_def, hid] at h
  change δ (insert (a • x + b • y) S) ≤ δ S
  calc
    _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
    _ ≤ a * δ S + b * δ S := add_le_add
      (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem JointlyConvexPriceOn.price_union_of_subset_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hT' : (T : Set E) ⊆ convexHull ℝ (S : Set E) :=
      fun _ hy ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    have hUC : (↑(S ∪ T) : Set E) ⊆ C := by
      simpa only [Finset.coe_union] using Set.union_subset hSC (hT'.trans (convexHull_min hSC hc))
    rw [Finset.union_insert, hj.price_insert_of_mem_convexHull hc hmono _
      (hS.mono Finset.subset_union_left) hUC (convexHull_mono hsub (hT (Finset.mem_insert_self z T))),
      ih hT']

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TangentProperties
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Structural properties of tangent diagonal prices

Blowing up a patch at an interior point preserves its finite price
inequalities and makes the limiting price homogeneous.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ D : Finset E → ℝ} {y : E}

theorem IsTangentPriceAt.monotone (ht : IsTangentPriceAt δ y D) (hy : y ∈ interior C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    ⦃S T : Finset E⦄ (hS : S.Nonempty) (hST : S ⊆ T) : D S ≤ D T := by
  apply le_of_tendsto_of_tendsto (ht S hS) (ht T (hS.mono hST))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy T] with h (hh : 0 < h) hTC
  apply div_le_div_of_nonneg_right _ hh.le
  exact hmono (hS.image _) (Finset.image_subset_image hST) hTC

theorem IsTangentPriceAt.intersectingSubmodular (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C)
    (hsubmod : ∀ ⦃A B : Finset E⦄, (A : Set E) ⊆ C → (B : Set E) ⊆ C → (A ∩ B).Nonempty →
      δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B) :
    IntersectingSubmodular D := by
  intro A B hI
  have hA := hI.mono Finset.inter_subset_left
  have hB := hI.mono Finset.inter_subset_right
  have hU := hA.mono (Finset.subset_union_left (s₂ := B))
  apply le_of_tendsto_of_tendsto ((ht _ hU).add (ht _ hI)) ((ht _ hA).add (ht _ hB))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy A,
    eventually_patch_image_subset hy B] with h (hh : 0 < h) hAC hBC
  let g := fun x : E ↦ y + h • x
  have hinj : Function.Injective g := (add_right_injective y).comp (smul_right_injective E hh.ne')
  have heq := Finset.image_inter A B hinj
  have hsub := hsubmod hAC hBC (heq ▸ hI.image g)
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  change δ ((A ∪ B).image g) + δ ((A ∩ B).image g) ≤ _
  rw [Finset.image_union, heq]
  exact hsub

theorem IsTangentPriceAt.jointlyConvex (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C) (hj : JointlyConvexPriceOn C δ) : JointlyConvexPrice D := by
  intro P hP a b ha hb hab
  let M (p : E × E) := a • p.1 + b • p.2
  apply le_of_tendsto_of_tendsto (ht (P.image M) (hP.image _))
    (((ht (P.image Prod.fst) (hP.image _)).const_mul a).add
      ((ht (P.image Prod.snd) (hP.image _)).const_mul b))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy (P.image Prod.fst),
    eventually_patch_image_subset hy (P.image Prod.snd)] with h (hh : 0 < h) h₁ h₂
  let g := fun x : E ↦ y + h • x
  let mapPair := fun p : E × E ↦ (g p.1, g p.2)
  have hin : ∀ p ∈ P.image mapPair, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨h₁ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)),
      h₂ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq))⟩
  have hineq := hj (P.image mapPair) (hP.image _) hin a b ha hb hab
  have hmap (p : E × E) : a • (g p.1) + b • (g p.2) = g (M p) := by
    dsimp [g, M]
    rw [smul_add, smul_add, smul_add, smul_comm a h, smul_comm b h]
    calc
      _ = (a • y + b • y) + (h • a • p.1 + h • b • p.2) := by abel
      _ = _ := by rw [← add_smul, hab, one_smul]
  simp only [Finset.image_image, Function.comp_def, mapPair, hmap] at hineq
  change δ ((P.image M).image g) / _ ≤ a * (δ ((P.image Prod.fst).image g) / _) +
    b * (δ ((P.image Prod.snd).image g) / _)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  simpa only [Finset.image_image, Function.comp_def] using hineq

theorem IsTangentPriceAt.homogeneous (ht : IsTangentPriceAt δ y D)
    (S : Finset E) (hS : S.Nonempty) (t : ℝ) (htpos : 0 < t) :
    D (S.image (t • ·)) = t * D S := by
  have hlim := tangentPrice_rescale (f := fun h : ℝ ↦ δ (S.image fun x ↦ y + h • x))
    (ht S hS) htpos
  apply tendsto_nhds_unique (ht _ (hS.image _))
  simpa only [Finset.image_image, Function.comp_def, smul_smul, mul_comm t] using hlim

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CenteredFlatLaw
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal prices in a convex Euclidean patch

Rescale the finite price inequalities directly at an interior point. Their
limits have the homogeneous flat law, and the normal-cone estimates integrate
these local price identities along dilations of the configuration.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Topology Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {C : Set E} {δ : Finset E → ℝ}

/-- At every interior point the tangent price exists and is normalized mean width. -/
theorem DiagonalPriceLawsOn.hasTangentMeanWidth (H : DiagonalPriceLawsOn C δ) {y : E}
    (hy : y ∈ interior C) : HasTangentMeanWidth δ y := by
  obtain ⟨D, hD⟩ := exists_tangentPriceAt H.jointlyConvex hy (H.singleton (interior_subset hy))
    H.nonneg
  have hpair (a b : E) : D {a,b} = dist a b := by
    have hAB : ({a,b} : Finset E).Nonempty := Finset.insert_nonempty _ _
    apply tendsto_nhds_unique (hD _ hAB)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy {a,b}]
      with h (hh : 0 < h) hsub
    have hmem (x : E) (hx : x ∈ ({a,b} : Finset E)) := hsub (Finset.mem_image_of_mem _ hx)
    simp only [Finset.image_insert, Finset.image_singleton, H.wire _ (hmem a (by simp)) _ (hmem b (by simp)),
      dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  have htriangle (a b c : E) : D {a,b,c} ≤ (dist a b + dist b c + dist c a) / 2 := by
    have hABC : ({a,b,c} : Finset E).Nonempty := Finset.insert_nonempty _ _
    apply le_of_tendsto (hD _ hABC)
    filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy {a,b,c}]
      with h (hh : 0 < h) hsub
    have hmem (x : E) (hx : x ∈ ({a,b,c} : Finset E)) := hsub (Finset.mem_image_of_mem _ hx)
    have htri := H.triangle_le _ (hmem a (by simp)) _ (hmem b (by simp)) _ (hmem c (by simp))
    simp only [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hh] at htri
    simp only [Finset.image_insert, Finset.image_singleton, div_le_iff₀ hh]
    linarith only [htri]
  intro S hS
  have hflat := homogeneousFlatLaw_of_triangle_le D (hD.jointlyConvex hy H.jointlyConvex)
    (fun _ _ hne hst ↦ hD.monotone hy (fun _ _ _ h _ ↦ H.monotone h) hne hst)
    (hD.intersectingSubmodular hy (fun _ _ _ _ hab ↦ H.submodular hab)) hD.homogeneous hpair htriangle S hS
  rw [← hflat]
  exact hD S hS

/-- The flat diagonal law with the origin chosen in the relative interior and
adjoined to the finite set of sites. -/
theorem centeredFlatDiagonalLaw (H : DiagonalPriceLawsOn C δ) (hC : Convex ℝ C)
    (h0int : (0 : E) ∈ interior C) (S : Finset E) (hS0 : 0 ∈ S) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S ⟨0,hS0⟩ := by
  have hS : S.Nonempty := ⟨0, hS0⟩
  have hl (t : ℝ) (ht : t ∈ Icc 0 1) (x : E) (hx : x ∈ S) : t • x ∈ C := by
    simpa using hC (interior_subset h0int) (hSC hx)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  apply flatDiagonalLaw_of_tangentMeanWidth δ H.monotone H.submodular hS0
    (H.singleton (interior_subset h0int))
  · intro t ht T hT
    refine H.jointlyConvex.price_union_of_subset_convexHull hC (fun _ _ _ h _ ↦ H.monotone h)
      _ T (hS.image _) ?_ hT
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hl t (Ioo_subset_Icc_self ht) x hx
  · simpa using H.jointlyConvex.convexOn_dilation S hS 0 (convex_Icc (0 : ℝ) 1)
      (fun t ht x hx ↦ by simpa using hl t ht x hx)
  · exact continuousOn_price_image δ (fun _ _ _ h ↦ H.monotone h) H.submodular
      (fun _ hx _ hy ↦ H.pair hx hy) S hS (fun x t ↦ t • x)
      (fun x hx t ht ↦ hl t ht x hx) (by fun_prop)
  · intro t ht v hv
    apply H.hasTangentMeanWidth
    simpa using hC.combo_interior_self_mem_interior h0int (hSC hv)
      (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PatchPullback
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting finite prices to an affine subspace -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical

/-- Intersecting submodularity pulls back along an injection of sites. -/
theorem IntersectingSubmodular.pullback {E F : Type*} [DecidableEq E] [DecidableEq F]
    {δ : Finset F → ℝ} (h : IntersectingSubmodular δ) (f : E → F) (hf : Function.Injective f) :
    IntersectingSubmodular (fun S ↦ δ (S.image f)) := by
  intro A B hI
  simpa only [Finset.image_union, Finset.image_inter A B hf] using
    h (A := A.image f) (B := B.image f) (Finset.image_inter A B hf ▸ hI.image f)

/-- Monotonicity of prices is preserved under a relabeling or an identification of sites. -/
theorem monotone_price_image {E F : Type*} [DecidableEq F] {δ : Finset F → ℝ}
    (h : Monotone δ) (f : E → F) : Monotone (fun S : Finset E ↦ δ (S.image f)) :=
  fun _ _ hST ↦ h (Finset.image_subset_image hST)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint convexity pulls back by any affine map carrying the source patch into
the target patch. In particular this applies to an affine isometry onto the
affine span of a finite configuration. -/
theorem JointlyConvexPriceOn.pullback {C : Set E} {C' : Set F} {δ : Finset F → ℝ}
    (hj : JointlyConvexPriceOn C' δ) (f : E →ᵃ[ℝ] F) (hf : Set.MapsTo f C C') :
    JointlyConvexPriceOn C (fun S ↦ δ (S.image f)) := by
  intro P hP hPC a b ha hb hab
  let pair := fun p : E × E ↦ (f p.1, f p.2)
  have hmap : ∀ p ∈ P.image pair, p.1 ∈ C' ∧ p.2 ∈ C' := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hf (hPC q hq).1, hf (hPC q hq).2⟩
  have h := hj (P.image pair) (hP.image _) hmap a b ha hb hab
  have hcomb (p : E × E) : f (a • p.1 + b • p.2) = a • f p.1 + b • f p.2 := by
    rw [show a = 1-b by linarith, ← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
    exact f.apply_lineMap _ _ _
  simpa only [pair, Finset.image_image, Function.comp_def, hcomb] using h

/-- Restrict all the diagonal price laws along an affine isometric embedding. -/
theorem DiagonalPriceLawsOn.comp_affineIsometry {C : Set F} {δ : Finset F → ℝ}
    (H : DiagonalPriceLawsOn C δ) (f : E →ᵃⁱ[ℝ] F) :
    DiagonalPriceLawsOn (f ⁻¹' C) (fun S ↦ δ (S.image f)) where
  monotone := monotone_price_image H.monotone f
  submodular := H.submodular.pullback f f.injective
  jointlyConvex := H.jointlyConvex.pullback f.toAffineMap (fun _ hx ↦ hx)
  wire a ha b hb := by simpa using H.wire (f a) ha (f b) hb
  triangle_le := by
    intro a ha b hb c hc
    simpa using H.triangle_le (f a) ha (f b) hb (f c) hc

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_FlatLaw
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The flat diagonal law on an arbitrary convex Euclidean patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped Classical RealInnerProductSpace
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On every convex Euclidean patch satisfying the diagonal price laws, the
price of a nonempty finite configuration equals its normalized Gaussian mean width. -/
theorem flatDiagonalLaw {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)
    (hC : Convex ℝ C) (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S hS := by
  let K := convexHull ℝ (S : Set E)
  have hSK : (S : Set E) ⊆ K := subset_convexHull ℝ (S : Set E)
  have hKC : K ⊆ C := convexHull_min hSC hC
  obtain ⟨i, hrange, hint⟩ := exists_centered_affinePatch (convex_convexHull ℝ (S : Set E))
    (hS.to_set.mono hSK)
  let P := S.preimage i i.injective.injOn
  have himage : P.image i = S := by
    rw [Finset.image_preimage]
    exact Finset.filter_eq_self.mpr fun _ hx ↦ hrange (hSK hx)
  have h0K : (0 : (affineSpan ℝ K).direction) ∈ i ⁻¹' K := interior_subset hint
  have hup : (↑(insert 0 P) : Set (affineSpan ℝ K).direction) ⊆ i ⁻¹' C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hKC h0K
    · exact hSC (Finset.mem_preimage.mp hx)
  have hh := centeredFlatDiagonalLaw (H.comp_affineIsometry i) (hC.affine_preimage i.toAffineMap)
    (interior_mono (Set.preimage_mono hKC) hint) (insert 0 P) (Finset.mem_insert_self _ _) hup
  have hi : (insert 0 P).image i = insert (i 0) S := by rw [Finset.image_insert, himage]
  have hprice := H.jointlyConvex.price_insert_of_mem_convexHull hC
    (fun _ _ _ h _ ↦ H.monotone h) S hS hSC h0K
  calc
    δ S = δ ((insert 0 P).image i) := by rw [hi, hprice]
    _ = meanWidth (insert 0 P) (Finset.insert_nonempty _ _) := hh
    _ = meanWidth ((insert 0 P).image i) ((Finset.insert_nonempty _ _).image _) :=
      (meanWidth_affineIsometry i _ (Finset.insert_nonempty _ _)).symm
    _ = meanWidth S hS := by
      have hmem : (({i 0} : Finset E) : Set E) ⊆ K := by
        simp only [Finset.coe_singleton, Set.singleton_subset_iff]
        exact h0K
      simpa only [hi, Finset.union_singleton] using meanWidth_union_of_subset_convexHull hS hmem

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementFormat
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Site coordinates for the one-site increment

The first summand of `IncrementSite` indexes the intersection `I`. The second
indexes the added site (`none`) and the sites of `A ∖ I` (`some j`).
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- A coordinate of the tensor product of the two target diagonals survives
exactly when both labels are shared on their respective sets of sites. -/
theorem incrementTargetBasis_apply (F : Type*) [Field F] (q k m : ℕ)
    (x : ∀ i, incrementSiteOutput q k m i) :
    Crossing.basisTensor (F := F) (incrementTargetBasis q k m) x =
      let c := incrementOutputCoordinate q k m x
      if c.shared ∧ c.g = c.h ∧ (∀ j, c.v j = c.a) then 1 else 0 := by
  classical
  let c := incrementOutputCoordinate q k m x
  have match_iff (s : Fin q × Fin q) : x = incrementTargetBasis q k m s ↔
      (c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a) ∧ s = (c.h, c.a) := by
    constructor
    · intro heq
      subst x
      exact ⟨⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl, fun _ ↦ rfl⟩, rfl⟩
    · rintro ⟨⟨hshare, hg, hv⟩, rfl⟩
      funext i
      rcases i with j | j
      · refine Fin.cases ?_ (fun t ↦ ?_) j
        · rfl
        · exact Prod.ext (hshare.1 t) (hv t)
      · cases j with
        | none => exact hg
        | some j => exact hshare.2 j
  unfold Crossing.basisTensor
  simp_rw [match_iff]
  by_cases hc : c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a <;> simp [hc, c] at *

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementRestriction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restriction of the product of common-label diagonals

The two input diagonals have independent labels `h : Fin q` and `l : Fin L`.
Their tensor product at the specified sites is a sum of pure coordinate
tensors indexed by `(h,l)`. We expand the local coefficient maps of the
increment proof into a many-site tensor restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {F : Type*} [Field F]

/-- Every member of `commonLabelRestrictions` is an actual restriction by
sitewise linear maps of the specified product of diagonals. -/
theorem isRestriction_of_mem_commonLabelRestrictions {q k m L : ℕ}
    {T : IncrementCoordinate q k m → F} (hT : T ∈ commonLabelRestrictions F q k m L) :
    Crossing.IsRestriction (T ∘ incrementOutputCoordinate q k m)
      (Crossing.basisTensor (incrementSourceBasis q k m L)) := by
  classical
  obtain ⟨U, V, Z, hT⟩ := hT
  apply (Crossing.restriction_basisTensor_iff _ _).mpr
  refine ⟨incrementLocalMatrices U V Z, fun x ↦ ?_⟩
  let c := incrementOutputCoordinate q k m x
  change T c = _
  rw [hT c, Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type, Fintype.prod_option, Fin.prod_univ_succ]
  change _ = ∑ h : Fin q, ∑ l : Fin L,
    ((if c.h = h then U c.h c.a l else 0) *
      (∏ j, if c.hOther j = h then V j (c.hOther j) (c.v j) l else 0)) *
        (Z c.g l * ∏ j, (if c.hExtra j = h then (1 : F) else 0))
  rw [Finset.sum_eq_single c.h]
  · simp only [ite_true, if_true, Fintype.prod_ite_zero, eq_self]
    by_cases ha : ∀ j, c.hOther j = c.h <;> by_cases hb : ∀ j, c.hExtra j = c.h <;>
      simp [IncrementCoordinate.shared, ha, hb]
  · intro h _ hne
    simp [Ne.symm hne]
  · simp

/-- In the dependent local coordinate format the limiting tensor belongs to
the Zariski closure of the many-site restrictions of the source. -/
theorem mem_siteRestrictionClosure_of_mem_commonLabelClosure {q k m L : ℕ}
    {T : IncrementCoordinate q k m → F} (hT : T ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m L)) :
    T ∘ incrementOutputCoordinate q k m ∈ affineZariskiClosure {S | Crossing.IsRestriction S
      (Crossing.basisTensor (incrementSourceBasis q k m L))} := by
  let f (x : ∀ i, incrementSiteOutput q k m i) : MvPolynomial (IncrementCoordinate q k m) F :=
    MvPolynomial.X (incrementOutputCoordinate q k m x)
  have heval (S : IncrementCoordinate q k m → F) :
      (fun x ↦ MvPolynomial.eval S (f x)) = S ∘ incrementOutputCoordinate q k m := by
    funext x
    simp [f]
  refine heval T ▸ mapsTo_affineZariskiClosure_of_polynomial f (fun S hS ↦ ?_) hT
  simp only [heval]
  exact isRestriction_of_mem_commonLabelRestrictions hS

/-- Border restriction between the two explicit tensor products of diagonals
in the increment argument. The required auxiliary dimension is linear in `q`. -/
theorem commonLabel_borderRestriction (F : Type*) [Field F] [Infinite F] (q k m : ℕ) :
    Crossing.basisTensor (F := F) (incrementTargetBasis q k m) ∈
      affineZariskiClosure {S | Crossing.IsRestriction S (Crossing.basisTensor
        (incrementSourceBasis q k m (2 * (k + 1) * (q - 1) + 1)))} := by
  have ht : Crossing.basisTensor (F := F) (incrementTargetBasis q k m) =
      commonLabelTarget F ∘ incrementOutputCoordinate q k m :=
    funext (incrementTargetBasis_apply F q k m)
  rw [ht]
  exact mem_siteRestrictionClosure_of_mem_commonLabelClosure (commonLabelTarget_mem_closure F q k m)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementMasks
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring the source and target of the common-label degeneration

In the ambient site set the three masks are the intersection `I`, the old
sites `A`, and `I ∪ {z}`. The fourth mask, `A ∪ {z}`, is the full site set.
The two independent labels in each basis presentation give the product of
the corresponding partially supported diagonal classes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

/-- The supplied tensor is the product of the old and auxiliary diagonals. -/
theorem ofCoeffs_incrementSourceBasis (K : Type*) [Field K] (q k m L : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (incrementSourceBasis q k m L)) =
      ofRaw (Raw.maskDiagonal K (incrementOldMask k m) (Fin q)) *
        ofRaw (Raw.maskDiagonal K (incrementAuxMask k m) (Fin L)) := by
  classical
  apply basisTensor_eq_maskDiagonal_mul (K := K) (incrementOldMask k m) (incrementAuxMask k m)
    (incrementSourceBasis q k m L) (sourceLegEquiv q k m L)
  intro s t i
  rcases i with j | j
  · rfl
  · cases j with
    | none => exact Prod.ext (funext fun h ↦ by simp [incrementOldMask] at h) rfl
    | some j => exact Prod.ext rfl (funext fun h ↦ by simp [incrementAuxMask, incrementJointMask] at h)

/-- On the target, the first independent label occurs at all sites and the
second independent label occurs precisely in the intersection. -/
theorem ofCoeffs_incrementTargetBasis (K : Type*) [Field K] (q k m : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (incrementTargetBasis q k m)) =
      ofRaw (Raw.maskDiagonal K (Finset.univ : Finset (IncrementSite k m)) (Fin q)) *
        ofRaw (Raw.maskDiagonal K (incrementJointMask k m) (Fin q)) := by
  classical
  apply basisTensor_eq_maskDiagonal_mul (K := K) Finset.univ (incrementJointMask k m)
    (incrementTargetBasis q k m) (targetLegEquiv q k m)
  intro s t i
  rcases i with j | j
  · rfl
  · exact Prod.ext rfl (funext fun h ↦ by simp [incrementJointMask] at h)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementEmbedding
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Enumerating the sites in a one-site increment -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Embed the coordinate format for an increment into the original site space.
The joint, old, auxiliary and full masks map to the four sets in the
diminishing-increments inequality. -/
theorem exists_incrementSite_embedding {X : Type*} [DecidableEq X]
    {I A : Finset X} (hI : I.Nonempty) (hIA : I ⊆ A) {z : X} (hz : z ∉ A) :
    ∃ e : IncrementSite (I.card - 1) (A \ I).card ↪ X,
      (incrementJointMask _ _).map e = I ∧ (incrementOldMask _ _).map e = A ∧
      (incrementAuxMask _ _).map e = insert z I ∧ Finset.univ.map e = insert z A := by
  have hcard : 0 < I.card := Finset.card_pos.mpr hI
  let i := (I.equivFinOfCardEq (show I.card = (I.card - 1) + 1 by omega)).symm
  let j := (A \ I).equivFin.symm
  let f : IncrementSite (I.card - 1) (A \ I).card → X
    | .inl k => i k
    | .inr none => z
    | .inr (some k) => j k
  have hInject : Function.Injective f := by
    have hi (k) := (i k).property
    have hj (k) := Finset.mem_sdiff.mp (j k).property
    rintro (a | _ | a) (b | _ | b) h <;> dsimp only [f] at h
    · exact congrArg Sum.inl (i.injective (Subtype.ext h))
    · exact (hz (h ▸ hIA (hi a))).elim
    · exact ((hj b).2 (h ▸ hi a)).elim
    · exact (hz (h.symm ▸ hIA (hi b))).elim
    · rfl
    · exact (hz (h.symm ▸ (hj b).1)).elim
    · exact ((hj a).2 (h.symm ▸ hi b)).elim
    · exact (hz (h ▸ (hj a).1)).elim
    · exact congrArg (fun k => Sum.inr (some k)) (j.injective (Subtype.ext h))
  let e : IncrementSite (I.card - 1) (A \ I).card ↪ X := ⟨f, hInject⟩
  have joint : (incrementJointMask _ _).map e = I := by
    ext x
    simp only [incrementJointMask, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply, exists_exists_eq_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact (i k).property
    · intro hx
      exact ⟨i.symm ⟨x,hx⟩, by change (i (i.symm _) : X) = x; simp⟩
  have old : (incrementOldMask _ _).map e = A := by
    ext x
    simp only [incrementOldMask, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases k with k | _ | k
      · exact hIA (i k).property
      · exact (hk rfl).elim
      · exact (Finset.mem_sdiff.mp (j k).property).1
    · intro hx
      by_cases hin : x ∈ I
      · exact ⟨.inl (i.symm ⟨x,hin⟩), by simp, by change (i (i.symm _) : X) = x; simp⟩
      · have hj : x ∈ A \ I := Finset.mem_sdiff.mpr ⟨hx,hin⟩
        exact ⟨.inr (some (j.symm ⟨x,hj⟩)), by simp, by change (j (j.symm _) : X) = x; simp⟩
  have ez : e (.inr none) = z := rfl
  refine ⟨e, joint, old, ?_, ?_⟩
  · rw [incrementAuxMask, Finset.map_insert, ez, joint]
  · calc
      Finset.univ.map e = (insert (.inr none) (incrementOldMask _ _)).map e := by
        simp [incrementOldMask]
      _ = insert z A := by rw [Finset.map_insert, old, ez]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementFieldTransfer
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common-label comparison over arbitrary ground fields

The source and target have coefficients obtained by counting compatible labels.
Base change commutes with this presentation, so the degeneration over the
algebraic closure concerns the scalar extensions of the original two tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

theorem Crossing.map_basisTensor {K E I J : Type*} [CommSemiring K] [CommSemiring E]
    [Fintype I] [Fintype J] {A : I → Type*} (f : K →+* E) (a : J → ∀ i, A i) (x : ∀ i, A i) :
    f (basisTensor (F := K) a x) = basisTensor (F := E) a x := by
  simp [basisTensor]

/-- Over the algebraic closure the base-changed target is in the fixed-format
closure of restrictions of the base-changed source. -/
theorem commonLabel_geometricRestriction (K : Type*) [Field K] (q k m : ℕ) :
    (fun b ↦ algebraMap K (AlgebraicClosure K)
      (Crossing.basisTensor (F := K) (incrementTargetBasis q k m) b)) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K (AlgebraicClosure K)
        (Crossing.basisTensor (F := K)
          (incrementSourceBasis q k m (2 * (k + 1) * (q - 1) + 1)) a))} := by
  simpa only [Crossing.map_basisTensor] using commonLabel_borderRestriction (AlgebraicClosure K) q k m

/-- Comparison at every spectral point of the original field, including all finite fields. -/
theorem commonLabel_value_le (K : Type*) [Field K] (q k m : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (IncrementSite k m) K → _ → Prop)) :
    SiteTensor.coeffValue φ (Crossing.basisTensor (F := K) (incrementTargetBasis q k m)) ≤
      SiteTensor.coeffValue φ (Crossing.basisTensor (F := K)
        (incrementSourceBasis q k m (2 * (k+1) * (q-1) + 1))) :=
  SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K) φ _ _
    (commonLabel_geometricRestriction K q k m)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementLimit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from finite diagonal labels to the one-site increment inequality -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The finite diagonal comparison for labels of size `q` implies the one-site
increment bound. Here `a, az, i, iz` are the prices of `A, A ∪ {z}, I, I ∪ {z}`
respectively. Restricting to `q = 2^n` bounds the logarithmic overhead independently of `n`. -/
theorem priceIncrement_of_finite_diagonal {r : ℕ} (hr : 0 < r) {a az i iz : ℝ}
    (hiz : 0 ≤ iz)
    (hfinite : ∀ q : ℕ, 2 ≤ q →
      (az + i) * Real.logb 2 q ≤ a * Real.logb 2 q +
        iz * Real.logb 2 (2 * r * (q - 1) + 1 : ℕ)) :
    az - a ≤ iz - i := by
  by_contra! h
  have hgap : 0 < az + i - a - iz := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((iz * Real.logb 2 (2 * r : ℕ)) / (az + i - a - iz))
  let n := m + 1
  let q := 2 ^ n
  have hq : 2 ≤ q := by
    dsimp [q, n]
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ m := by positivity
    omega
  have hlogq : Real.logb 2 q = n := by
    simp [q, Nat.cast_pow, Real.logb_pow]
  have hsize : 2 * r * (q - 1) + 1 ≤ 2 * r * q := by
    have heq : q = (q - 1) + 1 := by omega
    conv_rhs => rw [heq, Nat.mul_add, Nat.mul_one]
    omega
  have hlogL : Real.logb 2 (2 * r * (q - 1) + 1 : ℕ) ≤
      Real.logb 2 (2 * r : ℕ) + n := by
    rw [← hlogq, ← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast hsize
  have hcomp := (hfinite q hq).trans (add_le_add_right (mul_le_mul_of_nonneg_left hlogL hiz) _)
  rw [hlogq] at hcomp
  have hlarge : iz * Real.logb 2 (2 * r : ℕ) < n * (az + i - a - iz) := by
    exact (div_lt_iff₀ hgap).mp (hm.trans_le (by exact_mod_cast Nat.le_succ m))
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IntersectingSubmodularity
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Intersecting submodularity at a spectral placement

The four partial diagonals are evaluated by a single point of the tensor
spectrum on the same placement. We apply the finite common-label degeneration
at that point, eliminate its linear label overhead and telescope.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

section

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

/-- In every characteristic, the diagonal prices in a spectral space are
intersecting submodular (Lemma `lem:submod`). -/
theorem SpectralPlacementPrices.intersectingSubmodular
    (P : SpectralPlacementPrices K X) [DecidableEq X] :
    IntersectingSubmodular P.diagonal := by
  classical
  apply intersectingSubmodular_iff_diminishingIncrements.mpr
  intro I A z hI hIA hz
  let k := I.card - 1
  let m := (A \ I).card
  obtain ⟨e, hj, ho, ha, hu⟩ := exists_incrementSite_embedding hI hIA hz
  have hcard := Finset.card_pos.mpr hI
  have hk : k + 1 = I.card := by dsimp [k]; omega
  have hjne : (incrementJointMask k m).Nonempty := ⟨.inl 0, by simp [incrementJointMask]⟩
  have hone : (incrementOldMask k m).Nonempty := ⟨.inl 0, by simp [incrementOldMask]⟩
  have hane : (incrementAuxMask k m).Nonempty := Finset.insert_nonempty _ _
  have hune : (Finset.univ : Finset (IncrementSite k m)).Nonempty := Finset.univ_nonempty
  obtain ⟨φ, c, hc, hd⟩ := P.exists_point_diagonal_map e
  apply priceIncrement_of_finite_diagonal hcard (P.diagonal_nonneg _)
  intro q hq
  let L := 2 * (k+1) * (q-1) + 1
  have hqpos : 0 < q := by omega
  have hL : 0 < L := Nat.zero_lt_succ _
  let D (S : Finset (IncrementSite k m)) (n : ℕ) :=
    (φ.val (ofRaw (Raw.maskDiagonal K S (Fin n))) : ℝ)
  have hD (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      0 < D S n := by
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have h := φ.property.2.2.2.2 _ _
      (show (1 : TensorClass.{0} (IncrementSite k m) K) ≤ ofRaw (Raw.maskDiagonal K S (Fin n)) from
        Raw.one_restricts_of_nonzero _ (Raw.maskDiagonal_ne_zero S hs (Fin n)))
    rw [φ.property.2.1] at h
    exact_mod_cast zero_lt_one.trans_le h
  have comp := commonLabel_value_le K q k m φ
  unfold coeffValue at comp
  rw [ofCoeffs_incrementTargetBasis, ofCoeffs_incrementSourceBasis,
    φ.property.2.2.2.1, φ.property.2.2.2.1] at comp
  have hr : D Finset.univ q * D (incrementJointMask k m) q ≤
      D (incrementOldMask k m) q * D (incrementAuxMask k m) L := by exact_mod_cast comp
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (hD _ hune q hqpos) (hD _ hjne q hqpos)) hr
  rw [Real.logb_mul (hD _ hune _ hqpos).ne' (hD _ hjne _ hqpos).ne',
    Real.logb_mul (hD _ hone _ hqpos).ne' (hD _ hane _ hL).ne'] at hlog
  have hp (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      c * Real.logb 2 (D S n) = P.diagonal (S.map e) * Real.logb 2 n := by
    dsimp only [D]
    rw [maskDiagonal_log_price φ S hs hn, hd S hs, mul_assoc]
  have res := mul_le_mul_of_nonneg_left hlog hc
  rw [mul_add, mul_add, hp _ hune _ hqpos, hp _ hjne _ hqpos, hp _ hone _ hqpos,
    hp _ hane _ hL, hu, hj, ho, ha, ← add_mul] at res
  simpa only [L, hk] using res

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralFlatLaw
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The flat diagonal law for spectral placement prices

Synchronized geodesic convexity is the geometric input. Monotonicity,
intersecting submodularity, and the triangle semiperimeter upper bound follow
from the evaluations of the concrete tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open HyperbolicObstruction Set
open scoped Classical

section

theorem IntersectingSubmodular.image_of_monotone {A B : Type*} {δ : Finset B → ℝ}
    (h : IntersectingSubmodular δ) (hmono : Monotone δ) (f : A → B) :
    IntersectingSubmodular (fun S : Finset A ↦ δ (S.image f)) := by
  intro S T hST
  have hsub := Finset.image_inter_subset f S T
  have hi := h (A := S.image f) (B := T.image f) ((hST.image f).mono hsub)
  dsimp only
  rw [Finset.image_union]
  exact (add_le_add_right (hmono hsub) _).trans hi

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)
  (hX : CATZero X)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Euclidean convex combinations in the patch follow the unique geodesics.
The price of their binary diagonal is therefore jointly convex. -/
theorem jointlyConvexPriceOn_chart (hjoint : P.JointlyConvexDiagonal hX) {C : Set E}
    (hc : Convex ℝ C) {e : E → X} (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) :
    JointlyConvexPriceOn C (fun S ↦ P.diagonal (S.image e)) := by
  intro T hT hTC a b ha hb hab
  let : Nonempty T := hT.to_subtype
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hba : 1-b = a := by linarith
  have hcomb (p : T) : CATZero.segment hX (e p.val.1) (e p.val.2) b = e (a • p.val.1 + b • p.val.2) := by
    obtain ⟨hx,hy⟩ := hTC _ p.property
    rw [← hba, ← AffineMap.lineMap_apply_module]
    have hz := hc.lineMap_mem hx hy ht
    symm
    apply CATZero.eq_segment_of_dist hX ht
    · rw [he _ hx _ hz, he _ hx _ hy, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hb]
    · rw [he _ hz _ hy, he _ hx _ hy, dist_comm (AffineMap.lineMap _ _ _), dist_right_lineMap,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h := hjoint (I := T) (fun p ↦ e p.val.1) (fun p ↦ e p.val.2) b ht
  simp only [hcomb, P.price_binaryDiagonal_eq, hba] at h
  have him (f : E × E → E) :
      Finset.univ.image (fun p : T ↦ e (f p.val)) = (T.image f).image e := by
    ext x
    simp
  simpa only [him (fun p ↦ a • p.1 + b • p.2), him Prod.fst, him Prod.snd] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The flat diagonal law for a genuine spectral price over any field, given
synchronized geodesic convexity of its placed binary diagonal. -/
theorem flatDiagonalLaw_chart (hjoint : P.JointlyConvexDiagonal hX)
    {C : Set E} (hc : Convex ℝ C) {e : E → X}
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    P.diagonal (S.image e) = meanWidth S hS := by
  apply flatDiagonalLaw (C := C) (δ := fun T ↦ P.diagonal (T.image e)) _ hc S hS hSC
  exact ⟨fun _ _ h ↦ P.diagonal_mono (Finset.image_subset_image h),
    P.intersectingSubmodular.image_of_monotone P.diagonal_mono e,
    P.jointlyConvexPriceOn_chart hX hjoint hc he,
    fun a ha b hb ↦ by simpa [he a ha b hb] using P.diagonal_pair (e a) (e b),
    fun a ha b hb c hc ↦ by
      simpa [he a ha b hb, he b hb c hc, he c hc a ha] using
        P.diagonal_triangle_le_half_perimeter (e a) (e b) (e c)⟩

/-- The specialization to a complete Euclidean flat in a spectral space. -/
theorem flatDiagonalLaw_isometry (hjoint : P.JointlyConvexDiagonal hX)
    {e : E → X} (he : Isometry e) (S : Finset E) (hS : S.Nonempty) :
    P.diagonal (S.image e) = meanWidth S hS :=
  P.flatDiagonalLaw_chart hX hjoint convex_univ (fun x _ y _ ↦ he.dist_eq x y)
    S hS (subset_univ _)

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_RectangleWidth
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common diagonal price of the four rectangle corners

The corner set is the Minkowski sum of its two centered axial segments.
Mean width is additive on that sum and agrees with length on each segment.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Pointwise

attribute [local instance] OAI.LinearAlgebra.FiniteFourier.rectangleWidthDecidableEq
private theorem xy_add (a b c d : ℝ) : xy a b + xy c d = xy (a+c) (b+d) := by
  ext i
  fin_cases i <;> rfl

private theorem dist_xy (a b c d : ℝ) :
    dist (xy a b) (xy c d) = Real.sqrt ((a-c)^2 + (b-d)^2) := by
  simp [xy, PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.dist_eq]

/-- Gaussian mean width of the four corner placement, including collapsed rectangles. -/
theorem meanWidth_rectangle {L W : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W) :
    meanWidth (Finset.univ.image (rectangleSites L W)) (Finset.univ_nonempty.image _) = L + W := by
  let A : Finset Plane := {xy (-W/2) 0, xy (W/2) 0}
  let B : Finset Plane := {xy 0 (L/2), xy 0 (-L/2)}
  have hA : A.Nonempty := Finset.insert_nonempty _ _
  have hB : B.Nonempty := Finset.insert_nonempty _ _
  have hcorners : Finset.univ.image (rectangleSites L W) = A + B := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_add, A, B,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨_, Or.inl rfl, _, Or.inl rfl, by rw [xy_add, add_zero, zero_add]; rfl⟩
      · exact ⟨_, Or.inr rfl, _, Or.inl rfl, by rw [xy_add, add_zero, zero_add]; rfl⟩
      · exact ⟨_, Or.inl rfl, _, Or.inr rfl, by rw [xy_add, add_zero, zero_add]; rfl⟩
      · exact ⟨_, Or.inr rfl, _, Or.inr rfl, by rw [xy_add, add_zero, zero_add]; rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp only [xy_add, add_zero, zero_add]
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
  simp only [hcorners]
  calc
    meanWidth (A + B) (hA.add hB) = meanWidth A hA + meanWidth B hB := meanWidth_add A B hA hB
    _ = _ := by
      simp only [A, B, meanWidth_pair, dist_xy, sub_self, zero_pow (by decide : 2 ≠ 0),
        zero_add, add_zero, show -W/2-W/2 = -W by ring, show L/2 - -L/2 = L by ring,
        neg_sq, Real.sqrt_sq hL, Real.sqrt_sq hW]
      ring

variable {K : Type*} [Field K]

/-- The normalization of the character table rectangle follows from the plane's
flat diagonal law. -/
theorem rectangle_diagonal_price (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (S : Finset Plane) (hS : S.Nonempty), P.diagonal S = meanWidth S hS)
    {L W : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W) :
    P.price (Raw.diagonal (Fin 4) K (Fin 2)) (rectangleSites L W) = L + W := by
  rw [P.price_binaryDiagonal_eq]
  apply (hflat _ (Finset.univ_nonempty.image _)).trans
  exact meanWidth_rectangle hL hW

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedLargeOrders
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joint geometric-border lower bound in the large-order range -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks
noncomputable section

universe u v

/-- With a spectral plane over the algebraic closure, the rank and support
obstruction applies to the coalescing delay family for the entire batch. -/
theorem large_batch_lower {J n : ℕ} {K : Type v} [Field K]
    (P : SpectralPlacementPrices (AlgebraicClosure K) Plane)
    (hP : FourierPlaneLaws P)
    (B : Fin J → FourierBlock.{u,v} K n) (hJ : 1 ≤ J) (hn : 2 ≤ n)
    (hl : 1000 ≤ Real.sqrt (Real.logb 2 n)) (S : ℕ) :
    let h : ℝ := J * (n:ℝ)
    let l := Real.sqrt (Real.logb 2 n)
    JointErrorBorderAtMost (batchMatrix B) S (batchRankFraction*h)
      (1/4*h*(2:ℝ)^(l/8)) →
    batchRankFraction/128*h*l ≤ S := by
  intro h l he
  by_contra! hs
  let d := batchDelays l
  have hd : 0 < d := batchDelays_pos hl
  let _ : Nonempty (Fin (J*d)) := Fin.pos_iff_nonempty.mp (Nat.mul_pos hJ hd)
  let t := 1/4*h*(2:ℝ)^(l/8)
  let T := ((n:ℝ)*J)*d + repeatSupportBudget (n*J) d t
  have hT : 0 ≤ T := by unfold T repeatSupportBudget t h; positivity
  have hr : ((S + ⌊batchRankFraction*h⌋₊ * d : ℕ):ℝ) ≤
      (2:ℝ)^(-(100:ℤ)) * (↑(J*d) * (n:ℝ)) / 200 := by
    apply (batch_delay_rank_budget hl (show 0 ≤ h by unfold h; positivity)
      (show 0 ≤ batchRankFraction by unfold batchRankFraction; positivity) hs).trans
    unfold batchRankFraction h d
    push_cast
    exact le_of_eq (by ring)
  have ht : T ≤ ↑(J*d) * (n:ℝ) * (2:ℝ)^(l/8) := by
    have hbound := batch_delay_support_budget hl (n*J)
    dsimp only at hbound
    push_cast at hbound
    simpa only [T, t, h, d, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hbound
  exact batch_rank_sparse_obstruction P hP.flat
    (fun _ hL => rectangle_diagonal_price P hP.flat hL.le (by norm_num))
    (fun _ _ _ had e _ hL => enumerated_fourier_rectanglePrice P hP had e hL.le)
    (algebraMap K (AlgebraicClosure K))
    (fun jd : Fin (J*d) => B (finProdFinEquiv.symm jd).1) hn hl _ T hT hr ht
    (jointError_augmented_repeat B he d)

open Filter in
theorem exists_batch_large_cutoff :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → 1000 ≤ Real.sqrt (Real.logb 2 n) := by
  have h : Tendsto (fun n : ℕ => Real.sqrt (Real.logb 2 n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (eventually_ge_atTop 1000))
  exact ⟨max 2 N, le_max_left _ _, fun n hn => hN n ((le_max_right _ _).trans hn)⟩

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedUpper
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The uniform gate upper bound for independent Fourier transforms -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u v

/-- Every batch size uses the same constant, including when the groups and the
directions of the transforms vary from one coordinate block to the next. -/
theorem batchFourier_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {n J : ℕ} (K : Type v) [Field K]
      (B : Fin J → FourierBlock.{u,v} K n), 2 ≤ n →
      (complexity (batchMatrix B) : ℝ) ≤ C * (J * (n : ℝ)) *
        (1 + Real.logb 2 n) ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨C, hC, bound⟩ := fourierComplexity_upper.{u,v} hε
  refine ⟨C, hC, ?_⟩
  intro n J K _ B hn
  have localBound (j : Fin J) :
      (complexity (B j).matrix : ℝ) ≤
        C * n * (1 + Real.logb 2 n) ^ ((1 : ℝ) / 2 + ε) := by
    have h := bound (B j).G K (B j).admissible (by simpa only [FourierBlock.card_group] using hn)
    dsimp only at h
    rw [(B j).card_group] at h
    unfold FourierBlock.matrix
    split <;> rw [complexity_reindex]
    · exact h.2
    · exact h.1
  calc
    (complexity (batchMatrix B) : ℝ) ≤ ∑ j, (complexity (B j).matrix : ℝ) := by
      exact_mod_cast complexity_batchMatrix_le_sum B
    _ ≤ ∑ _j : Fin J, C * n * (1 + Real.logb 2 n) ^ ((1 : ℝ) / 2 + ε) :=
      Finset.sum_le_sum fun j _ => localBound j
    _ = _ := by simp <;> ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_DirectionalPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sublinear prices at the origin of the plane

Joint convexity gives a finite right derivative on every line through the
common origin. The derivatives are positively homogeneous and obey the
same convex interpolation inequalities as the original price.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Set OAI.LinearAlgebra.SpectralBooks
open scoped Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

variable {f : V → ℝ}

/-- Joint convexity on the whole placement space gives finite right slopes
along every ray at the common origin. -/
theorem tendsto_directionalPrice (hc : ConvexOn ℝ univ f) (hzero : f 0 = 0) (x : V) :
    Tendsto (fun h : ℝ ↦ f (h • x) / h) (𝓝[>] 0) (𝓝 (directionalPrice f x)) := by
  have hline : ConvexOn ℝ univ (fun t : ℝ ↦ f (t • x)) := by
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ a b ha hb hab
    simpa only [smul_eq_mul, add_smul, mul_smul] using
      hc.2 (mem_univ (u • x)) (mem_univ (v • x)) ha hb hab
  have hd := hline.hasDerivWithinAt_sInf_slope_of_mem_interior (x := 0) (by simp)
  apply tendsto_nhds_limUnder
  refine ⟨sInf (slope (fun t : ℝ ↦ f (t • x)) 0 '' {y : ℝ | y ∈ univ ∧ 0 < y}), ?_⟩
  simpa only [slope_fun_def_field, zero_smul, hzero, sub_zero] using
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd

/-- A joint convex interpolation inequality passes to the tangent price. -/
theorem convexOn_directionalPrice (hc : ConvexOn ℝ univ f) (hzero : f 0 = 0) :
    ConvexOn ℝ univ (directionalPrice f) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  apply le_of_tendsto_of_tendsto (tendsto_directionalPrice hc hzero _)
    (((tendsto_directionalPrice hc hzero x).const_mul a).add
      ((tendsto_directionalPrice hc hzero y).const_mul b))
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  change f (h • (a • x + b • y)) / h ≤ a * (f (h • x) / h) + b * (f (h • y) / h)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  simpa only [smul_add, smul_comm h a, smul_comm h b, smul_eq_mul] using
    hc.2 (mem_univ (h • x)) (mem_univ (h • y)) ha hb hab

/-- The tangent price is positively homogeneous and subadditive on placements. -/
theorem sublinearPrice_directionalPrice (hc : ConvexOn ℝ univ f) (hzero : f 0 = 0) :
    SublinearPrice (directionalPrice f) := by
  have hom (t : ℝ) (ht : 0 ≤ t) (x : V) : directionalPrice f (t • x) = t * directionalPrice f x := by
    rcases ht.eq_or_lt with rfl | hpos
    · simp only [zero_smul, zero_mul]
      apply tendsto_nhds_unique (tendsto_directionalPrice hc hzero _)
      simp [hzero]
    · apply tendsto_nhds_unique (tendsto_directionalPrice hc hzero _)
      simpa only [smul_smul, mul_comm t] using
        tangentPrice_rescale (f := fun h : ℝ ↦ f (h • x)) (tendsto_directionalPrice hc hzero x) hpos
  refine ⟨hom, fun x y ↦ ?_⟩
  have h := (convexOn_directionalPrice hc hzero).2 (mem_univ x) (mem_univ y)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  rw [← smul_add, hom _ (by norm_num)] at h
  simp only [smul_eq_mul] at h
  linarith

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PriceBlowup
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral prices on metric blowups

All placed tensors on all finite site sets use one ultrafilter. A finite
placement of distinct sites stays injective eventually, so compactness of the
normalized spectrum in its original tensor semiring supplies its limiting
spectral point. The completed CAT(0) tangent cone is such a blowup.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction SiteTensor

variable {K X Y L : Type*} [Field K] [PseudoMetricSpace X] [MetricSpace Y]

/-- Representatives of a placement compute the price of its tensor in the
resulting spectral space, jointly along the given ultrafilter. -/
theorem tendsto_blowupFamily_price {Z : L → Type*} [∀ i, PseudoMetricSpace (Z i)]
    (H : ∀ i, SpectralPlacementPrices K (Z i)) (u : Ultrafilter L)
    (scale : L → ℝ) (hs : ∀ i, 0 < scale i) (point : ∀ i, Y → Z i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q)))
    {A : Type} [Fintype A] (T : Raw.{0} A K) (p : A → Y) :
    Tendsto (fun i => (H i).price T (point i ∘ p) / scale i) (u : Filter L)
      (𝓝 ((blowupFamily H u scale hs point y₀ hdist).price T p)) :=
  (blowupPriceFamily_spec u scale hs point y₀ hdist _ (fun i => (H i).price T)
    (fun i => (H i).collapsed T) (fun i => (H i).transport T)).1 p

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_TangentPlane
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneously homogeneous spectral prices on a Euclidean plane

All tensors, basis dimensions and site configurations use one blowup based
at the origin, with scale `1/(n+1)`. Convexity in the placements identifies
each of these ultralimits with an ordinary one-sided directional derivative.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open Filter Set
open scoped Topology

noncomputable section

variable {K E : Type*} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tendsto_tangentPlaneScale : Tendsto tangentPlaneScale atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall tangentPlaneScale_pos⟩

/-- Every finite tensor and placement has the specified limit in the same
spectral assignment on the blown-up plane. -/
theorem tendsto_tangentPlane_price (P : SpectralPlacementPrices K E) {I : Type} [Fintype I]
    (T : Raw.{0} I K) (x : I → E) :
    Tendsto (fun n : ℕ ↦ P.price T (tangentPlaneScale n • x) / tangentPlaneScale n)
      (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 ((tangentPlane P).price T x)) :=
  SpectralPlacementPrices.tendsto_blowupFamily_price (fun _ ↦ P) (Ultrafilter.of atTop)
    tangentPlaneScale tangentPlaneScale_pos (fun n p ↦ tangentPlaneScale n • p)
    0 rescaled_dist_tendsto T x

/-- When the original price is jointly convex, the price of an individual
placement in the new plane equals its actual directional derivative. -/
theorem tangentPlane_price_eq_directionalPrice (P : SpectralPlacementPrices K E)
    {I : Type} [Fintype I] (T : Raw.{0} I K) (hc : ConvexOn ℝ univ (P.price T)) (x : I → E) :
    (tangentPlane P).price T x = directionalPrice (P.price T) x := by
  apply tendsto_nhds_unique (tendsto_tangentPlane_price P T x)
  exact ((tendsto_directionalPrice hc (P.collapsed T 0) x).comp tendsto_tangentPlaneScale).mono_left
    (Ultrafilter.of_le _)

/-- The single new spectral placement has positively homogeneous, jointly
subadditive prices for every raw tensor whose original price is jointly convex. -/
theorem tangentPlane_sublinear (P : SpectralPlacementPrices K E) {I : Type} [Fintype I]
    (T : Raw.{0} I K) (hc : ConvexOn ℝ univ (P.price T)) :
    SublinearPrice ((tangentPlane P).price T) := by
  rw [funext (tangentPlane_price_eq_directionalPrice P T hc)]
  exact sublinearPrice_directionalPrice hc (P.collapsed T 0)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_OldSiteEmbedding
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.phasePointValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adjoining an unoccupied tensor site

The new leg has a single basis vector, so adjoining it preserves old
restrictions, products and nonvanishing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor

universe v u w
variable {I : Type u} {K : Type w}

namespace Raw

variable [Fintype I] [CommSemiring K]

/-- A map on the scalar leg acts by a scalar which an old site can absorb. -/
@[simp] theorem embedOld_restricts_iff [Nonempty I] {X Y : Raw.{v} I K} :
    X.embedOld.Restricts Y.embedOld ↔ X.Restricts Y := by
  refine ⟨?_, embedOld_restricts⟩
  rintro ⟨M, hM⟩
  let : DecidableEq (Option I) := Classical.decEq _
  let c := M none PUnit.unit PUnit.unit
  let Z : Raw.{v} I K := {Y with coeff := c • Y.coeff}
  have hZ : Z.Restricts Y := scalar_mul_restricts c Y.coeff
  refine restrict_trans (Y := Z.coeff) ?_ hZ
  refine ⟨fun i => M (some i), fun x => ?_⟩
  refine (hM (X.embedOldCoords.symm x)).trans ?_
  apply Fintype.sum_equiv Y.embedOldCoords
  intro y
  rw [Fintype.prod_option]
  let P := ∏ i, M (some i) (x i) (y (some i))
  change Y.coeff (Y.embedOldCoords y) * (c * P) = (c * Y.coeff (Y.embedOldCoords y)) * P
  ac_rfl

end Raw

variable [Fintype I] [CommSemiring K]

/-- Restriction order on the old classes is preserved and reflected. -/
@[simp] theorem embedOldClass_le_iff [Nonempty I] (X Y : TensorClass.{v} I K) :
    embedOldClass X ≤ embedOldClass Y ↔ X ≤ Y :=
  Quotient.inductionOn₂ X Y fun _ _ => Raw.embedOld_restricts_iff

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_RadialPlaneLaws
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometric laws of the homogeneous spectral plane

The spectral flat diagonal theorem determines the common-label price.
The common-label copying degeneration gives the copying inequality. The
single radial blowup therefore satisfies all three geometric laws required
in the character-table saturation argument.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open HyperbolicObstruction Set
open scoped Classical

variable {K : Type*} [Field K]

/-- A sublinear price obeys the synchronized geodesic convexity inequality
on Euclidean placements. -/
theorem spectralPlane_jointlyConvexDiagonal (P : SpectralPlacementPrices K Plane)
    (hsub : ∀ {I : Type} [Fintype I] [Nonempty I], SublinearPrice (P.price (Raw.diagonal I K (Fin 2)))) :
    P.JointlyConvexDiagonal (innerProductSpace_catZero Plane) := by
  let hE := innerProductSpace_catZero Plane
  intro I _ _ x y t ht
  have hseg (i : I) : CATZero.segment hE (x i) (y i) t = (1-t) • x i + t • y i := by
    rw [← AffineMap.lineMap_apply_module]
    symm
    apply CATZero.eq_segment_of_dist hE ht
    · rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1]
    · rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  change P.price (Raw.diagonal I K (Fin 2)) (fun i ↦ CATZero.segment hE (x i) (y i) t) ≤ _
  simp only [hseg]
  have h := hsub (I := I)
  exact (h.add_le ((1-t) • x) (t • y)).trans_eq
    (congrArg₂ (· + ·) (h.hom _ (sub_nonneg.mpr ht.2) _) (h.hom _ ht.1 _))

/-- Sublinearity of the actual placed binary diagonals implies their flat law
in the plane. -/
theorem fourier_flat_law_of_sublinear (P : SpectralPlacementPrices K Plane)
    (hsub : ∀ {I : Type} [Fintype I] [Nonempty I], SublinearPrice (P.price (Raw.diagonal I K (Fin 2))))
    (S : Finset Plane) (hS : S.Nonempty) : P.diagonal S = meanWidth S hS := by
  simpa using P.flatDiagonalLaw_isometry (innerProductSpace_catZero Plane)
    (spectralPlane_jointlyConvexDiagonal P hsub) isometry_id S hS

/-- Sublinearity suffices for all the additional laws of the spectral plane:
flat diagonal prices and copying follow for the actual assignment. -/
theorem fourierPlaneLaws_of_sublinear (P : SpectralPlacementPrices K Plane)
    (hsub : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), SublinearPrice (P.price T)) :
    FourierPlaneLaws P :=
  ⟨hsub, fourier_flat_law_of_sublinear P (fun {_} _ _ ↦ hsub _)⟩

/-- Starting with a jointly convex spectral plane over `K`, the canonical
radial blowup gives a single assignment satisfying all Fourier plane laws. -/
theorem tangentPlane_fourierPlaneLaws (P : SpectralPlacementPrices K Plane)
    (hc : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), ConvexOn ℝ univ (P.price T)) :
    FourierPlaneLaws (tangentPlane P) :=
  fourierPlaneLaws_of_sublinear _ (fun T ↦ tangentPlane_sublinear P T (hc T))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedTheorem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Theorem 1.1 of *Batched Fourier transforms and the geometry of linear networks*

For large orders, delay dilation turns a joint border point into a repeated
list of inputs and outputs with one global rank budget and one global support
budget. The spectral plane over the algebraic closure rules out this list
when the state count is too small. A two-minor argument covers the remaining
orders. The cutoff is fixed before choosing the field, order or batch size.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u v

/-- The exact lower estimate follows by specializing the joint error to zero. -/
theorem batchedFourierComplexity_of_robustLower (lower : RobustBatchFourierLower.{u,v}) :
    BatchedFourierComplexityTheorem.{u,v} := by
  obtain ⟨c, β, η, hc, hβ, hη, lower⟩ := lower
  refine ⟨c, β, η, hc, hβ, hη, fun ε hε => ?_⟩
  obtain ⟨C, hC, upper⟩ := batchFourier_upper.{u,v} hε
  refine ⟨C, hC, ?_⟩
  intro J n K _ B hJ hn
  have robust := lower K B hJ hn
  refine ⟨⟨robust _ ?_, upper K B hn⟩, robust⟩
  exact (realizableAtMost_complexity _).geometricBorder.jointError (by positivity) (by positivity)

/-- A uniform robust bound beyond a fixed cutoff extends to every order. Both the
error fractions and the lower constant may be decreased when joining the two ranges. -/
theorem batchedFourierComplexity_of_largeOrders {N : ℕ} (hN : 2 ≤ N)
    {c β η : ℝ} (hc : 0 < c) (hβ : 0 < β) (hη : 0 < η)
    (large : ∀ {J n : ℕ} (K : Type v) [Field K] (B : Fin J → FourierBlock.{u,v} K n),
      1 ≤ J → N ≤ n → ∀ S : ℕ,
      let h : ℝ := J * (n : ℝ)
      let l := Real.sqrt (Real.logb 2 n)
      JointErrorBorderAtMost (batchMatrix B) S (β * h) (η * h * (2 : ℝ) ^ (l / 8)) →
        c * h * l ≤ S) : BatchedFourierComplexityTheorem.{u,v} := by
  apply batchedFourierComplexity_of_robustLower
  obtain ⟨c₀, β₀, η₀, hc₀, hβ₀, hη₀, small⟩ := batchFourier_bounded_orders.{u,v} N hN
  refine ⟨min c c₀, min β β₀, min η η₀, lt_min hc hc₀, lt_min hβ hβ₀, lt_min hη hη₀, ?_⟩
  intro J n K _ B hJ hn S
  dsimp only
  intro h
  by_cases hcut : N ≤ n
  · apply le_trans _ (large K B hJ hcut S (h.mono ?_ ?_))
    all_goals (gcongr; exact min_le_left ..)
  · apply le_trans _ (small K B hn (le_of_not_ge hcut) S (h.mono ?_ ?_))
    all_goals (gcongr; exact min_le_right ..)

/-- Theorem 1.1. The same positive lower constant and error fractions work
for all admissible fields, group orders, batch sizes and transform directions. -/
theorem batchedFourierComplexity_oai : BatchedFourierComplexityTheorem.{u,v} := by
  obtain ⟨N, hN, hcut⟩ := exists_batch_large_cutoff
  have hb : 0 < batchRankFraction := by unfold batchRankFraction; positivity
  apply batchedFourierComplexity_of_largeOrders hN
    (show 0 < batchRankFraction / 128 by positivity) hb (by norm_num : (0 : ℝ) < 1 / 4)
  intro J n K _ B hJ hn S
  obtain ⟨P, hP⟩ := OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane (AlgebraicClosure K)
  exact large_batch_lower (tangentPlane P) (tangentPlane_fourierPlaneLaws P hP)
    B hJ (hN.trans hn) (hcut n hn) S

end FiniteFourier
end LinearAlgebra
end OAI
end

theorem solution.{u, v} : type_of% @OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity_oai.{u, v} := @OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity_oai.{u, v}
