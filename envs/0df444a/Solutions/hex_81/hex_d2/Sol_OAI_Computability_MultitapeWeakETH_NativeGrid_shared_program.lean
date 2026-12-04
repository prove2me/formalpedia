-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.NativeGrid.shared_program
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:39:11.078683+00:00
-- url     : https://prove2.me/submissions/6ff3fef9-f419-4822-bc54-6cec0d2c9e1f

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_d0.hex_1a.Def_OAIQ684E013
import Definitions.hex_43.hex_b9.Def_OAIQ684E014
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BoundedIteration
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Iterating a physical step on a bounded family of reachable states -/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication.Code

/-- A single tape program iterates the supplied step. The polynomial size
estimate need only hold on prefixes from each actual seed, and the ghost
index is never supplied to the program. -/
theorem bounded_iteration {I X : Type} [Codec X] (scale fuel : I → ℕ) (seed : I → X)
    (step : X → X) (program : Poly step) (hf : Dom scale fuel)
    (C d : ℕ) (bounded : ∀ i j, j ≤ fuel i → size (step^[j] (seed i)) ≤ C*(scale i+1)^d) :
    Task.BT scale (fun i => send (tally (fuel i),seed i)) (fun i => send (step^[fuel i] (seed i))) := by
  let D (l : Tally) (i : I) := l.length ≤ fuel i
  let acc (l : Tally) (i : I) := step^[fuel i-l.length] (seed i)
  let Q := {q : Unit × Tally × I // D (q.1 :: q.2.1) q.2.2}
  let L (q : Q) := scale q.val.2.2
  let input (q : Q) := (q.val.1,acc (q.val.1::q.val.2.1) q.val.2.2)
  have size_input : Dom L (fun q => size (input q)) := by
    apply (((Dom.const L C).mul (((Dom.base L).add (Dom.const L 1)).pow d)).add (Dom.const L 2)).mono
    intro q
    have b := bounded q.val.2.2 (fuel q.val.2.2 - (q.val.1::q.val.2.1).length) (Nat.sub_le ..)
    change 1 + size (acc (q.val.1::q.val.2.1) q.val.2.2) + 1 ≤ _
    dsimp only [acc,L]
    omega
  have machine := ((Easy.snd (X:=Unit)).poly.compose program).on size_input
  obtain ⟨a,⟨e,A,ha⟩,task⟩ := machine
  let time (i : I) := A*(scale i+1)^e
  have sweep := Task.sweep (p:=fun (_ : I) => send (X:=Unit)) (w:=fun l i => send (acc l i))
    (a:=fun _ _ i => time i) (D:=D)
    (fun x l i h => Nat.le_trans (Nat.le_succ _) h)
    (show Task _ _ _ from (task.mono ha).conform (by intro; rfl) (fun _ => rfl) (fun q => ?_))
  · have charge (i : I) (l : Tally) : Task.foldCost (fun x _ => time i+(send x).count) l =
        (time i+2)*l.length + 1 := by
      induction l with
      | nil => rfl
      | cons u l ih =>
        change time i + 1 + 1 + Task.foldCost _ l = _
        rw [ih,List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    have run := sweep.on (fun i : I => (⟨(tally (fuel i),i),by simp [D]⟩ : {q : Tally × I // D q.1 q.2}))
    refine ⟨fun i => (time i+2)*fuel i+1,
      ((((Dom.const scale A).mul (((Dom.base scale).add (Dom.const scale 1)).pow e)).add (Dom.const scale 2)).mul hf
        |>.add (Dom.const scale 1)),run.conform ?_ ?_ ?_⟩
    · intro i; simp only [charge,tally_length]
    · intro i; simp [acc,Task.forest_send]
    · intro i; simp [acc]
  · rcases q with ⟨⟨u,l,i⟩,h⟩
    change send (step (step^[fuel i-(u::l).length] (seed i))) = send (step^[fuel i-l.length] (seed i))
    change l.length+1 ≤ fuel i at h
    rw [List.length_cons,show fuel i-l.length = (fuel i-(l.length+1))+1 by omega,Function.iterate_succ_apply']

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BoundedSweep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A charged physical fold over a list of binary records -/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication.Code

/-- Consume the records on the input tape in their supplied order. The
encoded accumulator may depend on the original input and the unread suffix. -/
theorem bounded_sweep {I A : Type} [Codec A] (budget : I → ℕ) (records : I → List A)
    (acc : List A → I → Tree) (hr : Dom budget (fun i => size (records i)))
    (step : Task.BT (fun q : SweepRow records => budget q.val.2.2)
      (fun q => .fork (send q.val.1) (acc (q.val.1 :: q.val.2.1) q.val.2.2))
      (fun q => acc q.val.2.1 q.val.2.2)) :
    Task.BT budget (fun i => .fork (send (records i)) (acc (records i) i)) (acc []) := by
  obtain ⟨a,⟨k,C,ha⟩,body⟩ := step
  let time (i : I) := C*(budget i+1)^k
  let D (l : List A) (i : I) := l <:+ records i
  have run := Task.sweep (p:=fun (_ : I) => send (X:=A)) (w:=acc) (a:=fun _ _ i => time i) (D:=D)
    (fun b l i ⟨pre,eq⟩ => ⟨pre++[b],by simpa using eq⟩) (body.mono ha)
  have price (i : I) (l : List A) :
      Task.foldCost (fun v _ => time i+(send v).count) l = time i*l.length + size l := by
    induction l with
    | nil => simp [Task.foldCost]
    | cons x l ih =>
      change time i+size x+1+Task.foldCost _ l = _
      rw [ih,List.length_cons,Nat.mul_add,Nat.mul_one,size_cons]
      omega
  have cost := ((Dom.const budget C).mul (((Dom.base budget).add (Dom.const budget 1)).pow k)).mul
    (hr.mono fun i => (duration (records i)).le)
  refine ⟨fun i => time i*(records i).length+size (records i),cost.add hr,?_⟩
  have exec := run.on (fun i => (⟨(records i,i),List.suffix_rfl⟩ : {p : List A × I // D p.1 p.2}))
  exact exec.conform (fun i => price i _) (fun i => by simp [Task.forest_send]) (fun _ => rfl)

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.VPVNP_RAMPrivateLog
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear-scan private memory

A fresh call has an empty list of writes. Storing a word conses an address and
value, while loading scans from the head and defaults to zero. A write to a
previously used address therefore supersedes its older entries. Each scan
compares full words without ever iterating up to a supplied address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C D : Type*}

namespace PrivateRAM

variable {p r k : ℕ}

theorem WriteLog.memory_cons (log : WriteLog w) (key v : Word w) :
    WriteLog.memory ((key, v) :: log) = Function.update (WriteLog.memory log) key v := by
  funext a
  by_cases h : a = key <;> simp [WriteLog.memory, WriteLog.scan, h, Function.update_of_ne]

theorem Instr.nextLog_length_le (i : Instr w p r k) (l : LogConfig w p r) :
    (i.nextLog l).length ≤ l.writes.length + 1 := by cases i <;> simp [Instr.nextLog]

/-- The logged dispatcher implements all of the direct-memory opcodes. -/
theorem Instr.runLogged_correct (i : Instr w p r k) (pub : Fin k → Word w) (l : LogConfig w p r) :
    (i.runLogged pub l).mapState LogConfig.denote = i.run pub l.denote := by
  cases i <;>
    simp [Instr.runLogged, Instr.run, CallAction.mapState, Instr.nextLog, LogConfig.denote,
      Config.put, Config.store, WriteLog.memory_cons]

theorem Machine.logProgram_step (M : Machine w p r k) (l : LogConfig w p r) :
    (M.logProgram.step l).mapState LogConfig.denote = M.program.step l.denote :=
  (M.code l.pc).runLogged_correct M.publicData l

end PrivateRAM
end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMSerialization
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary messages of the RAM transcript

Lemma 10.1 sends an eight-word successor message and a block of `4H`
five-word records at each cross-site sorting layer. Each word occupies exactly
`w` bits in little-endian order. The parsers below decode fixed-size fields and
check the input against the canonical encoding. This rejects unknown tags,
nonzero padding, and nonzero state fields for halted calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

variable {w k : ℕ}

theorem wordBits_zero (j : Fin w) : wordBits w 0 j = false := by
  change (finFunctionFinEquiv.symm (0 : Word w) j == 1) = false
  have hz : finFunctionFinEquiv.symm (0 : Word w) j = 0 := by
    apply Fin.ext
    simp [finFunctionFinEquiv_symm_apply_val]
  simp [hz]

end RAMSerialization

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogControl
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite bit-stack control for a private RAM write log

Parallel streams store the newest-first addresses, values, and one occupancy
bit per entry. The query stack itself sets the word width. Even width zero
therefore permits distinct entries. Bits visited during lookup are saved and
restored before return.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Elementary instruction proofs can be stated directly in terms of a bank. -/
theorem stepPush {Q : Type*} {code : StackCode Port Q} (s : Bank) {u v p b}
    (h : code u = .push p b v) :
    StackStep code u s.stacks v (s.set p (b :: s.stacks p)).stacks := by
  simpa only [Bank.update_stacks] using StackStep.push (s := s.stacks) h

theorem stepPop {Q : Type*} {code : StackCode Port Q} (s : Bank) {u p f}
    (h : code u = .pop p f) :
    StackStep code u s.stacks (f (s.stacks p).head?) (s.set p (s.stacks p).tail).stacks := by
  simpa only [Bank.update_stacks] using StackStep.pop (s := s.stacks) h

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeStackLift
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing a stack routine in a larger machine

Stack labels may be renamed into any disjoint set of ports. Control labels
may name states of the caller. Deterministic executions can be installed even
when a terminal state of the subroutine is used as a continuation by the caller.
Only the installed stacks can change during such an execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q R : Type*}

theorem installStacks_outside {ports : K → L} (base : Stacks L) (small : Stacks K) {l : L}
    (hl : ∀ k, ports k ≠ l) : installStacks ports base small l = base l := by
  simp [installStacks, not_exists.mpr hl]

theorem installStacks_eq {ports : K → L} (hp : Function.Injective ports) (base : Stacks L)
    (small : Stacks K) (he : ∀ k, base (ports k) = small k) :
    installStacks ports base small = base := by
  funext l
  by_cases hm : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := hm
    rw [installStacks_at hp, he]
  · exact installStacks_outside _ _ (not_exists.mp hm)

theorem installStacks_update [DecidableEq K] [DecidableEq L] {ports : K → L}
    (hp : Function.Injective ports) (base : Stacks L) (small : Stacks K) (k : K) (v : List Bool) :
    Function.update (installStacks ports base small) (ports k) v =
      installStacks ports base (Function.update small k v) := by
  funext l
  by_cases hm : ∃ j, ports j = l
  · obtain ⟨j, rfl⟩ := hm
    by_cases hj : j = k
    · subst j
      simp [installStacks_at hp]
    · simp [Function.update_of_ne (fun h => hj (hp h)), Function.update_of_ne hj, installStacks_at hp]
  · have hl := not_exists.mp hm
    rw [Function.update_of_ne (Ne.symm (hl k)), installStacks_outside _ _ hl,
      installStacks_outside _ _ hl]

variable [DecidableEq K] [DecidableEq L]

/-- Lift one deterministic source instruction with exactly the same cost. -/
theorem StackStep.lift {src : StackCode K Q} {target : StackCode L R} {q s q' s'}
    (run : StackStep src q s q' s') (ports : K → L) (hp : Function.Injective ports) (labels : Q → R)
    (base : Stacks L) (hc : ∀ u, (src u).returns = false → target (labels u) = (src u).rename ports labels) :
    StackStep target (labels q) (installStacks ports base s) (labels q') (installStacks ports base s') := by
  cases run with
  | push h =>
    have he := hc q (by simp [h])
    rw [h, StackOp.rename] at he
    simpa only [installStacks_at hp, installStacks_update hp] using
      (StackStep.push (s := installStacks ports base s) he)
  | pop h =>
    have he := hc q (by simp [h])
    rw [h, StackOp.rename] at he
    simpa only [Function.comp_apply, installStacks_at hp, installStacks_update hp] using
      (StackStep.pop (s := installStacks ports base s) he)
  | goto h => exact .goto ((hc _ (by simp [h])).trans (by simp [h]))

/-- Linking preserves each step and each ambient stack outside the routine.
No control equality is required at the final state if it returns. -/
theorem StackRuns.lift {src : StackCode K Q} {target : StackCode L R} {n q s q' s'}
    (run : StackRuns src n q s q' s') (ports : K → L) (hp : Function.Injective ports) (labels : Q → R)
    (base : Stacks L) (hc : ∀ u, (src u).returns = false → target (labels u) = (src u).rename ports labels) :
    StackRuns target n (labels q) (installStacks ports base s) (labels q') (installStacks ports base s') := by
  induction run with
  | nil => exact .nil ..
  | cons hs _ ih => exact .cons (hs.lift ports hp labels base hc) ih

end RAMTape

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StructuredStackLink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing a structured routine inside its caller

Installed instructions keep the same stack labels. The last ordinary
instruction returns directly to the caller's continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R : Type*} [DecidableEq K]

/-- A deterministic run transfers to its caller without changing its cost. -/
theorem Runs.link {inner : Routine K Q} {t : ℕ} {s out : Stacks K}
    (run : inner.Runs t s out) (outer : Routine K R) (label : Q → R) (resume : Option R)
    (h : ∀ q, outer.code (label q) = inner.install label resume q) :
    StackRuns outer.standalone t (some (label inner.entry)) s resume out := by
  let labels (q : Option Q) := q.elim resume (some ∘ label)
  have hc (q : Option Q) (hq : (inner.standalone q).returns = false) :
      outer.standalone (labels q) = (inner.standalone q).rename id labels := by
    cases q with
    | none => contradiction
    | some q => exact h q
  have hi (st : Stacks K) : installStacks id s st = st := by
    funext k
    exact installStacks_at Function.injective_id s st k
  simpa only [labels, Option.elim_none, Option.elim_some, Function.comp_apply, hi] using
    run.lift id Function.injective_id labels s hc

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StructuredStackRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact deterministic runs of stack routines

Sequencing adds the costs of its components. A dispatch on the top symbol
consumes one instruction in addition to the run of the selected branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R M : Type*} [DecidableEq K]

theorem Runs.followedBy {a : Routine K Q} {b : Routine K R} {n m : ℕ} {s u out : Stacks K}
    (ha : a.Runs n s u) (hb : b.Runs m u out) : (a.followedBy b).Runs (n + m) s out :=
  (ha.link (a.followedBy b) Sum.inl (some (.inr b.entry)) (fun _ => rfl)).trans
    (hb.link (a.followedBy b) Sum.inr none (fun _ => rfl))

theorem runs_ret (s : Stacks K) : (ret : Routine K Unit).Runs 1 s s :=
  .cons (.goto rfl) (.nil ..)

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAPorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack bank and returning routines for fixed RAM instruction tables

The program counter is in finite control. Registers, the persistent word and
public words have distinct stack labels. The three stored private-log streams
share the address-log convention. Work ports 14 and 15 serve as scratch for
operand copies, independently of the arithmetic and address-log routines.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

namespace FiniteRoutine

variable {K L Q : Type}

theorem Runs.followedBy [DecidableEq K] {a b : FiniteRoutine K} {m n : ℕ} {s t u : Stacks K}
    (ha : a.Runs m s t) (hb : b.Runs n t u) : (a.followedBy b).Runs (m + n) s u :=
  Routine.Runs.followedBy ha hb

theorem runs_ofStackCode [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) (base : Stacks L)
    {t : ℕ} {s u : Stacks K} (h : StackRuns src t entry s exit u) :
    (ofStackCode src ports entry normal).Runs t (installStacks ports base s) (installStacks ports base u) := by
  let labels (q : Q) : Option Q := if normal q then none else some q
  let target := (ofStackCode src ports entry normal).body.standalone
  have hc (q : Q) (hn : (src q).returns = false) : target (labels q) = (src q).rename ports labels := by
    have hq : normal q = false := by
      cases h : normal q with
      | false => rfl
      | true => exact Bool.noConfusion ((hs q h).symm.trans hn)
    simp [target, labels, ofStackCode, ofRoutine, Routine.standalone, Routine.close, hq]
  have lifted := h.lift ports hp labels base hc
  simp only [labels, he, hx, Bool.false_eq_true, ite_false, if_false, ite_true, if_true] at lifted
  exact lifted

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

theorem bank_updateReg (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (i : Fin r) (v : Word w) :
    Function.update (bank pub persistent reg log) (.reg i) (wordBits v) =
      bank pub persistent (Function.update reg i v) log := by
  funext j
  cases j with
  | reg j => by_cases he : j = i <;> simp [bank, he]
  | pub | persistent | work | logPort => simp [bank]

end ISA
end RAMTape

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.RAMTape.StackOp.rename _root_.OAI.Computability.VPVNP.RAMTape.StackOp.returns _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at _root_.OAI.Computability.VPVNP.TapeWord.value_zeros _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading register, public-word and fixed-literal operands

A finite-state scan copies one bit per source cell, restoring the original
word and overwriting the destination. Its finite output transition may copy
the input bits unchanged, or ignore them and emit the low bits of a fixed
literal. In the latter case the source supplies only the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Operand

open RAMTape BurstRAM

variable {A : Type*}

private theorem emitted_length (step : A → Bool → Bool × A) (a : A) (xs : List Bool) :
    (emitted step a xs).1.length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ _ ih => simp [emitted, ih]

private theorem update_stacks (x s t o word : List Bool) (k : ScanPort) :
    Function.update (scanStacks x s t o) k word = match k with
      | .left => scanStacks word s t o
      | .right => scanStacks x word t o
      | .tmp => scanStacks x s word o
      | .out => scanStacks x s t word := by
  funext j; cases k <;> cases j <;> simp [scanStacks]

private theorem clear_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool) :
    StackRuns (code step) (o.length + 1) (.clear a) (scanStacks x s t o) (.read a) (scanStacks x s t []) := by
  induction o with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks]); exact .nil ..
  | cons b o ih => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks]); exact ih

private theorem read_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool) :
    StackRuns (code step) (3 * x.length + 1) (.read a) (scanStacks x s t o)
      (.restore (emitted step a x).2) (scanStacks [] (x.reverse ++ s) ((emitted step a x).1.reverse ++ t) o) := by
  induction x generalizing a s t with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks]); exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, emitted, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    exact ih _ _ _

private theorem restore_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool)
    (hlen : s.length = t.length) :
    StackRuns (code step) (4 * s.length + 1) (.restore a) (scanStacks x s t o)
      (.done a) (scanStacks (s.reverse ++ x) [] [] (t.reverse ++ o)) := by
  induction s generalizing x t o with
  | nil =>
    have ht : t = [] := List.length_eq_zero_iff.mp hlen.symm
    subst t
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    exact .nil ..
  | cons b s ih =>
    cases t with
    | nil => simp at hlen
    | cons d t =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      exact ih _ _ _ (Nat.succ.inj hlen)

/-- The source is preserved, the destination is overwritten, and both
scratch stacks are empty on return. -/
theorem run (step : A → Bool → Bool × A) (a : A) (x old : List Bool) :
    StackRuns (code step) (old.length + 7 * x.length + 3) (.clear a) (scanStacks x [] [] old)
      (.done (emitted step a x).2) (scanStacks x [] [] (emitted step a x).1) := by
  have hc := clear_run step a x [] [] old
  have hr := read_run step a x [] [] []
  simp only [List.append_nil] at hr
  have hs := restore_run step (emitted step a x).2 [] x.reverse (emitted step a x).1.reverse []
    (by simp [emitted_length])
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hs
  convert (hc.trans hr).trans hs using 1
  all_goals try with_reducible_and_instances rfl
  omega

private theorem emitted_copy (x : List Bool) : emitted copyBit () x = (x, ()) := by
  induction x <;> simp [emitted, copyBit, *]

theorem copy_run (x old : List Bool) :
    StackRuns (code copyBit) (old.length + 7 * x.length + 3) (.clear ()) (scanStacks x [] [] old)
      (.done ()) (scanStacks x [] [] x) := by simpa [emitted_copy] using run copyBit () x old

private theorem emitted_literal (k : ℕ) (a : Fin (k + 1)) (x : List Bool) :
    value (emitted (literalBit k) a x).1 + 2^x.length * (emitted (literalBit k) a x).2.val = a.val := by
  induction x generalizing a with
  | nil => simp [emitted, value]
  | cons b x ih =>
    have h := ih (literalBit k a b).2
    have hl : (literalBit k a b).1.toNat = a.val % 2 := by
      by_cases hz : a.val % 2 = 1 <;> simp [literalBit, hz]
      omega
    simp only [emitted, value, hl, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
    change _ + _ = a.val / 2 at h
    omega

/-- Load a width-dependent residue of a fixed constant. -/
theorem literal_run {w : ℕ} (k : ℕ) (widthTemplate : Word w) (old : List Bool) :
    ∃ final : Fin (k + 1), StackRuns (code (literalBit k)) (old.length + 7*w + 3)
      (.clear (Fin.last k)) (scanStacks (wordBits widthTemplate) [] [] old) (.done final)
      (scanStacks (wordBits widthTemplate) [] [] (wordBits (Fin.ofNat (2^w) k))) := by
  let x := wordBits widthTemplate
  let a := Fin.last k
  let z := emitted (literalBit k) a x
  have hx : x.length = w := length_wordBits _
  have hz : z.1.length = w := (emitted_length _ _ _).trans hx
  have hv := emitted_literal k a x
  change value z.1 + 2^x.length * z.2.val = k at hv
  have hlo := value_lt z.1
  rw [hz] at hlo
  have he : z.1 = wordBits (Fin.ofNat (2^w) k) := by
    apply eq_of_length_value (by simpa using hz)
    have hm := congrArg (fun n => n % 2^w) hv
    simpa only [value_wordBits, Fin.val_ofNat, hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo] using hm
  refine ⟨z.2, ?_⟩
  have hr := run (literalBit k) a x old
  change StackRuns _ _ (State.clear a) (scanStacks x [] [] old) (State.done z.2) (scanStacks x [] [] z.1) at hr
  simpa only [hx, he] using hr

end TapeWord.Operand

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAOperand
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Architectural operand staging and scratch cleanup

Copies may read architectural, public, or temporary stacks. Two reserved
work stacks hold the reversed source and output during a copy. A same-register
copy is a separate no-op in the instruction dispatcher. Other instructions
stage their inputs before writing a destination that aliases an input.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM

variable {r k w : ℕ}

theorem copyPorts_injective {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src)
    (ht : copySafe dst) : Function.Injective (copyPorts src dst) := by
  obtain ⟨hs₁, hs₂⟩ := hs
  obtain ⟨ht₁, ht₂⟩ := ht
  have hw : (Port.work 14 : Port r k) ≠ .work 15 := fun he => (by decide : (14 : Fin 16) ≠ 15) (Port.work.inj he)
  intro i j he
  cases i <;> cases j <;> simp_all [copyPorts]

private theorem install_copy {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) (out : List Bool) :
    installStacks (copyPorts src dst) s (scanStacks (s src) [] [] out) = Function.update s dst out := by
  have hp := copyPorts_injective hd hs ht
  funext j
  by_cases h : ∃ i, copyPorts src dst i = j
  · obtain ⟨i, rfl⟩ := h
    rw [installStacks_at hp]
    cases i <;> simp [copyPorts, scanStacks, Function.update, hd, Ne.symm ht.1, Ne.symm ht.2, h14, h15]
  · have hj : j ≠ dst := fun he => h ⟨.out, he.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp h), Function.update_of_ne hj]

private theorem operandReturn_halts {A : Type} (step : A → Bool → Bool × A) :
    ∀ q, operandReturn q = true → ((Operand.code step) q).returns = true := by
  intro q h
  cases q <;> simp_all [operandReturn, Operand.code]

theorem loadOperand_runs {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) :
    (loadOperand src dst).Runs ((s dst).length + 7 * (s src).length + 3) s (Function.update s dst (s src)) := by
  have h := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl rfl (operandReturn_halts _) s (Operand.copy_run (s src) (s dst))
  rwa [install_copy hd hs ht s h14 h15, Function.update_eq_self, install_copy hd hs ht s h14 h15] at h

theorem clearPort_runs (i : Port r k) (s : Stacks (Port r k)) :
    (clearPort i).Runs ((s i).length + 1) s (Function.update s i []) := by
  suffices h : ∀ xs (t : Stacks (Port r k)), t i = xs →
      (clearPort i).Runs (xs.length + 1) t (Function.update t i []) by exact h _ s rfl
  intro xs
  induction xs with
  | nil =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    exact .cons hs (.nil ..)
  | cons b xs ih =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    have hr := ih (Function.update t i xs) (Function.update_self ..)
    rw [Function.update_idem] at hr
    exact .cons hs hr

theorem loadLiteral_run (n : ℕ) (dst : Fin r) (pub : Fin k → Word w) (persist : Word w)
    (reg : Fin r → Word w) (log : PrivateRAM.WriteLog w) :
    (loadLiteral n dst).Runs (8*w+3) (bank pub persist reg log)
      (bank pub persist (Function.update reg dst (Fin.ofNat (2^w) n)) log) := by
  let s := bank pub persist reg log
  obtain ⟨exit, h⟩ := Operand.literal_run n persist (s (.reg dst))
  have hd : (Port.persistent : Port r k) ≠ .reg dst := by simp
  have hs : copySafe (Port.persistent : Port r k) := by simp [copySafe]
  have ht : copySafe (Port.reg dst : Port r k) := by simp [copySafe]
  have hr := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl (exit := .done exit) rfl (operandReturn_halts _) s h
  change (loadLiteral n dst).Runs ((s (.reg dst)).length + 7*w+3)
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (s (.reg dst))))
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (wordBits (Fin.ofNat _ n)))) at hr
  rw [install_copy hd hs ht s rfl rfl, Function.update_eq_self, install_copy hd hs ht s rfl rfl] at hr
  dsimp only [s] at hr
  rw [bank_updateReg] at hr
  convert hr using 1
  all_goals try with_reducible_and_instances rfl
  change 8*w+3 = (wordBits (reg dst)).length + 7*w+3
  rw [length_wordBits]
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeRoutinePorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preserving the caller's other stacks when running a finite routine -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q : Type}

theorem installStacks_frame {ports : K → L} (hp : Function.Injective ports)
    {base target : Stacks L} {small : Stacks K} (hin : ∀ k, target (ports k) = small k)
    (hout : ∀ l, (∀ k, ports k ≠ l) → target l = base l) : installStacks ports base small = target := by
  funext l
  by_cases h : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := h
    exact (installStacks_at hp base small k).trans (hin k).symm
  · exact (installStacks_outside base small (not_exists.mp h)).trans (hout l (not_exists.mp h)).symm

end RAMTape

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordSimple
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.TapeWord.value_zeros _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic and logical RAM opcodes in the finite scan control

Addition and subtraction discard the final overflow bit. Parallel Boolean
operations use a dummy flag. The same subtraction run retains the unsigned
comparison result in its final state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

/-- Unsigned comparison of the operands can branch directly on the final
borrow of the subtraction scan. -/
theorem subScan_borrow {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (subScan c x y).2 = true ↔ value x < value y + c.toNat := by
  have hv := subScan_spec (c := c) hlen
  have hz := value_lt (subScan c x y).1
  rw [length_subScan hlen] at hz
  cases h : (subScan c x y).2 <;> simp only [h, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero,
    Nat.mul_one, Nat.add_zero] at hv <;> simp <;> omega

end TapeWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordComparison
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.TapeWord.value_zeros _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conditional jumps on staged RAM words

The equality scan remembers whether all pairs of bits have agreed so far.
For an unsigned less-than test, the subtraction scan's final borrow gives
the answer. The machine clears the emitted word before returning, keeping
the branch bit in finite control. The two staged inputs may contain copies
of the same register.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Comparison

open RAMTape BurstRAM

private theorem eq_flag (c : Bool) (xs ys : List Bool) (hlen : xs.length = ys.length) :
    (TapeWord.scan Op.eq.step c xs ys).2 = (c && decide (xs = ys)) := by
  induction xs generalizing c ys with
  | nil =>
    have hnil : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    simp [TapeWord.scan]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      rw [TapeWord.scan, ih _ ys (Nat.succ.inj hlen)]
      cases x <;> cases y <;> simp [Op.step]

private theorem flag {w : ℕ} (op : Op) (a b : Word w) :
    (TapeWord.scan op.step op.initial (wordBits a) (wordBits b)).2 = op.eval a b := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  cases op with
  | eq =>
    have he : wordBits a = wordBits b ↔ a = b := by
      refine ⟨fun h => Fin.ext ?_, congrArg wordBits⟩
      simpa only [value_wordBits] using congrArg value h
    simp [eq_flag _ _ _ hlen, Op.initial, Op.eval, he]
  | lt =>
    apply Bool.eq_iff_iff.mpr
    change (subScan false (wordBits a) (wordBits b)).2 = true ↔ decide (a.val < b.val) = true
    simpa only [value_wordBits, Bool.toNat_false, Nat.add_zero, decide_eq_true_eq] using
      subScan_borrow (c := false) hlen

private theorem install_id (base small : Stacks ScanPort) : installStacks id base small = small := by
  funext i
  exact installStacks_at Function.injective_id base small i

private theorem drain (op : Op) (f : Bool) (out : List Bool) :
    StackRuns (code op) (out.length + 1) (.scan (.done f)) (scanStacks [] [] [] out)
      (.done f) (scanStacks [] [] [] []) := by
  have updateOut (x y : List Bool) : Function.update (scanStacks [] [] [] x) .out y =
      scanStacks [] [] [] y := by funext p; cases p <;> simp [scanStacks]
  induction out with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [scanStacks, List.head?_nil, List.tail_nil, Option.elim_none, updateOut]
    exact .nil ..
  | cons b out ih =>
    refine .cons (.pop rfl) ?_
    simp only [scanStacks, List.head?_cons, List.tail_cons, Option.elim_some, updateOut]
    exact ih

/-- From two operand copies, return the exact conditional-jump decision and
empty all four ports in a width-independent control. -/
theorem word_run {w : ℕ} (op : Op) (a b : Word w) :
    StackRuns (code op) (6 * w + 3) (.scan (.left op.initial))
      (scanStacks (wordBits a) (wordBits b) [] [])
      (.done (op.eval a b)) (scanStacks [] [] [] []) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  let u := TapeWord.scan op.step op.initial (wordBits a) (wordBits b)
  have hs := scanRuns op.step op.initial (wordBits a) (wordBits b) [] hlen
  have rows (q : ScanState) (h : (scanCode op.step q).returns = false) :
      code op (.scan q) = (scanCode op.step q).rename id State.scan := by
    cases q <;> first | rfl | contradiction
  have run := hs.lift id Function.injective_id State.scan (fun _ => []) rows
  simp only [install_id, length_wordBits, List.append_nil, flag] at run
  have hw : u.1.length = w := (length_scan op.step op.initial _ _ hlen).trans (length_wordBits a)
  have clear := drain op (op.eval a b) u.1
  rw [hw] at clear
  convert run.trans clear using 1
  all_goals try with_reducible_and_instances rfl
  omega

end TapeWord.Comparison

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAComparison
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register comparisons for the conditional-jump dispatcher

The two operands are copied into independent work stacks before the scan,
even if both names refer to the same register. The scan returns one Boolean
at work port zero and empties the rest of its scratch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ}

private theorem comparisonPorts_injective : Function.Injective (comparisonPorts (r := r) (k := k)) := by
  intro i j h
  cases i <;> cases j <;> first | rfl | exact False.elim (of_decide_eq_false rfl (Port.work.inj h))

theorem compareRegs_run (op : Comparison.Op) (x y : Fin r) (pub : Fin k → Word w)
    (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    (compareRegs op x y).Runs (20 * w + 10) (bank pub persistent reg log)
      (Function.update (bank pub persistent reg log) (.work 0) [op.eval (reg x) (reg y)]) := by
  let s := bank pub persistent reg log
  let s₁ := Function.update s (.work 0) (wordBits (reg x))
  let s₂ := Function.update s₁ (.work 1) (wordBits (reg y))
  have hx : (loadOperand (.reg x) (.work 0)).Runs (7*w+3) s s₁ := by
    simpa only [s, s₁, bank, List.length_nil, Nat.zero_add, length_wordBits] using
      loadOperand_runs (src := .reg x) (dst := .work 0) (by simp)
        (by simp [copySafe]) (by simp [copySafe]) s rfl rfl
  have hy : (loadOperand (.reg y) (.work 1)).Runs (7*w+3) s₁ s₂ := by
    have h := loadOperand_runs (src := .reg y) (dst := .work 1) (by simp)
      (by simp [copySafe]) (by simp [copySafe]) s₁ (by rfl) (by rfl)
    change (loadOperand _ _).Runs (0 + 7 * (wordBits (reg y)).length + 3) s₁ s₂ at h
    simpa only [length_wordBits, Nat.zero_add] using h
  let kernel := testRoutine (r := r) (k := k) op
  let flag := op.eval (reg x) (reg y)
  have rows (q : Comparison.State) (hq : (Comparison.code op q).returns = false) :
      kernel.body.standalone (some q) = (Comparison.code op q).rename comparisonPorts some := by
    cases q with
    | scan => rfl
    | done => contradiction
  have scan := (Comparison.word_run op (reg x) (reg y)).lift comparisonPorts
    comparisonPorts_injective some s rows
  have hin : installStacks comparisonPorts s (scanStacks (wordBits (reg x)) (wordBits (reg y)) [] []) =
      s₂ := by
    apply installStacks_frame comparisonPorts_injective
    · intro i
      cases i <;> rfl
    · intro j hj
      exact (Function.update_of_ne (Ne.symm (hj .right)) ..).trans
        (Function.update_of_ne (Ne.symm (hj .left)) ..)
  have hout : installStacks comparisonPorts s (scanStacks [] [] [] []) = s :=
    installStacks_eq comparisonPorts_injective s _ (fun i => by cases i <;> rfl)
  rw [hin, hout] at scan
  have push : StackRuns kernel.body.standalone 1 (some (.done flag)) s none
      (Function.update s (.work 0) [flag]) := .cons (.push rfl) (.nil ..)
  have test : kernel.Runs ((6*w+3)+1) s₂ (Function.update s (.work 0) [flag]) := scan.trans push
  rw [show 20 * w + 10 = (7*w+3 + (7*w+3)) + ((6*w+3)+1) by omega]
  exact FiniteRoutine.Runs.followedBy (FiniteRoutine.Runs.followedBy hx hy) test

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISASemantics
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction dispatch and its typed exits

A local instruction updates the register or private-log bank before reporting
the next program counter. Binary choices and external reads and writes are
returned to the call controller. This separates their charging and bit choices
from the deterministic work of fetching and interpreting the instruction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

variable {v w p r k : ℕ}

theorem callback_action (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    (exitFor i ((jumpTest i c).getD false)).action (post i pub c) = (i.resize w).runLogged pub c := by
  cases i <;> simp [jumpTest, exitFor, Callback.action, post, Instr.resize, Instr.runLogged,
    Instr.run, LogConfig.denote, Instr.nextLog, CallAction.mapState, Config.put, Config.store,
    Comparison.Op.eval] <;> rfl

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.RAMTape.StackOp.rename _root_.OAI.Computability.VPVNP.RAMTape.StackOp.returns _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact runs for private-log comparison and restoration
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

/-- Compare exactly one complete key, saving both bit streams. -/
theorem keyRuns (eq : Bool) (qbits kbits tail : List Bool) (s : Bank)
    (hlen : qbits.length = kbits.length) :
    StackRuns loadCode (4 * qbits.length + 1) (.key eq)
      ({s with q := qbits, ks := kbits ++ tail} : Bank).stacks (.value (eq && (qbits == kbits)))
      ({s with q := [], ks := tail, sq := qbits.reverse ++ s.sq, sk := kbits.reverse ++ s.sk} : Bank).stacks := by
  induction qbits generalizing eq kbits s with
  | nil =>
    have hk : kbits = [] := List.length_eq_zero_iff.mp hlen.symm
    subst kbits
    simp only [List.nil_append, List.reverse_nil, List.length_nil, Nat.mul_zero, Nat.zero_add,
      beq_self_eq_true, Bool.and_true]
    exact .cons (stepPop _ (show loadCode (.key eq) = _ from rfl)) (.nil ..)
  | cons b bs ih =>
    cases kbits with
    | nil => simp at hlen
    | cons d ds =>
      let st : Bank := {s with sq := b :: s.sq, sk := d :: s.sk}
      have rest := ih (eq && (b == d)) ds st (Nat.succ.inj hlen)
      have first :
          StackRuns loadCode (4 * bs.length + 1 + 1 + 1 + 1 + 1) (.key eq)
            ({s with q := b :: bs, ks := d :: (ds ++ tail)} : Bank).stacks
            (.value ((eq && (b == d)) && (bs == ds)))
            ({st with q := [], ks := tail, sq := bs.reverse ++ st.sq, sk := ds.reverse ++ st.sk} : Bank).stacks :=
        .cons (stepPop _ (show loadCode (.key eq) = _ from rfl))
          (.cons (stepPush _ (show loadCode (.saveQ eq b) = _ from rfl))
            (.cons (stepPop _ (show loadCode (.getK eq b) = _ from rfl))
              (.cons (stepPush _ (show loadCode (.saveK (eq && (b == d)) d) = _ from rfl)) rest)))
      simpa [st, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_assoc,
        Bool.and_assoc, List.beq_cons_cons] using first

private theorem pair_src (ph : Rewind) (s : Bank) (x y : List Bool) :
    (ph.pair s x y).stacks ph.src = x := by cases ph <;> rfl

private theorem pair_dst (ph : Rewind) (s : Bank) (x y : List Bool) :
    (ph.pair s x y).stacks ph.dst = y := by cases ph <;> rfl

private theorem set_src (ph : Rewind) (s : Bank) (x y z : List Bool) :
    (ph.pair s x y).set ph.src z = ph.pair s z y := by cases ph <;> rfl

private theorem set_dst (ph : Rewind) (s : Bank) (x y z : List Bool) :
    (ph.pair s x y).set ph.dst z = ph.pair s x z := by cases ph <;> rfl

private theorem rewindPair (ph : Rewind) (s : Bank) (x y : List Bool) :
    StackRuns loadCode (2 * x.length + 1) (.rewind ph) (ph.pair s x y).stacks
      ph.next (ph.pair s [] (x.reverse ++ y)).stacks := by
  induction x generalizing y with
  | nil =>
    have h := stepPop (ph.pair s [] y) (show loadCode (.rewind ph) = _ from rfl)
    rw [pair_src, set_src] at h
    exact .cons h (.nil ..)
  | cons b bs ih =>
    have h := stepPop (ph.pair s (b :: bs) y) (show loadCode (.rewind ph) = _ from rfl)
    rw [pair_src, set_src] at h
    have hp := stepPush (ph.pair s bs y) (show loadCode (.put ph b) = _ from rfl)
    rw [pair_dst, set_dst] at hp
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, Nat.mul_succ, Nat.add_assoc] using StackRuns.cons h (.cons hp (ih (b :: y)))

/-- Consume a saved stream and prepend its reverse to the corresponding live stream. -/
theorem rewindRuns (ph : Rewind) (s : Bank) :
    StackRuns loadCode (2 * (s.stacks ph.src).length + 1) (.rewind ph) s.stacks
      ph.next ((s.set ph.src []).set ph.dst ((s.stacks ph.src).reverse ++ s.stacks ph.dst)).stacks := by
  have h := rewindPair ph s (s.stacks ph.src) (s.stacks ph.dst)
  have he : ph.pair s (s.stacks ph.src) (s.stacks ph.dst) = s := by cases ph <;> rfl
  rwa [he] at h

/-- Produce one zero bit per address bit on an unsuccessful search. -/
theorem zeroRuns (bits : List Bool) (s : Bank) :
    StackRuns loadCode (3 * bits.length + 1) .zero ({s with q := bits} : Bank).stacks
      (.rewind .query)
      ({s with q := [], sq := bits.reverse ++ s.sq, so := List.replicate bits.length false ++ s.so} : Bank).stacks := by
  induction bits generalizing s with
  | nil =>
    exact .cons (stepPop _ (show loadCode .zero = _ from rfl)) (.nil ..)
  | cons b bs ih =>
    let st : Bank := {s with sq := b :: s.sq, so := false :: s.so}
    have h : StackRuns loadCode (3 * bs.length + 1 + 1 + 1 + 1) .zero
        ({s with q := b :: bs} : Bank).stacks (.rewind .query)
        ({st with q := [], sq := bs.reverse ++ st.sq, so := List.replicate bs.length false ++ st.so} : Bank).stacks :=
      .cons (stepPop _ (show loadCode .zero = _ from rfl))
        (.cons (stepPush _ (show loadCode (.saveZeroQ b) = _ from rfl))
          (.cons (stepPush _ (show loadCode .emitZero = _ from rfl)) (ih st)))
    have rep : List.replicate bs.length false ++ false :: s.so =
        List.replicate (bs.length + 1) false ++ s.so := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    simpa only [st, rep, List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, Nat.mul_succ, Nat.add_assoc] using h

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogRestore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rewinding the private write log

A load returns the visited key bits, value bits, and occupancy markers to
three independent streams. The final pass transfers the saved result onto
the output stack. Each stream requires one empty test and two steps per bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

/-- The four final rewind passes restore the log and deliver the read result. -/
theorem restoreRuns (s : Bank) :
    StackRuns loadCode (2 * (s.sk.length + s.sv.length + s.sm.length + s.so.length) + 4)
      (.rewind .keys) s.stacks .done ({s with
        ks := s.sk.reverse ++ s.ks, vs := s.sv.reverse ++ s.vs,
        marks := s.sm.reverse ++ s.marks, o := s.so.reverse ++ s.o,
        sk := [], sv := [], sm := [], so := []} : Bank).stacks := by
  let k : Bank := {s with ks := s.sk.reverse ++ s.ks, sk := []}
  let v : Bank := {k with vs := s.sv.reverse ++ s.vs, sv := []}
  let m : Bank := {v with marks := s.sm.reverse ++ s.marks, sm := []}
  have run := (((rewindRuns .keys s).trans (rewindRuns .values k)).trans
    (rewindRuns .marks v)).trans (rewindRuns .result m)
  convert run using 1 <;> first | rfl | (dsimp [Rewind.src, Bank.stacks, k, v, m]; omega)

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogValues
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.RAMTape.StackOp.rename _root_.OAI.Computability.VPVNP.RAMTape.StackOp.returns _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning a value during an addressed load

Each saved query bit controls one iteration of the value scan. The loop
restores the query while saving the value for the later log rewind. On a
match, it also saves the result for delivery in its original bit order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

/-- The matched branch uses five instructions per bit. A miss omits the
push to the result stack and uses four. The final empty test selects the
next record on a miss and starts the log rewind on a match. -/
theorem valueRuns (hit : Bool) (qbits vbits tail : List Bool) (s : Bank)
    (len : qbits.length = vbits.length) :
    StackRuns loadCode ((if hit then 5 else 4) * qbits.length + 1) (.value hit)
      ({s with sq := qbits, vs := vbits ++ tail} : Bank).stacks
      (if hit then .rewind .keys else .record)
      ({s with
          sq := [], vs := tail, q := qbits.reverse ++ s.q, sv := vbits.reverse ++ s.sv,
          so := if hit then vbits.reverse ++ s.so else s.so} : Bank).stacks := by
  induction qbits generalizing s vbits with
  | nil =>
    have hv : vbits = [] := List.length_eq_zero_iff.mp len.symm
    subst vbits
    cases hit <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_nil, Nat.mul_zero,
      Nat.zero_add, List.reverse_nil, List.nil_append] <;> (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_) <;> exact .nil ..
  | cons b qs ih =>
    cases vbits with
    | nil => simp at len
    | cons v vs =>
      have hlen : qs.length = vs.length := by simpa using len
      cases hit
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.mul_succ]
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        simpa [Bank.set, Bank.stacks, List.append_assoc] using
          ih vs {s with q := b :: s.q, sv := v :: s.sv} hlen
      · simp only [↓reduceIte, List.length_cons, Nat.mul_succ]
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
        simpa [Bank.set, Bank.stacks, List.append_assoc] using
          ih vs {s with q := b :: s.q, sv := v :: s.sv, so := v :: s.so} hlen

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogLoad
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.RAMTape.StackOp.rename _root_.OAI.Computability.VPVNP.RAMTape.StackOp.returns _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Private log lookup on a fixed finite bit-stack machine

The scan compares each full address against the query, starting at the newest
write. The first hit supplies the output. Exhaustion supplies a width-matched
zero. Rewinding the consumed prefixes restores every occupied entry.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

theorem scanSplit_append (a : Word w) (log : WriteLog w) :
    (scanSplit a log).1 ++ (scanSplit a log).2 = log := by
  induction log with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨k, v⟩ := e
    by_cases h : a = k <;> simp [scanSplit, h, ih]

private theorem bit_comparison (a k : Word w) :
    (wordBits a == wordBits k) = decide (a = k) := by
  by_cases h : a = k
  · simp [h]
  · have hn : wordBits a ≠ wordBits k := fun eq => h ((RAMSerialization.wordBits w).injective
      (List.ofFn_injective eq))
    simp [h, hn]

private theorem zero_bits : wordBits (0 : Word w) = List.replicate w false := by
  rw [wordBits, ← List.ofFn_const]
  exact congrArg List.ofFn (funext RAMSerialization.wordBits_zero)

/-- One occupancy pop and push, one width-driven comparison, and one value scan. -/
private theorem entryRun (a k v : Word w) (tail : WriteLog w) (s : Bank) :
    StackRuns loadCode (if a = k then 9 * w + 4 else 8 * w + 4)
      .record (start a ((k,v) :: tail) s).stacks
      (if a = k then .rewind .keys else .record) (afterEntry a k v tail s).stacks := by
  let st : Bank := {start a tail s with sm := true :: s.sm, vs := wordBits v ++ values tail}
  have key := keyRuns true (wordBits a) (wordBits k) (keys tail) st (by simp)
  simp only [length_wordBits, Bool.true_and, bit_comparison, st, start, List.append_nil] at key
  let mid : Bank := {st with q := [], ks := keys tail, sk := (wordBits k).reverse ++ s.sk}
  have val := valueRuns (decide (a = k)) (wordBits a).reverse (wordBits v) (values tail) mid (by simp)
  simp only [List.length_reverse, length_wordBits, List.reverse_reverse, mid, st, start, List.append_nil,
    decide_eq_true_eq] at val
  have pair := key.trans val
  have full : StackRuns loadCode ((4 * w + 1 + ((if a = k then 5 else 4) * w + 1)) + 1 + 1)
      .record (start a ((k,v) :: tail) s).stacks
      (if a = k then .rewind .keys else .record) (afterEntry a k v tail s).stacks :=
    .cons (stepPop _ (show loadCode .record = _ from rfl))
      (.cons (stepPush _ (show loadCode .saveMark = _ from rfl)) pair)
  convert full using 1
  all_goals try with_reducible_and_instances rfl
  split <;> omega

private theorem seekRun (a : Word w) (log : WriteLog w) (s : Bank) :
    StackRuns loadCode (seekCost a log) .record (start a log s).stacks
      (.rewind .keys) (finish a log s).stacks := by
  induction log generalizing s with
  | nil =>
    let st := start a [] s
    have z := zeroRuns (wordBits a) st
    simp only [st, start, length_wordBits, List.append_nil] at z
    let mid : Bank := {st with q := [], sq := (wordBits a).reverse, so := List.replicate w false}
    have restore := rewindRuns .query mid
    change StackRuns loadCode (2 * (wordBits a).reverse.length + 1) (.rewind .query) mid.stacks
      (.rewind .keys) ({mid with sq := [], q := (wordBits a).reverse.reverse ++ []} : Bank).stacks at restore
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, length_wordBits] at restore
    have run : StackRuns loadCode ((3 * w + 1 + (2 * w + 1)) + 1) .record st.stacks
        (.rewind .keys) ({mid with sq := [], q := wordBits a} : Bank).stacks :=
      .cons (stepPop _ (show loadCode .record = _ from rfl)) (z.trans restore)
    rw [show 3 * w + 1 + (2 * w + 1) + 1 = 5 * w + 3 by omega] at run
    simpa [st, mid, start, finish, scanSplit, keys, values, zero_bits, seekCost] using run
  | cons e tail ih =>
    obtain ⟨k,v⟩ := e
    have one := entryRun a k v tail s
    by_cases hit : a = k
    · simp only [hit, ↓reduceIte] at one
      simpa [hit, finish, scanSplit, seekCost, afterEntry, start, advanced, keys, values,
        WriteLog.memory_cons] using one
    · simp only [hit, ↓reduceIte, afterEntry] at one
      have run := one.trans (ih (advanced s k v))
      simp only [finish, scanSplit, hit, ↓reduceIte, WriteLog.memory_cons,
        Function.update_of_ne hit, keys, values, List.flatMap_cons, List.reverse_append,
        List.append_assoc, advanced, List.length_cons, List.replicate_succ', List.singleton_append,
        seekCost] at run ⊢
      exact run

private theorem length_keys (log : WriteLog w) : (keys log).length = log.length * w := by
  induction log with
  | nil => simp [keys]
  | cons e log ih => simp [keys, List.length_flatMap, Nat.succ_mul] at ih ⊢; omega

private theorem length_values (log : WriteLog w) : (values log).length = log.length * w := by
  induction log with
  | nil => simp [values]
  | cons e log ih => simp [values, List.length_flatMap, Nat.succ_mul] at ih ⊢; omega

/-- A lookup preserves the query and the full log, clears its work stacks,
and prepends the encoded result to the output port. -/
theorem load_run (a : Word w) (out : List Bool) (log : WriteLog w) :
    StackRuns loadCode (loadCost a log) .record (bank a out log).stacks
      .done (bank a (wordBits (WriteLog.memory log a) ++ out) log).stacks := by
  let s := bank a out log
  have seek := seekRun a log s
  have restore := restoreRuns (finish a log s)
  have hkeys := congrArg keys (scanSplit_append a log)
  have hvalues := congrArg values (scanSplit_append a log)
  have hlen := congrArg List.length (scanSplit_append a log)
  simp only [keys, List.flatMap_append] at hkeys
  simp only [values, List.flatMap_append] at hvalues
  simp only [List.length_append] at hlen
  have run := seek.trans restore
  simp only [s, bank, start, finish, loadCost, List.append_nil, List.length_reverse,
    List.length_replicate, length_wordBits, length_keys, length_values, List.reverse_reverse,
    List.reverse_replicate, ← List.replicate_add, hlen] at run ⊢
  simpa only [keys, values, hkeys, hvalues] using run

private theorem seekCost_le (a : Word w) (log : WriteLog w) :
    seekCost a log ≤ (9 * w + 4) * log.length + (5 * w + 3) := by
  induction log with
  | nil => simp [seekCost]
  | cons e log ih =>
    obtain ⟨k,v⟩ := e
    by_cases hit : a = k <;> simp [hit, seekCost, Nat.mul_succ] <;> omega

/-- The time bound is linear in the length of the encoded log. -/
theorem loadCost_le (a : Word w) (log : WriteLog w) :
    loadCost a log ≤ (13 * w + 6) * log.length + (7 * w + 7) := by
  have hs := seekCost_le a log
  have he := congrArg List.length (scanSplit_append a log)
  simp only [List.length_append] at he
  have hn : (scanSplit a log).1.length ≤ log.length := by omega
  have hw := Nat.mul_le_mul_right w hn
  dsimp [loadCost]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm w log.length] at hs ⊢
  omega

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogStore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.RAMTape.StackOp.rename _root_.OAI.Computability.VPVNP.RAMTape.StackOp.returns _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prepending a private RAM write

The forward pass transfers the address and value to two scratch stacks. The
return pass restores the input words and pushes a copy of each bit onto the
corresponding log stream, low bit first in the completed log. A final marker
records the entry, including when both words have width zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

private theorem save_run (s : Bank) (q o sk sv : List Bool) (hlen : o.length = q.length) :
    StoreRun (4 * q.length + 1) .readKey {s with q, o, sk, sv}
      .restore {s with q := [], o := [], sk := q.reverse ++ sk, sv := o.reverse ++ sv} := by
  induction q generalizing o sk sv with
  | nil =>
    obtain rfl : o = [] := List.length_eq_zero_iff.mp hlen
    (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
    exact .nil ..
  | cons k q ih =>
    cases o with
    | nil => simp at hlen
    | cons v o =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      exact ih o (k :: sk) (v :: sv) (Nat.succ.inj hlen)

private theorem restore_run (s : Bank) (sk sv q o ks vs : List Bool) (hlen : sv.length = sk.length) :
    StoreRun (6 * sk.length + 2) .restore {s with q, o, sk, sv, ks, vs}
      .done {s with
        q := sk.reverse ++ q, o := sv.reverse ++ o, ks := sk.reverse ++ ks,
        vs := sv.reverse ++ vs, marks := true :: s.marks, sk := [], sv := []} := by
  induction sk generalizing sv q o ks vs with
  | nil =>
    obtain rfl : sv = [] := List.length_eq_zero_iff.mp hlen
    (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
    (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
    exact .nil ..
  | cons k sk ih =>
    cases sv with
    | nil => simp at hlen
    | cons v sv =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      (first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)
      exact ih sv (k :: q) (v :: o) (k :: ks) (v :: vs) (Nat.succ.inj hlen)

/-- A private store preserves the source words and realizes exactly one cons
of the native newest-first `WriteLog`, in a number of steps independent of
its previous length and of the numerical address. -/
theorem store_run {w : ℕ} (a v : Word w) (log : WriteLog w) :
    StackRuns storeCode (10 * w + 3) .readKey (bank a (wordBits v) log).stacks
      .done (bank a (wordBits v) ((a, v) :: log)).stacks := by
  let s := bank a (wordBits v) log
  have hf := save_run s (wordBits a) (wordBits v) [] [] (by simp)
  have hr := restore_run s (wordBits a).reverse (wordBits v).reverse [] [] (keys log) (values log) (by simp)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, length_wordBits] at hf hr
  have run := hf.trans hr
  rw [show (4 * w + 1) + (6 * w + 2) = 10 * w + 3 by omega] at run
  simpa only [s, bank, keys, values, List.flatMap_cons, List.length_cons, List.replicate_succ] using run

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePrivateISABank
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Staging registers on the private-log ports

The private load and store routines share two staging words. All remaining
architectural ports retain their values while the log kernel is running.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

theorem stagedBank_update_query (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out x : List Bool) :
    Function.update (stagedBank pub s reg log query out) (.logPort .query) x =
      stagedBank pub s reg log x out := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_out (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out x : List Bool) :
    Function.update (stagedBank pub s reg log query out) (.logPort .out) x =
      stagedBank pub s reg log query x := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_reg (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out : List Bool) (i : Fin r) (v : Word w) :
    Function.update (stagedBank pub s reg log query out) (.reg i) (wordBits v) =
      stagedBank pub s (Function.update reg i v) log query out := by
  funext j
  cases j with
  | reg j => by_cases h : j = i <;> simp [stagedBank, bank, h]
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem logPort_injective : Function.Injective (@Port.logPort r k) := fun _ _ => Port.logPort.inj

/-- Installing the ten streams of a native log routine replaces precisely
the staged query, output, and log. The ambient registers are preserved. -/
theorem install_logBank (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (baseLog : WriteLog w) (a : Word w) (out : List Bool) (log : WriteLog w) :
    installStacks Port.logPort (bank pub s reg baseLog) (AddressLog.bank a out log).stacks =
      stagedBank pub s reg log (wordBits a) out := by
  funext j
  cases j with
  | logPort j =>
    rw [installStacks_at logPort_injective]
    cases j <;> rfl
  | reg | pub | persistent | work =>
    rw [installStacks_outside _ _ (by simp)]
    rfl

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePrivateISAKernels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Private load and store kernels in the RAM instruction bank

The log's ten native ports are installed in the architectural bank. A normal
completion returns directly to the caller with the two operand ports staged.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

theorem logLoad_run (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w) (log : WriteLog w)
    (a : Word w) :
    logLoad.Runs (AddressLog.loadCost a log) (stagedBank pub s reg log (wordBits a) [])
      (stagedBank pub s reg log (wordBits a) (wordBits (WriteLog.memory log a))) := by
  have run := FiniteRoutine.runs_ofStackCode logPort_injective
    (normal := fun q : AddressLog.State => decide (q = .done)) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl) (bank pub s reg log)
    (AddressLog.load_run a [] log)
  simpa only [logLoad, install_logBank, List.append_nil] using run

theorem logStore_run (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w) (log : WriteLog w)
    (a v : Word w) :
    logStore.Runs (10 * w + 3) (stagedBank pub s reg log (wordBits a) (wordBits v))
      (stagedBank pub s reg ((a, v) :: log) (wordBits a) (wordBits v)) := by
  have run := FiniteRoutine.runs_ofStackCode logPort_injective
    (normal := fun q : AddressLog.StoreState => decide (q = .done)) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl) (bank pub s reg log)
    (AddressLog.store_run a v log)
  simpa only [logStore, install_logBank] using run

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePrivateISALoad
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lowering the private-load opcode to finite stack control

The first copy stages the complete address before the destination register is
overwritten. This also implements loads whose address and destination are the
same register. The write log is restored by its kernel and the two staging
ports are emptied before returning to the instruction dispatcher.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

theorem loadPrivate_run (dst addr : Fin r) (pub : Fin k → Word w) (s : Word w)
    (reg : Fin r → Word w) (log : WriteLog w) :
    (loadPrivate dst addr).Runs (17*w + 8 + AddressLog.loadCost (reg addr) log)
      (bank pub s reg log) (bank pub s (Function.update reg dst (WriteLog.memory log (reg addr))) log) := by
  let a := reg addr
  let v := WriteLog.memory log a
  let reg' := Function.update reg dst v
  let stage := stagedBank pub s reg log
  let post := stagedBank pub s reg' log
  have address : (loadOperand (.reg addr) (.logPort .query)).Runs (7*w+3)
      (stage [] []) (stage (wordBits a) []) := by
    have h := loadOperand_runs (src := .reg addr) (dst := .logPort .query)
      (by simp) (by simp [copySafe]) (by simp [copySafe]) (stage [] []) rfl rfl
    change (loadOperand _ _).Runs (0 + 7*(wordBits a).length + 3) _
      (Function.update (stagedBank pub s reg log [] []) (.logPort .query) (wordBits a)) at h
    simpa only [Nat.zero_add, length_wordBits, stagedBank_update_query] using h
  have readValue : logLoad.Runs (AddressLog.loadCost a log) (stage (wordBits a) [])
      (stage (wordBits a) (wordBits v)) := logLoad_run pub s reg log a
  have writeReg : (loadOperand (.logPort .out) (.reg dst)).Runs (8*w+3)
      (stage (wordBits a) (wordBits v)) (post (wordBits a) (wordBits v)) := by
    have h := loadOperand_runs (src := .logPort .out) (dst := .reg dst)
      (by simp) (by simp [copySafe]) (by simp [copySafe]) (stage (wordBits a) (wordBits v)) rfl rfl
    change (loadOperand _ _).Runs ((wordBits (reg dst)).length + 7*(wordBits v).length + 3) _
      (Function.update (stagedBank pub s reg log (wordBits a) (wordBits v)) (.reg dst) (wordBits v)) at h
    rw [stagedBank_update_reg, length_wordBits, length_wordBits] at h
    exact (show w + 7*w + 3 = 8*w + 3 by omega) ▸ h
  have clearAddress : (clearPort (.logPort .query)).Runs (w+1)
      (post (wordBits a) (wordBits v)) (post [] (wordBits v)) := by
    have h := clearPort_runs (.logPort .query) (post (wordBits a) (wordBits v))
    change (clearPort _).Runs ((wordBits a).length + 1) _
      (Function.update (stagedBank pub s reg' log (wordBits a) (wordBits v)) (.logPort .query) []) at h
    simpa only [length_wordBits, stagedBank_update_query] using h
  have clearValue : (clearPort (.logPort .out)).Runs (w+1) (post [] (wordBits v)) (post [] []) := by
    have h := clearPort_runs (.logPort .out) (post [] (wordBits v))
    change (clearPort _).Runs ((wordBits v).length + 1) _
      (Function.update (stagedBank pub s reg' log [] (wordBits v)) (.logPort .out) []) at h
    simpa only [length_wordBits, stagedBank_update_out] using h
  have h := ((address.followedBy readValue).followedBy writeReg).followedBy (clearAddress.followedBy clearValue)
  rw [show (7*w+3+AddressLog.loadCost a log+(8*w+3))+(w+1+(w+1)) =
    17*w+8+AddressLog.loadCost a log by omega] at h
  simpa only [loadPrivate, stage, post, reg', a, v, stagedBank_empty] using h

/-- Uniform bound in the width and number of writes. No step loops over the
numeric value of the address. -/
theorem loadPrivate_cost_le (a : Word w) (log : WriteLog w) :
    17*w + 8 + AddressLog.loadCost a log ≤ (13*w+6)*log.length + 24*w + 15 := by
  have h := AddressLog.loadCost_le a log
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePrivateISAStore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A private store on the architectural stack bank

The instruction copies the address and the value from the architectural
registers, prepends their bits to the private log, and clears the two staging
ports. Since each operand copy restores its source, one register may supply
both operands.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- The newest write extends the private log and the instruction returns
with an empty workspace. The instruction count is independent of the old
log length and of the address stored in the register. -/
theorem storePrivate_run (addr src : Fin r) (pub : Fin k → Word w) (persistent : Word w)
    (reg : Fin r → Word w) (log : WriteLog w) :
    (storePrivate (k := k) addr src).Runs (26 * w + 11)
      (bank pub persistent reg log)
      (bank pub persistent reg ((reg addr, reg src) :: log)) := by
  let a := reg addr
  let v := reg src
  let after := (a, v) :: log
  let staged := stagedBank pub persistent reg
  have h₁ := loadOperand_runs (src := Port.reg addr) (dst := .logPort .query)
    (by simp) (by simp [copySafe]) (by simp [copySafe]) (staged log [] []) rfl rfl
  change (loadOperand _ _).Runs (0 + 7 * (wordBits a).length + 3) (staged log [] [])
    (Function.update (staged log [] []) (.logPort .query) (wordBits a)) at h₁
  simp only [staged, stagedBank_update_query, Nat.zero_add, length_wordBits] at h₁
  have h₂ := loadOperand_runs (src := Port.reg src) (dst := .logPort .out)
    (by simp) (by simp [copySafe]) (by simp [copySafe]) (staged log (wordBits a) []) rfl rfl
  change (loadOperand _ _).Runs (0 + 7 * (wordBits v).length + 3) (staged log (wordBits a) [])
    (Function.update (staged log (wordBits a) []) (.logPort .out) (wordBits v)) at h₂
  simp only [staged, stagedBank_update_out, Nat.zero_add, length_wordBits] at h₂
  have h₃ := logStore_run pub persistent reg log a v
  have h₄ := clearPort_runs (Port.logPort .query) (staged after (wordBits a) (wordBits v))
  change (clearPort _).Runs ((wordBits a).length + 1) _
    (Function.update (staged after (wordBits a) (wordBits v)) (.logPort .query) []) at h₄
  simp only [staged, stagedBank_update_query, length_wordBits] at h₄
  have h₅ := clearPort_runs (Port.logPort .out) (staged after [] (wordBits v))
  change (clearPort _).Runs ((wordBits v).length + 1) _
    (Function.update (staged after [] (wordBits v)) (.logPort .out) []) at h₅
  simp only [staged, stagedBank_update_out, length_wordBits] at h₅
  have run := h₁.followedBy (h₂.followedBy (h₃.followedBy (h₄.followedBy h₅)))
  rw [show 7 * w + 3 + (7 * w + 3 + (10 * w + 3 + (w + 1 + (w + 1)))) = 26 * w + 11 by omega] at run
  simpa only [stagedBank_empty, storePrivate] using run

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordISA
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite stack routines for every binary word instruction

Every routine uses two distinct operand ports and an explicit result port.
Other local stacks start empty. At a successful return every local stack
contains at most one word's worth of bits, so the caller can reclaim all
scratch space in linear time. The port embeddings leave four of sixteen
workspace slots available for operand staging.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

theorem Kernel.accepts_iff {op : BinaryOp} (k : Kernel op) (q : k.Q) :
    k.accepts q = true ↔ k.code q = .halt true := by
  cases h : k.code q with
  | halt b => cases b <;> simp [Kernel.accepts, h]
  | push | pop | goto | choose => simp [Kernel.accepts, h]

theorem wordKernel_entry (op : BinaryOp) :
    (wordKernel op).accepts (wordKernel op).entry = false := by cases op <;> rfl

end TapeWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordISAClear
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clearing a finite set of work stacks

An opcode may retain intermediate words at its return boundary. The caller
clears those stacks before the next instruction, using one pop per bit and
one empty-stack test per selected stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

variable {r k : ℕ}

theorem clearList_runs (ks : List (Port r k)) (s : Stacks (Port r k)) (bound : ℕ)
    (h : ∀ i ∈ ks, (s i).length ≤ bound) :
    ∃ n ≤ ks.length * (bound + 1) + 1, (clearList ks).Runs n s (cleared ks s) := by
  induction ks generalizing s with
  | nil =>
    have he : cleared [] s = s := by funext i; simp [cleared]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    obtain ⟨t, ht, run⟩ := ih (Function.update s k []) (by
      intro i hi
      by_cases he : i = k
      · simp [he]
      · simpa [Function.update_of_ne he] using h i (List.mem_cons_of_mem _ hi))
    have he : cleared ks (Function.update s k []) = cleared (k :: ks) s := by
      funext i
      by_cases hk : i = k <;> by_cases hi : i ∈ ks <;> simp [cleared, hk, hi]
    rw [he] at run
    refine ⟨(s k).length + 1 + t, ?_, (clearPort_runs k s).followedBy run⟩
    have hh := h k (by simp)
    simp only [List.length_cons, Nat.succ_mul]
    omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordISAStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register-level execution of the binary word instructions

The dispatcher stages both operands in separate stacks before executing the
arithmetic kernel. This supports every alias among the two input registers and
the destination. The result is written back, and the finite bank of temporary
stacks is cleared before the instruction returns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ} {op : BinaryOp}

private theorem kernelPort_inj (routine : Kernel op) :
    Function.Injective (kernelPort (r := r) (k := k) routine) := by
  intro i j h
  apply routine.index_injective
  exact Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) (Port.work.inj h))

private theorem kernel_safe (routine : Kernel op) (i : routine.K) :
    copySafe (kernelPort (r := r) (k := k) routine i) := by
  have h := (routine.index i).isLt
  constructor <;> intro he <;> apply Port.work.inj at he <;>
    apply congrArg Fin.val at he <;> change (routine.index i).val = _ at he <;> omega

private theorem reg_safe (i : Fin r) : copySafe (Port.reg i : Port r k) := by simp [copySafe]

private theorem install_operands (routine : Kernel op) (s : Stacks (Port r k)) (x y : List Bool)
    (h : ∀ i, s (.work i) = []) :
    installStacks (kernelPort routine) s (operandStacks routine.lhs routine.rhs x y) =
      Function.update (Function.update s (kernelPort routine routine.lhs) x)
        (kernelPort routine routine.rhs) y := by
  let p : routine.K → Port r k := kernelPort routine
  have hi : Function.Injective p := kernelPort_inj routine
  change installStacks p s _ = Function.update (Function.update s (p routine.lhs) x) (p routine.rhs) y
  funext j
  by_cases hm : ∃ i, p i = j
  · obtain ⟨i, rfl⟩ := hm
    rw [installStacks_at hi]
    have hpi : s (p i) = [] := h _
    by_cases he : i = routine.lhs
    · subst i
      simp [operandStacks, Function.update_of_ne (hi.ne routine.lhs_ne_rhs)]
    · by_cases hf : i = routine.rhs
      · subst i
        simp [operandStacks, he]
      · simp [operandStacks, he, hf, Function.update_of_ne (hi.ne he), Function.update_of_ne (hi.ne hf), hpi]
  · have hl : j ≠ p routine.lhs := fun he => hm ⟨_, he.symm⟩
    have hr : j ≠ p routine.rhs := fun he => hm ⟨_, he.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp hm), Function.update_of_ne hr, Function.update_of_ne hl]

private theorem clear_result (routine : Kernel op) (final : Stacks routine.K)
    (s : Stacks (Port r k)) (hwork : ∀ i, s (.work i) = []) (dst : Fin r) (value : List Bool) :
    cleared (workPorts r k) (Function.update (installStacks (kernelPort routine) s final) (.reg dst) value) =
      Function.update s (.reg dst) value := by
  funext j
  by_cases hm : j ∈ workPorts r k
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    simp [cleared, hm, hwork]
  · simp only [cleared, hm, ↓reduceIte]
    by_cases he : j = .reg dst
    · subst j
      simp
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact installStacks_outside _ _ fun i eq => hm (List.mem_ofFn.mpr ⟨_, eq⟩)

/-- Every binary opcode restores the architectural bank with exactly its
destination register updated. The bound covers staging, arithmetic, writeback
and cleanup of all sixteen work stacks, even for division by zero. -/
theorem binary_runs (op : BinaryOp) (dst lhs rhs : Fin r) (pub : Fin k → Word w)
    (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 100 * (w + 1)^2, (binary op dst lhs rhs).Runs t (bank pub persistent reg log)
      (bank pub persistent (Function.update reg dst (op.eval (reg lhs) (reg rhs))) log) := by
  let routine := wordKernel op
  let p : routine.K → Port r k := kernelPort routine
  have hi : Function.Injective p := kernelPort_inj routine
  have safe : ∀ i, copySafe (p i) := kernel_safe routine
  let s := bank pub persistent reg log
  let a := reg lhs
  let b := reg rhs
  let s₁ := Function.update s (p routine.lhs) (wordBits a)
  let s₂ := Function.update s₁ (p routine.rhs) (wordBits b)
  have h1 : (loadOperand (.reg lhs) (p routine.lhs)).Runs (7*w+3) s s₁ := by
    simpa [s, s₁, p, kernelPort, bank, a] using loadOperand_runs (src := .reg lhs) (dst := p routine.lhs)
      (by simp [p, kernelPort]) (reg_safe _) (safe _) s rfl rfl
  have h₁ : p routine.rhs ≠ p routine.lhs := hi.ne routine.lhs_ne_rhs.symm
  have s14 : s₁ (.work 14) = [] := Function.update_of_ne (safe _).1.symm ..
  have s15 : s₁ (.work 15) = [] := Function.update_of_ne (safe _).2.symm ..
  have h2 : (loadOperand (.reg rhs) (p routine.rhs)).Runs (7*w+3) s₁ s₂ := by
    have hs : s₁ (.reg rhs) = wordBits b := Function.update_of_ne (by simp [p, kernelPort]) ..
    have hd : s₁ (p routine.rhs) = [] := Function.update_of_ne h₁ ..
    simpa only [hs, hd, List.length_nil, Nat.zero_add, length_wordBits] using
      loadOperand_runs (src := .reg rhs) (dst := p routine.rhs) (by simp [p, kernelPort])
        (reg_safe _) (safe _) s₁ s14 s15
  obtain ⟨n, q, final, hn, run, hexit, hout, hbound⟩ := routine.run a b
  let s₃ := installStacks p s final
  have h3 : (arithmeticKernel op).Runs n s₂ s₃ := by
    have hr := FiniteRoutine.runs_ofStackCode hi (normal := routine.accepts) (wordKernel_entry op)
      ((routine.accepts_iff _).mpr hexit) (fun u hu => by rw [(routine.accepts_iff _).mp hu]; rfl) s run
    rw [install_operands routine s _ _ (fun _ => rfl)] at hr
    exact hr
  have hread : s₃ (p routine.out) = wordBits (op.eval a b) :=
    (installStacks_at hi s final _).trans hout
  have hdst : s₃ (.reg dst) = wordBits (reg dst) :=
    installStacks_outside _ _ (by simp [p, kernelPort])
  have h14 : s₃ (.work 14) = [] := installStacks_outside _ _ (fun i => (safe i).1)
  have h15 : s₃ (.work 15) = [] := installStacks_outside _ _ (fun i => (safe i).2)
  let s₄ := Function.update s₃ (.reg dst) (wordBits (op.eval a b))
  have h4 : (loadOperand (p routine.out) (.reg dst)).Runs (8*w+3) s₃ s₄ := by
    have hr := loadOperand_runs (src := p routine.out) (dst := .reg dst) (by simp [p, kernelPort])
      (safe _) (reg_safe _) s₃ h14 h15
    rw [hread, hdst, length_wordBits, length_wordBits] at hr
    convert hr using 1
    all_goals try with_reducible_and_instances rfl
    omega
  have hspace (j : Port r k) (hj : j ∈ workPorts r k) : (s₄ j).length ≤ w := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    change ((Function.update s₃ (.reg dst) _) (.work i)).length ≤ w
    rw [Function.update_of_ne (by simp)]
    by_cases hm : ∃ u, p u = .work i
    · obtain ⟨u, he⟩ := hm
      rw [← he, show s₃ (p u) = final u from installStacks_at hi ..]
      exact hbound u
    · rw [show s₃ (.work i) = s (.work i) from installStacks_outside _ _ (not_exists.mp hm)]
      exact Nat.zero_le _
  obtain ⟨m, hm, h5⟩ := clearList_runs (workPorts r k) s₄ w hspace
  have htarget : cleared (workPorts r k) s₄ =
      bank pub persistent (Function.update reg dst (op.eval a b)) log :=
    (clear_result routine final s (fun _ => rfl) dst _).trans (bank_updateReg ..)
  rw [htarget] at h5
  have result := (((h1.followedBy h2).followedBy h3).followedBy h4).followedBy h5
  refine ⟨_, ?_, result⟩
  simp only [workPorts, List.length_ofFn] at hm
  ring_nf at hn ⊢
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling the deterministic work of every RAM instruction

Each fixed instruction selects one finite stack routine. Register operands are
copied before overwriting a destination. Conditional branches leave one test
bit. Operations handled by the outer call controller return immediately.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

variable {v w p r k : ℕ}

private theorem loadReg_at (pub : Fin k → Word w) (c : LogConfig w p r) (src : Port r k) (dst : Fin r)
    (v : Word w) (hd : src ≠ .reg dst) (hs : copySafe src) (he : configBank pub c src = wordBits v) :
    (loadOperand src (.reg dst)).Runs (8*w + 3) (configBank pub c)
      (bank pub c.persistent (Function.update c.reg dst v) c.writes) := by
  have h := loadOperand_runs hd hs (by simp [copySafe]) (configBank pub c) rfl rfl
  rw [he] at h
  change (loadOperand src (.reg dst)).Runs ((wordBits (c.reg dst)).length + 7*(wordBits v).length+3)
    (configBank pub c) (Function.update (bank pub c.persistent c.reg c.writes) (.reg dst) (wordBits v)) at h
  rw [bank_updateReg, length_wordBits, length_wordBits] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  omega

private theorem basic_bound (w n : ℕ) : 100 * (w + 1)^2 ≤ prepareBound w n :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem linear_bound (w n : ℕ) : 26*w+11 ≤ prepareBound w n :=
  (by nlinarith [Nat.zero_le (w^2)] : 26*w+11 ≤ 100*(w+1)^2).trans (basic_bound ..)

private theorem private_bound (a : Word w) (log : WriteLog w) :
    17*w+8+AddressLog.loadCost a log ≤ prepareBound w log.length := by
  apply (loadPrivate_cost_le a log).trans
  unfold prepareBound
  ring_nf
  omega

theorem prepare_runs (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    ∃ t ≤ prepareBound w c.writes.length, (prepare i).Runs t (configBank pub c) (preparedBank i pub c) := by
  have hlin := linear_bound w c.writes.length
  cases i with
  | constant dst val pc => exact ⟨_, by omega, loadLiteral_run ..⟩
  | publicWord dst j pc => exact ⟨_, by omega, loadReg_at pub c (.pub j) dst (pub j)
      (by simp) (by simp [copySafe]) rfl⟩
  | stateWord dst pc => exact ⟨_, by omega, loadReg_at pub c .persistent dst c.persistent
      (by simp) (by simp [copySafe]) rfl⟩
  | copy dst src pc =>
    by_cases h : src = dst
    · subst src
      refine ⟨1, by omega, ?_⟩
      simpa [prepare, preparedBank, jumpTest, post, configBank, FiniteRoutine.ret, FiniteRoutine.ofRoutine] using
        Routine.runs_ret (configBank pub c)
    · refine ⟨8*w+3, by omega, ?_⟩
      simpa only [prepare, h, ↓reduceIte, preparedBank, jumpTest, post, configBank] using
        loadReg_at pub c (.reg src) dst (c.reg src) (by simpa using h) (by simp [copySafe]) rfl
  | binary op dst x y pc =>
    obtain ⟨t, ht, hr⟩ := binary_runs op dst x y pub c.persistent c.reg c.writes
    exact ⟨t, ht.trans (basic_bound ..), hr⟩
  | loadPrivate dst addr pc => exact ⟨_, private_bound .., loadPrivate_run ..⟩
  | storePrivate addr src pc => exact ⟨_, hlin, storePrivate_run ..⟩
  | jumpEq x y yes no => exact ⟨_, by omega, compareRegs_run .eq x y pub c.persistent c.reg c.writes⟩
  | jumpLt x y yes no => exact ⟨_, by omega, compareRegs_run .lt x y pub c.persistent c.reg c.writes⟩
  | choose | readExternal | writeExternal | returnState | accept | reject =>
    exact ⟨1, by omega, Routine.runs_ret _⟩

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISADispatch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One finite stack control for a fixed RAM instruction table

The control for a template contains entry and exit states for every program
counter and the finite states of its operand routines. Its states and code
are fixed before choosing a word width, public data, or a private execution.
The typed boundary states allow the caller to implement external accesses,
binary choices, the per-instruction clock and return propagation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {v w p r k : ℕ}

private theorem prepare_link (T : Template p r k) (i : Fin p) {t : ℕ} {s out : Stacks (Port r k)}
    (h : (prepare (T.code i)).Runs t s out) :
    StackRuns (code T) t (localState T i (prepare (T.code i)).body.entry) s (finishState T i) out := by
  let routine := prepare (T.code i)
  let labels (q : Option routine.State) : State T := q.elim (finishState T i) (localState T i)
  have hc (q : Option routine.State) (hn : (routine.body.standalone q).returns = false) :
      code T (labels q) = (routine.body.standalone q).rename id labels := by
    cases q with
    | none => contradiction
    | some q => rfl
  have hi (t : Stacks (Port r k)) : installStacks id s t = t := by
    funext j
    exact installStacks_at Function.injective_id s t j
  simpa only [labels, Option.elim_none, Option.elim_some, hi] using
    h.lift id Function.injective_id labels s hc

private theorem finish_step (T : Template p r k) (pc : Fin p) (pub : Fin k → Word w) (c : LogConfig w p r) :
    let i := T.code pc
    StackStep (code T) (finishState T pc) (preparedBank i pub c)
      (callback T (exitFor i ((jumpTest i c).getD false))) (configBank pub (post i pub c)) := by
  dsimp only
  cases h : T.code pc <;> try exact .goto (by simp [code, finishState, h, finishOp, jumpTest])
  all_goals
    let s := configBank pub c
    let b := (jumpTest (T.code pc) c).getD false
    have hs : s (.work 0) = [] := rfl
    have he : code T (finishState T pc) = .pop (.work 0)
        (fun flag => callback T (exitFor (T.code pc) (flag.getD false))) := by
      simp only [code, finishState, h, finishOp]
    have hh := StackStep.pop (s := Function.update s (.work 0) [b]) he
    have hu : Function.update s (.work 0) [] = s := by rw [← hs, Function.update_eq_self]
    simp only [Function.update_self, List.head?_cons, Option.getD_some, List.tail_cons,
      Function.update_idem, hu] at hh
    simpa only [s, b, h, preparedBank, post, jumpTest, Option.getD_some] using hh

/-- The outgoing bank and the typed callback are explicitly determined by the
instruction, independently of how the caller uses either one. -/
theorem dispatch_step (T : Template p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    let i := T.code c.pc
    ∃ steps ≤ prepareBound w c.writes.length + 2,
      StackRuns (code T) steps (entry T c.pc) (configBank pub c)
        (callback T (exitFor i ((jumpTest i c).getD false))) (configBank pub (post i pub c)) := by
  dsimp only
  let i := T.code c.pc
  obtain ⟨t, ht, hprep⟩ := prepare_runs i pub c
  have hb : StackStep (code T) (entry T c.pc) (configBank pub c)
      (localState T c.pc (prepare i).body.entry) (configBank pub c) := .goto rfl
  have he := finish_step T c.pc pub c
  exact ⟨(t+1)+1, by omega, .cons hb ((prepare_link T c.pc hprep).trans (.cons he (.nil ..)))⟩

/-- Every reached instruction follows its fixed template table to a typed exit
and implements exactly one native small step. The pathwise cost includes the
initial transfer and the final callback selection. -/
theorem dispatch_run (T : Template p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    ∃ steps cb postCfg, steps ≤ prepareBound w c.writes.length + 2 ∧
      StackRuns (code T) steps (entry T c.pc) (configBank pub c) (callback T cb) (configBank pub postCfg) ∧
      cb.action postCfg = (T.instantiate w pub).logProgram.step c := by
  obtain ⟨t, ht, hrun⟩ := dispatch_step T pub c
  exact ⟨t, _, _, ht, hrun, callback_action (T.code c.pc) pub c⟩

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_StackInterpreter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time bounded execution of finite bit-stack tables

A unary clock lets the outer tape program call the existing RAM instruction
dispatcher. Halts are absorbing, so the caller may supply a uniform upper bound.
-/

namespace OAI.Computability.MultitapeWeakETH.StackInterpreter

open IntegerMultiplication.Code VPVNP.RAMTape
noncomputable section

variable {Q K X Y : Type}

theorem size_pack [Fintype K] (s : Stacks K) (cap : ℕ) (h : ∀ i, (s i).length ≤ cap) :
    size (pack s) ≤ (2*cap+2)*Fintype.card K+1 := by
  have mass (bs : List Bool) : size bs = 2*bs.length+1 := by
    induction bs <;> simp_all
    omega
  have bound (bs : Bank) (ok : ∀ b ∈ bs, b.length ≤ cap) :
      size bs ≤ (2*cap+2)*bs.length+1 := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have x := ok b List.mem_cons_self
      have y := ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))
      simp only [size_cons,mass,List.length_cons,Nat.mul_add,Nat.mul_one]; omega
  simpa [pack] using bound (pack s) (by simpa [pack] using fun i => h ((ordinal K).symm i))

end
end OAI.Computability.MultitapeWeakETH.StackInterpreter
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DispatchProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform deterministic tape implementation of native instruction dispatch -/

namespace OAI.Computability.MultitapeWeakETH.StackInterpreter

open IntegerMultiplication Code Staff Strip VPVNP RAMTape BurstRAM PrivateRAM
noncomputable section

variable {p r k w : ℕ}

private theorem clock_poly (r k : ℕ) : Poly (fun bank => tally (portClock r k bank)) := by
  let ρ : Regime Bank := ⟨size,send,Dom.base _⟩
  have read (i : ISA.Port r k) : Realizes ρ (fun bank => (get i bank).length) := by
    have e := (Easy.ruler (get_easy i)).poly
    change Poly (fun q : Bank => tally (get i q).length)
    convert e using 1
    all_goals try with_reducible_and_instances rfl
    funext bank
    rw [← ruler_length (get i bank),recover_tally]
  let w := (read .persistent).plus (Realizes.fix 1)
  let h := (read (.logPort .occupied)).plus (Realizes.fix 1)
  have cost := (((Realizes.fix 100).times (w.times w)).times h).plus (Realizes.fix 2)
  change Realizes ρ (portClock r k)
  unfold portClock
  simpa only [ISA.prepareBound,pow_two] using cost

attribute [local irreducible] run ISA.code ISA.entry ISA.resume? portClock

set_option maxHeartbeats 1200000 in
theorem dispatch_poly (T : Template p r k) : Poly (dispatch T) := by
  let enter (pc : Label (Fin p)) : Label (ISA.State T) := ⟨ISA.entry T pc.val⟩
  let leave (q : Label (ISA.State T)) : Label (ISA.Callback p r) := ⟨(ISA.resume? T q.val).getD .reject⟩
  have start : Poly (fun x : Snapshot (Fin p) => (enter x.1,x.2)) :=
    ((Easy.fst.compose (Easy.finite enter)).pair Easy.snd).poly
  exact (((Easy.snd.poly.compose (clock_poly r k)).pair start).compose (run_poly (ISA.code T))).compose
    (((Easy.fst.compose (Easy.finite leave)).pair Easy.snd).poly)

/-- The dispatch result implements the template's true instruction semantics
for every width, public bank, private log, and incoming counter. -/
theorem dispatch_spec (T : Template p r k) (pub : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (c : LogConfig w p r) :
    ∃ cb post, dispatch T (⟨c.pc⟩,pack (ISA.configBank pub c)) = (⟨cb⟩,pack (ISA.configBank pub post)) ∧
      cb.action post = (T.instantiate w pub).logProgram.step c := by
  obtain ⟨j,cb,post,time,hs,spec⟩ := ISA.dispatch_run T pub c
  have clock : portClock r k (pack (ISA.configBank pub c)) = ISA.prepareBound w c.writes.length + 2 := by
    simp [portClock,get_pack,ISA.configBank,ISA.bank,ISA.logStacks]
  have stop := run_at_halt hs (a:=true) (by simp only [ISA.code,ISA.callback]) _ time
  exact ⟨cb,post,by simp only [dispatch,clock,stop,ISA.resume_callback,Option.getD_some],spec⟩

theorem start_poly (T : Template p r k) : Poly (start T) := by
  apply (IntegerMultiplication.Code.Poly.const (Label.mk T.entry)).pair
  apply pack_poly
  intro port
  cases port <;> unfold fresh <;> fun_prop

theorem start_spec (T : Template p r k) (s : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) :
    let pub : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w := fun _ => 0
    let c := (T.instantiate w pub).logProgram.start s
    start T (wordBits s) = (⟨c.pc⟩,pack (ISA.configBank pub c)) := by
  dsimp only [start]
  refine Prod.ext ?_ ?_
  · rfl
  apply congrArg pack
  funext port
  have zero : (wordBits s).map (fun _ => false) = wordBits (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
    simp only [wordBits,List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => (RAMSerialization.wordBits_zero j).symm)
  cases port with
  | reg | pub => exact zero
  | persistent | work => rfl
  | logPort i => cases i <;> rfl

end
end OAI.Computability.MultitapeWeakETH.StackInterpreter
end

section
-- module Solutions.OAIQ684.VPVNP_RAMPrivateLogRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Call simulation and log capacity

The list-backed machine produces the direct machine's exact report, unused
suffix, and all three counters even on rejecting inputs. Along every possible
prefix, including arbitrary read guesses, the log grows by at most one entry
per instruction. Hence the same fixed scan allowance applies on every path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C D : Type*}

namespace PrivateRAM

variable {p r k : ℕ}

theorem Instr.runLogged_writes {i : Instr w p r k} {pub : Fin k → Word w}
    {l next : LogConfig w p r} (hc : (i.runLogged pub l).continuesTo next) :
    next.writes = i.nextLog l := by
  unfold Instr.runLogged at hc
  cases h : i.run pub l.denote <;> rw [h] at hc
  case localStep | write => cases hc; rfl
  case branch | read => obtain ⟨_, rfl⟩ := hc; rfl
  case finish | reject => exact hc.elim

end PrivateRAM
end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CallProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # External accesses, choice consumption and halts of a native descriptor call -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM StackInterpreter NativeGrid
noncomputable section

variable {p r k w : ℕ}

private theorem put_pack (port : ISA.Port r k) (bank : Stacks (ISA.Port r k)) (v : Bits.Word) :
    put port (pack bank,v) = pack (Function.update bank port v) := by
  unfold put
  apply congrArg StackInterpreter.pack
  funext i
  by_cases h : i=port <;> simp [h,get_pack,Function.update_of_ne]

attribute [local fun_prop] put_poly empty_poly tail_poly
private theorem act_poly (read : Read) (hr : Poly read) (cb : ISA.Callback p r) :
    Poly (act (k:=k) read cb) := by
  have reg (i : Fin r) : Poly (fun q : Args => get (ISA.Port.reg (k:=k) i) q.1.2) :=
    (Easy.fst.compose Easy.snd).poly.compose (get_easy _).poly
  have head : Poly (fun q : Args => q.2.1.headD false) :=
    (Easy.snd.compose Easy.fst).poly.compose (Iter.leader false).poly
  have bank : Poly (fun q : Args => q.1.2) := (Easy.fst.compose Easy.snd).poly
  have bits : Poly (fun q : Args => q.2.1) := (Easy.snd.compose Easy.fst).poly
  have log : Poly (fun q : Args => q.2.2) := (Easy.snd.compose Easy.snd).poly
  have none : Poly (fun _ : Args => ([] : Bits.Word)) := Code.Poly.const _
  have putState {tag : Args → Label (Phase p)} {bk : Args → Bank} {bs : Args → Bits.Word}
      {ls : Args → WriteBytes} (t : Poly tag) (b : Poly bk) (u : Poly bs) (v : Poly ls) :=
    (t.pair b).pair ((u.pair v).pair none)
  have failed : Poly (fun _ : Args => (fail : State p)) := Code.Poly.const _
  have done_ (resume : Bool) {v : Args → Bits.Word} (hv : Poly v) :
      Poly (fun q => bif empty q.2.1 then finish (p:=p) resume q.2.2 (v q) else fail) :=
    Poly.choose (bits.compose empty_poly) (((Code.Poly.const _).pair (Code.Poly.const _)).pair
      ((none.pair log).pair hv)) failed
  cases cb with
  | next j => exact putState (Code.Poly.const _) bank bits log
  | choose yes no =>
    have pc := head.compose (Easy.finite (fun b : Bool => Label.mk (Phase.running (bif b then yes else no)))).poly
    exact Poly.choose (bits.compose empty_poly) failed (putState pc bank (bits.compose tail_poly) log)
  | read dst addr pc =>
    have val := ((((Easy.fst.compose Easy.fst).poly.pair (reg addr)).pair log).compose hr)
    exact putState (Code.Poly.const _) ((bank.pair val).compose (put_poly (.reg dst))) bits log
  | write addr src pc =>
    exact putState (Code.Poly.const _) bank bits ((((reg addr).pair (reg src)).pair log).compose Easy.cons.poly)
  | returnState i => exact done_ true (reg i)
  | accept => exact done_ false none
  | reject => exact failed

private theorem enter_poly (T : Template p r k) (read : Read) (hr : Poly read) (pc : Fin p) :
    Poly (enter T read pc) := by
  have d : Poly (fun q : Tally × State p => _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.dispatch T (Label.mk pc,q.2.1.2)) :=
    ((Code.Poly.const _).pair (by fun_prop)).compose (dispatch_poly T)
  unfold enter
  apply select_poly (fun q : Tally × State p => (_root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.dispatch T (⟨pc⟩,q.2.1.2)).1) d.fstCompose
    (fun cb q => act (k:=k) read cb ((q.1,(_root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.dispatch T (⟨pc⟩,q.2.1.2)).2),q.2.2.1)) _ (fun _ => fail) (Code.Poly.const _)
  intro cb
  exact ((Easy.fst.poly.pair d.sndCompose).pair (by fun_prop)).compose (act_poly read hr cb)

theorem tick_poly (T : Template p r k) (read : Read) (hr : Poly read) : Poly (tick T read) := by
  apply select_poly (fun q => q.2.1.1) (by exact (Easy.snd.compose (Easy.fst.compose Easy.fst)).poly)
    (phaseStep T read) _ Prod.snd Easy.snd.poly
  intro ph
  cases ph with
  | running pc => exact enter_poly T read hr pc
  | _ => exact Easy.snd.poly

theorem tick_spec (T : Template p r k) (pub : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (read : Read) (grid : Tally) (base : Memory w)
    (reader : ∀ log (a : _root_.OAI.Computability.VPVNP.BurstRAM.Word w), read ((grid,wordBits a),_root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes log) = wordBits (memory base log a.val))
    (x : Model w p r) : tick T read (grid,encode pub x) = encode pub (modelStep T pub base x) := by
  cases x with
  | failed => rfl
  | finished res log => cases res <;> rfl
  | running c bits log =>
    obtain ⟨cb,post,hd,hact⟩ := dispatch_spec T pub c
    simp only [tick,phaseStep,encode,live,enter,hd,modelStep,← hact]
    cases cb with
    | next => rfl
    | choose yes no => cases bits with
      | nil => rfl
      | cons b bs => cases b <;> rfl
    | read dst addr pc =>
      simp only [act,get_pack,ISA.configBank,ISA.bank,reader,put_pack,ISA.bank_updateReg,
        ISA.Callback.action,advance,live]
    | write => simp [act,ISA.Callback.action,advance,live,get_pack,ISA.configBank,ISA.bank,_root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes]
    | returnState i => cases bits <;> simp [act,empty,ISA.Callback.action,advance,get_pack,ISA.configBank,ISA.bank]
    | accept => cases bits <;> rfl
    | reject => rfl

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CallExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Equality of bounded physical calls and the native RAM interpreter -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (advance)
noncomputable section

variable {p r k w : ℕ}

theorem memory_storeEvents (base : Memory w) (log : Stores w) (es : List (Event w)) :
    memory base (storeEvents log es) = after (memory base log) es := by
  induction es generalizing log with
  | nil => rfl
  | cons e es ih => cases e <;> apply ih

variable (T : Template p r k)
  (pub : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (base : Memory w)

private theorem fixed {x : Model w p r} (h : modelStep T pub base x = x) (j : ℕ) :
    (modelStep T pub base)^[j] x = x := Function.iterate_fixed h j

/-- Running out of fuel, supplying too few or too many choice bits, and a
rejecting instruction all give the same rejection as native execution. -/
theorem result_iterate (fuel : ℕ) (c : LogConfig w p r) (bits : Bits.Word) (log : Stores w) :
    result ((modelStep T pub base)^[fuel] (.running c bits log)) =
      (execute (T.instantiate w pub).program fuel c.denote (memory base log) bits).map
        (fun rep => (rep.result,storeEvents log rep.events)) := by
  induction fuel generalizing c bits log with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply,execute,← Machine.logProgram_step]
    simp only [modelStep]
    cases h : (T.instantiate w pub).logProgram.step c with
    | localStep next =>
      simp only [advance,CallAction.mapState,ih,Option.map_map]
      rfl
    | branch next =>
      cases bits with
      | nil => simp only [advance,CallAction.mapState,fixed T pub base (x:=.failed) rfl,result,Option.map_none]
      | cons b bs =>
        simp only [advance,CallAction.mapState,ih,Option.map_map]
        rfl
    | read a next =>
      simp only [advance,CallAction.mapState,ih,Option.map_map]
      rfl
    | write a v next =>
      simp only [advance,CallAction.mapState,ih,Option.map_map]
      rfl
    | finish res =>
      cases bits <;> simp [advance,CallAction.mapState,fixed T pub base (x:=.failed) rfl,
        fixed T pub base (x:=.finished res log) rfl,result,storeEvents]
    | reject => simp [advance,CallAction.mapState,fixed T pub base (x:=.failed) rfl,result]

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CallCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform bounds on every reachable bit representation in native replay -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM StackInterpreter NativeGrid
open _root_.OAI.Computability.VPVNP.RAMTape.AddressLog (length_keys)
open _root_.OAI.Computability.VPVNP.RAMTape.AddressLog (length_values)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (advance)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (live)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (finish)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (fail)
noncomputable section

variable {w p r k : ℕ}

theorem load_step (T : Template p r k) (pub : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (base : Memory w) (x : Model w p r) :
    load (modelStep T pub base x) ≤ load x+2 := by
  cases x with
  | finished | failed => simp [modelStep]
  | running c bits log =>
    let M := T.instantiate w pub
    have grow (next : LogConfig w p r) (h : (M.logProgram.step c).continuesTo next) :
        next.writes.length ≤ c.writes.length+1 := by
      have e := Instr.runLogged_writes (i:=M.code c.pc) (pub:=pub) (l:=c) h
      rw [e]
      exact Instr.nextLog_length_le ..
    change load (advance base bits log (M.logProgram.step c)) ≤ c.writes.length+bits.length+log.length+2
    cases he : M.logProgram.step c with
    | localStep z =>
      have := grow z (by rw [he]; rfl)
      simp only [advance,load]; omega
    | branch next =>
      cases bits with
      | nil => simp [advance,load]
      | cons b bs =>
        have := grow (next b) (by rw [he]; exact ⟨b,rfl⟩)
        simp only [advance,load,List.length_cons]; omega
    | read a next =>
      have := grow (next (memory base log a.val)) (by rw [he]; exact ⟨_,rfl⟩)
      simp only [advance,load]; omega
    | write a v z =>
      have := grow z (by rw [he]; rfl)
      simp only [advance,load,List.length_cons]; omega
    | finish => cases bits <;> simp [advance,load]; omega
    | reject => simp [advance,load]

theorem load_iterate (T : Template p r k) (pub : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (base : Memory w) (x : Model w p r) (j : ℕ) :
    load ((modelStep T pub base)^[j] x) ≤ load x+2*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := load_step T pub base ((modelStep T pub base)^[j] x)
    omega

private theorem store_size (log : Stores w) : size (_root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes log) = (4*w+4)*log.length+1 := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    change size ((wordBits e.1,wordBits e.2)::_root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes log) = _
    simp only [size_cons,size_prod,Bits.size_word,length_wordBits,ih,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

private theorem bank_size (pub : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (c : LogConfig w p r) (m : ℕ) (le : c.writes.length ≤ m) :
    size (pack (ISA.configBank pub c)) ≤ (2*((w+1)*(m+1))+2)*Fintype.card (ISA.Port r k)+1 := by
  apply size_pack
  intro i
  have prod : c.writes.length*w ≤ m*w := Nat.mul_le_mul_right _ le
  cases i with
  | reg | pub | persistent | work => simp [ISA.configBank,ISA.bank] <;> nlinarith
  | logPort i => cases i <;> simp [ISA.configBank,ISA.bank,ISA.logStacks,length_keys,length_values] <;> nlinarith

theorem capacity_dom {I : Type} (p r k : ℕ) {budget w m : I → ℕ} (hw : Dom budget w) (hm : Dom budget m) :
    Dom budget (fun i => capacity p r k (w i) (m i)) := by
  let c := Dom.const budget
  let portSize := ((c 2).mul ((hw.add (c 1)).mul (hm.add (c 1)))).add (c 2)
  let encodedBank := portSize.mul (c (Fintype.card (ISA.Port r k)))
  let control := (c (2*Fintype.card (Phase p))).add encodedBank
  let payload := (control.add ((c 2).mul hm)).add ((((c 4).mul hw).add (c 4)).mul hm)
  exact (payload.add ((c 2).mul hw)).add (c 20)

theorem encode_size (pub : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (x : Model w p r) (m : ℕ) (le : load x ≤ m) :
    size (encode pub x) ≤ capacity p r k w m := by
  unfold capacity
  cases x with
  | running c bits log =>
    change c.writes.length+bits.length+log.length ≤ m at le
    have a := bank_size pub c m (by omega)
    have b := Nat.mul_le_mul_left (4*w+4) (show log.length ≤ m by omega)
    have := label_size (Phase.running c.pc)
    simp only [encode,live,size_prod,Bits.size_word,store_size,List.length_nil]
    omega
  | finished n log =>
    change log.length ≤ m at le
    have a := Nat.mul_le_mul_left (4*w+4) le
    cases n <;> simp only [encode,finish,Bool.cond_true,Bool.cond_false,size_prod,store_size,size_nil,Bits.size_word,length_wordBits]
    · have := label_size (Phase.accepted (p:=p)); omega
    · have := label_size (Phase.returned (p:=p)); omega
  | failed =>
    have := label_size (Phase.failed (p:=p))
    simp only [encode,fail,size_prod,size_nil]
    omega

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CallClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A polynomially charged tape program for each full descriptor call -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid
noncomputable section

variable {p r k : ℕ}

/-- Evaluate all instructions up to the fuel bound with the same tape
program, also when the supplied branch bits lead to rejection. Width, fuel
and starting log may vary together with the input. -/
theorem call_on {I : Type} (T : Template p r k) (read : Read) (hr : Poly read)
    (budget w fuel : I → ℕ) (grid : I → Tally) (pub : ∀ i, Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word (w i))
    (base : ∀ i, Memory (w i)) (x : ∀ i, Model (w i) p r)
    (rd : ∀ i log (a : _root_.OAI.Computability.VPVNP.BurstRAM.Word (w i)), read ((grid i,wordBits a),_root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes log) = wordBits (memory (base i) log a.val))
    (hw : Dom budget w) (hf : Dom budget fuel) (hg : Dom budget (fun i => size (grid i)))
    (hx : Dom budget (fun i => load (x i))) :
    Task.BT budget (fun i => send (tally (fuel i),grid i,encode (pub i) (x i)))
      (fun i => send (grid i,encode (pub i) ((modelStep T (pub i) (base i))^[fuel i] (x i)))) := by
  let step (q : Tally × State p) := (q.1,tick T read q)
  have hstep : Poly step := Easy.fst.poly.pair (tick_poly T read hr)
  let seed (i : I) := (grid i,encode (pub i) (x i))
  have eq (i : I) (j : ℕ) : step^[j] (seed i) =
      (grid i,encode (pub i) ((modelStep T (pub i) (base i))^[j] (x i))) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply',ih,step,tick_spec T (pub i) read (grid i) (base i) (rd i)]

  let m (i : I) := load (x i) + 2*fuel i
  have hm : Dom budget m := hx.add ((Dom.const _ 2).mul hf)
  let c := Dom.const budget
  have cap := capacity_dom p r k hw hm
  obtain ⟨d,C,lim⟩ := (hg.add cap).add (c 1)
  have runs := bounded_iteration budget fuel seed step hstep hf C d (fun i j hj => ?_)
  · simpa only [eq,seed] using runs
  · rw [eq,size_prod]
    apply le_trans _ (lim i)
    have small := (load_iterate T (pub i) (base i) (x i) j).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _)
    exact Nat.add_le_add_right (Nat.add_le_add_left (encode_size _ _ (m i) small) _) _

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ChainExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Successive descriptor calls on one external write log -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid StackInterpreter
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (live)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (finish)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (fail)
noncomputable section

variable {w p r k : ℕ} (T : Template p r k)

theorem feed_poly : Poly (feedBytes T) := by
  let f : Phase p → Bits.Word × State p → State p
    | .returned => fun q => live T.entry (start T q.2.2.2).2 q.1 q.2.2.1.2
    | _ => fun _ => fail
  have choose := select_poly (fun q : Bits.Word × State p => q.2.1.1)
    (Easy.snd.compose (Easy.fst.compose Easy.fst)).poly f (fun ph => ?_) (fun _ => fail) (Code.Poly.const _)
  · convert choose using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    cases e : q.2.1.1.val <;> simp [feedBytes,e,f]
  · cases ph with
    | returned =>
      have fresh : Poly (fun q : Bits.Word × State p => (start T q.2.2.2).2) := ((Easy.snd.compose (Easy.snd.compose Easy.snd)).poly.compose (start_poly T)).sndCompose
      exact (((Code.Poly.const _).pair fresh).pair ((Easy.fst.poly.pair (by fun_prop)).pair (Code.Poly.const [])))
    | _ => exact Code.Poly.const _

theorem feed_spec (bits : Bits.Word) (x : Model w p r) :
    feedBytes T (bits,encode (publicZero k w) x) = encode (publicZero k w) (feed T bits x) := by
  cases x with
  | failed | running => rfl
  | finished st log =>
    cases st with
    | none => rfl
    | some v => simp only [feedBytes,encode,finish,feed,start_spec,Bool.cond_true]; rfl

private theorem pass_result (base : Memory w) (fuel : ℕ) (x : Model w p r) (bits : Bits.Word) :
    result (pass T base fuel x bits) = native T base fuel (result x) bits := by
  have bad := Function.iterate_fixed (f:=modelStep T (publicZero k w) base) (x:=Model.failed) rfl fuel
  cases x with
  | failed | running => simp [pass,feed,bad,result,native]
  | finished st log =>
    cases st with
    | none => simp [pass,feed,bad,result,native]
    | some v => exact result_iterate T _ base fuel _ bits log

private theorem fold_bad (base : Memory w) (fuel : ℕ) (tapes : List Bits.Word) :
    tapes.foldl (native T base fuel) none = none := by
  induction tapes with
  | nil => rfl
  | cons b bs ih => exact ih

private theorem fold_some (base : Memory w) (fuel : ℕ) (tapes : List Bits.Word) (st : Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (log : Stores w) :
    tapes.foldl (native T base fuel) (some (st,log)) =
      (runSegment (T.instantiate w (publicZero k w)).program fuel st (memory base log) tapes).map
        (fun rs => (endState st rs,storeEvents log (eventLog rs))) := by
  induction tapes generalizing st log with
  | nil => rfl
  | cons bs more ih =>
    cases st with
    | none => exact fold_bad T base fuel more
    | some v =>
      simp only [List.foldl_cons,native,runSegment]
      cases h : execute (T.instantiate w (publicZero k w)).program fuel
          ((T.instantiate w (publicZero k w)).program.start v) (memory base log) bs with
      | none => exact fold_bad T base fuel more
      | some rep =>
        simp only [Option.map_some]
        rw [ih,memory_storeEvents]
        cases runSegment (T.instantiate w (publicZero k w)).program fuel rep.result (after (memory base log) rep.events) more with
        | none => rfl
        | some rs =>
          simp only [Option.map_some,endState,eventLog,List.flatMap_cons,storeEvents,List.foldl_append]

/-- Rejection, the final persistent word, and every external write agree with
native replay after an arbitrary list of call tapes. -/
theorem chain_result (base : Memory w) (fuel : ℕ) (tapes : List Bits.Word) (st : Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (log : Stores w) :
    result (tapes.foldl (pass T base fuel) (.finished st log)) =
      (runSegment (T.instantiate w (publicZero k w)).program fuel st (memory base log) tapes).map
        (fun rs => (endState st rs,storeEvents log (eventLog rs))) := by
  have eq (bs : List Bits.Word) (x : Model w p r) :
      result (bs.foldl (pass T base fuel) x) = bs.foldl (native T base fuel) (result x) := by
    induction bs generalizing x with
    | nil => rfl
    | cons b bs ih => simp only [List.foldl_cons,ih,pass_result]
  rw [eq]
  exact fold_some T base fuel tapes st log

theorem feed_load (bits : Bits.Word) (x : Model w p r) : load (feed T bits x) ≤ load x+bits.length := by
  cases x with
  | failed | running => simp [feed,load]
  | finished st log => cases st <;> simp [feed,load,Machine.logProgram,Nat.add_comm]

theorem chain_load (base : Memory w) (fuel : ℕ) (tapes : List Bits.Word) (x : Model w p r) :
    load (tapes.foldl (pass T base fuel) x) ≤ load x+(tapes.map List.length).sum+2*fuel*tapes.length := by
  induction tapes generalizing x with
  | nil => simp
  | cons bs more ih =>
    have a := ih (pass T base fuel x bs)
    have b := load_iterate T (publicZero k w) base (feed T bs x) fuel
    have c := feed_load T bs x
    change load (pass T base fuel x bs) ≤ _ at b
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ChainClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial tape time for deterministic replay of a full candidate history -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (publicZero)
noncomputable section

variable {p r k : ℕ}

private theorem prepareRow_poly (T : Template p r k) : Poly (prepareRow T) := by
  let left : Poly (fun q : RowInput p => feedBytes T (q.1,q.2.1.2)) :=
    (Easy.fst.poly.pair (by fun_prop)).compose (feed_poly T)
  have grid : Poly (fun q : RowInput p => q.2.1.1) := by fun_prop
  have fuel : Poly (fun q : RowInput p => q.2.2) := by fun_prop
  exact (fuel.pair (grid.pair left)).pair fuel

private theorem prefix_cost (prefixItems all : List Bits.Word) (prefixOf : prefixItems <+: all) :
    (prefixItems.map List.length).sum ≤ size all := by
  have mass (l : List Bits.Word) : (l.map List.length).sum ≤ size l := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,size_cons,Bits.size_word]; omega
  obtain ⟨tail,he⟩ := prefixOf
  change prefixItems++tail = all at he
  have eq := size_append_right prefixItems tail
  rw [he] at eq
  have := size_pos tail
  exact (mass _).trans (by omega)

theorem chain_on {I : Type} (T : Template p r k) (read : Read) (hr : Poly read)
    (budget w fuel : I → ℕ) (grid : I → Tally) (tapes : I → List Bits.Word)
    (base : ∀ i, Memory (w i))
    (rd : ∀ i log (a : _root_.OAI.Computability.VPVNP.BurstRAM.Word (w i)), read ((grid i,wordBits a),_root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes log) = wordBits (memory (base i) log a.val))
    (hw : Dom budget w) (hf : Dom budget fuel) (hg : Dom budget (fun i => size (grid i)))
    (ht : Dom budget (fun i => size (tapes i))) :
    let seed (i : I) : Model (w i) p r := .finished (some 0) []
    let physical (i : I) (x : Model (w i) p r) := ((grid i,encode (publicZero k (w i)) x),tally (fuel i))
    Task.BT budget (fun i => send (tapes i,physical i (seed i)))
      (fun i => send (physical i ((tapes i).foldl (pass T (base i) (fuel i)) (seed i)))) := by
  intro seed physical
  let pre (l : List Bits.Word) (i : I) := (tapes i).take ((tapes i).length-l.length)
  let current (l : List Bits.Word) (i : I) := (pre l i).foldl (pass T (base i) (fuel i)) (seed i)
  let acc (l : List Bits.Word) (i : I) := send (physical i (current l i))
  let m (i : I) := size (tapes i) + 2*fuel i*(tapes i).length
  have hm : Dom budget m := ht.add (((Dom.const _ 2).mul hf).mul (ht.mono fun i => (duration _).le))
  have before (l : List Bits.Word) (i : I) : load (current l i) ≤ m i := by
    have h : pre l i <+: tapes i := List.take_prefix _ _
    have a := chain_load T (base i) (fuel i) (pre l i) (seed i)
    change load (current l i) ≤ 0+(List.map List.length (pre l i)).sum+2*fuel i*(pre l i).length at a
    rw [Nat.zero_add] at a
    exact a.trans (Nat.add_le_add (prefix_cost _ _ h) (Nat.mul_le_mul_left _ h.length_le))
  let Q := SweepRow tapes
  let i₀ (q : Q) := q.val.2.2
  let curr (q : Q) := current (q.val.1::q.val.2.1) (i₀ q)
  let L (q : Q) := budget (i₀ q)
  have payload : Dom L (fun q : Q => size q.val.1) :=
    (ht.map i₀).mono fun q => (size_bel (q.property.subset List.mem_cons_self)).le
  have afterFeed : Dom L (fun q : Q => load (feed T q.val.1 (curr q))) :=
    ((hm.map i₀).add payload).mono fun q => (feed_load T q.val.1 (curr q)).trans
      (Nat.add_le_add (before _ _) (duration _).le)
  let query (q : Q) : RowInput p := (q.val.1,physical (i₀ q) (curr q))
  have henc : Dom L (fun q : Q => size (encode (publicZero k (w (i₀ q))) (curr q))) :=
    (capacity_dom p r k (hw.map i₀) (hm.map i₀)).mono fun q => encode_size _ _ _ (before _ _)
  have hcap := (((Dom.const L 2).mul (hf.map i₀)).add (Dom.const L 1))
  have sizeQ : Dom L (fun q => size (query q)) := by
    have h := (payload.add (((((hg.map i₀).add henc).add (Dom.const L 1)).add hcap).add (Dom.const L 1))).add (Dom.const L 1)
    simpa only [query,physical,size_prod,size_tally,tally_length] using h
  obtain ⟨cost,bound,one⟩ := call_on T read hr L _ (fun q => fuel (i₀ q)) (fun q => grid (i₀ q))
    (fun q => publicZero k (w (i₀ q))) (fun q => base (i₀ q)) (fun q => feed T q.val.1 (curr q))
    (fun q => rd (i₀ q)) (hw.map i₀) (hf.map i₀) (hg.map i₀) afterFeed
  have oneLeft := one.left (fun q : Q => send (tally (fuel (i₀ q))))
  have prep := (prepareRow_poly T).on sizeQ
  suffices work : Task.BT budget (fun i => Tree.fork (send (tapes i)) (acc (tapes i) i)) (acc []) by
    obtain ⟨t,ht,exec⟩ := work
    exact ⟨t,ht,exec.conform (fun _ => rfl) (fun i => by simp [acc,current,pre]) (fun i => by simp [acc,current,pre])⟩
  apply bounded_sweep budget tapes acc ht
  obtain ⟨prepCost,prepBound,P⟩ := prep
  refine ⟨_,prepBound.add bound,P.compose (oneLeft.conform (fun _ => rfl) ?_ ?_)⟩
  · intro q
    rw [← feed_spec]
    rfl
  · rintro ⟨⟨b,l,i⟩,⟨xs,eq⟩⟩
    change send (physical i (pass T (base i) (fuel i) (current (b::l) i) b)) = send (physical i (current l i))
    change xs++b::l = tapes i at eq
    have h : (xs ++ b::l).take (xs.length+1) = xs++[b] := by rw [List.take_append]; simp
    simp only [current,pre,← eq,List.length_append,List.length_cons,Nat.add_sub_cancel]
    rw [show xs.length+(l.length+1)-l.length=xs.length+1 by omega,h]
    simp [List.foldl_append]

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationScanTrace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native final-arc calls inside the compressed occurrence count

A trace retains the selector bit strings by level, the chronological native
calls that write the shared final arcs, and one private expansion string
per final site. The final shared assignment is decoded from the very same
native calls used in the trace. Distinct traces remain distinguishable
even when all their parameter exponents agree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel Compression CompressorRecords BurstRAM BurstRAM.PrivateRAM
open scoped Classical

variable {A : Type*} [CommRing A] {L : Type} [Fintype L] {κ : L → A}

section State

variable {a g w p r k : ℕ}
  (X : State a g)
  (M : Machine w p r k)
  (pc : Fin 10 → Fin p)
  (reg : Fin 2 ↪ Fin r)
  (base : Fin k)
  (done : Fin p)
  (he : M.entry = pc 0)
  (low : ℕ)
  (m : Memory w)
  (extra : ℕ)

private theorem scanWidth_sum : ∑ i, scanWidth X i = X.totalWidth := by
  let e : X.network.Edge ≃ (X.Base × Fin (2 ^ a)) × BitWord g := ⟨
    fun x => ((x.1.1,x.2),x.1.2), fun y => ((y.1.1,y.2),y.1.2), fun _ => rfl, fun _ => rfl⟩
  exact Fintype.sum_equiv ((edgeOrder X).entries.trans e) _ _ fun _ => rfl

end State

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FrameProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A polynomial-time tape reader for nested binary frames -/

namespace OAI.Computability.MultitapeWeakETH.FrameProgram

open IntegerMultiplication Code Algorithms.SubexponentialSAT Encoding

private theorem step_poly : Poly step := by unfold step; fun_prop

private theorem step_size (s : State) (b : Bool) : size (step (s,b)) ≤ size s+4 := by
  rcases s with ⟨⟨v,f⟩,rs,cur,tail⟩
  have snoc {X : Type} [Codec X] (l : List X) (z : X) : size (l++[z]) = size l+size z+1 := by
    have h := size_append_right l [z]
    simp only [size_cons,size_nil] at h
    omega
  have v₀ : size false=1 := rfl
  have v₁ : size true=1 := rfl
  cases v <;> cases f <;> cases b <;> simp [step,snoc,v₀,v₁] <;> omega

private theorem walk_poly : Poly (fun p : Word × State => walk p.1 p.2) := by
  apply Poly.fold_left step_poly 5 1
  rintro ⟨xs,s⟩ l h
  have cost (bs : Word) (st : State) : size (walk bs st) ≤ size st+4*bs.length := by
    induction bs generalizing st with
    | nil => simp [walk]
    | cons b bs ih =>
      change size (walk bs (step (st,b))) ≤ _
      have := ih (step (st,b))
      have := step_size st b
      simp only [List.length_cons]; omega
  have a := cost l s
  have b := h.length_le
  have c := duration xs
  change l.length ≤ xs.length at b
  change size (walk l s) ≤ 5*(size xs+size s+1+1)^1
  rw [pow_one]
  exact a.trans (by omega)

theorem read_poly : Poly read := by
  have init := (Poly.identity (X:=Word)).pair (Easy.const (X:=Word) base).poly
  have get : Poly (fun s : State => ((!s.1.1 && s.1.2),s.2.1,s.2.2.2)) := by
    have both := (Easy.fst (X:=Bool × Bool) (Y:=List Word × Word × Word)).compose (Easy.finite (fun q : Bool × Bool => !q.1 && q.2))
    exact both.poly.pair (by fun_prop)
  exact (init.compose walk_poly).compose get

private theorem walk_append (xs ys : Word) (s : State) : walk (xs++ys) s = walk ys (walk xs s) :=
  List.foldl_append

private theorem frame_complete (bits : Word) (rs : List Word) (cur tail : Word) :
    walk (frame bits) ((true,false),rs,cur,tail) = ((false,false),rs++[cur++bits],[],tail) := by
  induction bits generalizing cur with
  | nil => simp [walk,step]
  | cons b bs ih =>
    change walk (frame bs) ((true,false),rs,cur++[b],tail) = _
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih (cur++[b])

private theorem list_complete (rs done : List Word) (tail : Word) :
    walk (ProgramEncoding.encodeRecords rs) ((false,false),done,[],tail) =
      ((false,true),done++rs,[],tail) := by
  induction rs generalizing done with
  | nil => simp [ProgramEncoding.encodeRecords,encodeList,walk,step]
  | cons b bs ih =>
    change walk (frame b++ProgramEncoding.encodeRecords bs) ((true,false),done,[],tail) = _
    rw [walk_append,frame_complete,List.nil_append,ih,List.append_assoc,List.singleton_append]

private theorem tail_complete (xs : Word) (rs : List Word) (cur tail : Word) :
    walk xs ((false,true),rs,cur,tail) = ((false,true),rs,cur,tail++xs) := by
  induction xs generalizing tail with
  | nil => simp [walk]
  | cons b bs ih =>
    change walk bs ((false,true),rs,cur,tail++[b]) = _
    simpa only [List.append_assoc,List.singleton_append] using ih (tail++[b])

theorem read_records (records : List Word) (tail : Word) :
    read (ProgramEncoding.encodeRecords records ++ tail) = (true,records,tail) := by
  simp [read,base,walk_append,list_complete,tail_complete]

end OAI.Computability.MultitapeWeakETH.FrameProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FrameDecoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness and zero-padding checks for the physical history reader -/

namespace OAI.Computability.MultitapeWeakETH.FrameProgram

open IntegerMultiplication.Code Algorithms.SubexponentialSAT Encoding
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (State)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (base)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (step)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (walk)

private theorem frame_eq (bits : Word) : frame bits = escaped bits ++ [false] := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [escaped,ih]

private theorem records_eq (rows : List Word) : ProgramEncoding.encodeRecords rows = closed rows ++ [false] := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change true :: (frame r ++ ProgramEncoding.encodeRecords rs) = _
    simp [closed,ih]

private theorem prefix_step (s : State) (b : Bool) (h : WF s) :
    consumed (step (s,b)) = consumed s ++ [b] ∧ WF (step (s,b)) := by
  rcases s with ⟨⟨v,f⟩,rs,cur,tail⟩
  cases v <;> cases f <;> cases b <;>
    simp_all [WF,step,consumed,closed,frame_eq,escaped,List.append_assoc]

private theorem prefix_walk (xs : Word) (s : State) (h : WF s) :
    consumed (walk xs s) = consumed s ++ xs := by
  induction xs generalizing s with
  | nil => simp [walk]
  | cons b xs ih =>
    change consumed (walk xs (step (s,b))) = _
    obtain ⟨eq,wf⟩ := prefix_step s b h
    rw [ih _ wf,eq,List.append_assoc,List.singleton_append]

theorem read_iff (bits tail : Word) (rows : List Word) :
    read bits = (true,rows,tail) ↔ bits = ProgramEncoding.encodeRecords rows ++ tail := by
  constructor
  · intro hr
    have eq := prefix_walk bits base (by simp [WF,base])
    cases st : walk bits base with
    | mk flags data =>
      obtain ⟨v,f⟩ := flags
      obtain ⟨rs,cur,t⟩ := data
      cases v <;> cases f <;> simp [read,st] at hr
      obtain ⟨rfl,rfl⟩ := hr
      rw [st] at eq
      simpa [consumed,base,closed,records_eq,List.append_assoc] using eq.symm
  · rintro rfl
    exact read_records rows tail

private theorem zeros_poly : Poly zeros := by
  have empty : Easy (List.isEmpty (α := Bool)) := by
    convert Easy.listCase (X:=Bool) true (Easy.const false) using 1
    all_goals try with_reducible_and_instances rfl
    funext xs
    cases xs <;> rfl
  exact (Poly.filter id Poly.identity).compose empty.poly

private theorem zeros_iff (bits : Word) : zeros bits = true ↔ bits = List.replicate bits.length false := by
  induction bits with
  | nil => simp [zeros]
  | cons b bs ih => cases b <;> simp_all [zeros,List.replicate_succ]

theorem padded_poly : Poly padded := by
  have ok := (Easy.fst (X:=Bool) (Y:=List Word × Word)).poly.pair ((Easy.snd.compose Easy.snd).poly.compose zeros_poly)
  exact read_poly.compose ((ok.compose (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly).pair
    (Easy.snd.compose Easy.fst).poly)

theorem padded_iff (bits : Word) (rows : List Word) :
    padded bits = (true,rows) ↔ ∃ n, bits = ProgramEncoding.encodeRecords rows ++ List.replicate n false := by
  constructor
  · intro h
    rcases hr : read bits with ⟨flag,rs,t⟩
    obtain ⟨⟨hf,hz⟩,rfl⟩ := (by simpa [padded,hr] using h : (flag = true ∧ zeros t = true) ∧ rs = rows)
    subst flag
    exact ⟨t.length, ((read_iff bits t rs).mp hr).trans (congrArg _ ((zeros_iff t).mp hz))⟩
  · rintro ⟨n,rfl⟩
    simp [padded,read_records,zeros_iff]

end OAI.Computability.MultitapeWeakETH.FrameProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Replay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deterministic replay of the outer sum from binary branch tapes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords BurstRAM BranchSegments Algorithms.SubexponentialSAT
open scoped Classical
noncomputable section

variable {w : ℕ}
  {Q : Type}
  (P : BurstRAM.Program w Q)
  (fuel : ℕ)
  (st : Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w))
  (m : Memory w)

/-- The physical reader supplies exactly the tapes consumed by replay on every candidate. -/
theorem replay_padded (input : List Bool) :
    replay P fuel st m input =
      (bif (FrameProgram.padded input).1 then do
        let logs ← runSegment P fuel st m (FrameProgram.padded input).2
        if endState st logs = none then some logs else none
       else none) := by
  cases hr : FrameProgram.padded input with
  | mk ok rows =>
    cases ok with
    | true =>
      obtain ⟨d,rfl⟩ := (FrameProgram.padded_iff _ _).mp hr
      simp [replay,ProgramEncoding.readRecords_encodeList_append]
    | false =>
      cases h : ProgramEncoding.readRecords input with
      | none => simp [replay,h]
      | some r =>
        obtain ⟨rs,t⟩ := r
        have bad : t ≠ List.replicate t.length false := by
          intro z
          have e := (FrameProgram.padded_iff input rs).mpr
            ⟨t.length,(ProgramEncoding.readRecords_sound h).trans (congrArg _ z)⟩
          rw [hr] at e
          cases e
        simp [replay,h,bad]

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ReplayProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the full deterministic descriptor interpreter on binary inputs -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid StackInterpreter
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (publicZero)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (finish)
noncomputable section

variable {p r k : ℕ}

private theorem output_poly : Poly (output (p:=p)) := by
  let flag (tag : Label (Phase p)) := match tag.val with | .accepted => true | _ => false
  have test : Poly (fun s : State p => flag s.1.1) := ((Easy.fst.compose Easy.fst).compose (Easy.finite flag)).poly
  have check : Poly (fun s : State p => bif flag s.1.1 then some s.2.1.2 else none) :=
    Poly.choose test ((Easy.snd.compose (Easy.fst.compose (Easy.snd.compose Easy.some))).poly) (Code.Poly.const _)
  convert check using 1
  all_goals try with_reducible_and_instances rfl
  funext s; cases h : s.1.1.val <;> simp [output,flag,h]

private theorem output_encode {w : ℕ} (pub : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (z : Model w p r) :
    output (encode pub z) = (result z).bind acceptLog := by
  cases z with
  | running | failed => rfl
  | finished st log => cases st <;> rfl

private theorem unary_dom {X : Type} [Codec X] {n : X → ℕ} (hn : Poly (fun q => tally (n q))) : Dom size n :=
  hn.length.mono fun q => by rw [size_tally,tally_length]; omega

private theorem zero_poly {X : Type} [Codec X] (w : X → ℕ) (hw : Poly (fun q => tally (w q))) :
    Poly (fun q => wordBits (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word (w q))) := by
  have each : Easy (fun _ : Unit => false) := Easy.const _
  convert hw.compose each.mapping.poly using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  rw [wordBits,List.map_const',tally_length,← List.ofFn_const]
  exact congrArg List.ofFn (funext RAMSerialization.wordBits_zero)

/-- A fixed word program instantiated at varying widths gives one polynomial
deterministic tape program on the entire candidate, including malformed
frames. The successful result contains the external writes in newest-first
order. The initial cursor and all public registers are zero. -/
theorem compile {X : Type} [Codec X] (T : Template p r k) (read : Read) (hr : Poly read)
    (grid : X → Tally) (w fuel : X → ℕ) (bits : X → Bits.Word) (base : ∀ x, Memory (w x))
    (g : Poly grid) (hw : Poly (fun x => tally (w x))) (hf : Poly (fun x => tally (fuel x))) (hb : Poly bits)
    (rd : ∀ x log (a : _root_.OAI.Computability.VPVNP.BurstRAM.Word (w x)), read ((grid x,wordBits a),_root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes log) = wordBits (memory (base x) log a.val)) :
    ∃ evaluate : X → Option WriteBytes, Poly evaluate ∧ ∀ x,
      let P := (T.instantiate (w x) (publicZero k (w x))).program
      evaluate x = (replay P (fuel x) (some 0) (base x) (bits x)).map
        (fun rs => _root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes (storeEvents [] (eventLog rs))) := by
  let parsed (x : X) := FrameProgram.padded (bits x)
  let tapes (x : X) := (parsed x).2
  let seed (x : X) : Model (w x) p r := .finished (some 0) []
  let finalState (x : X) := (tapes x).foldl (pass T (base x) (fuel x)) (seed x)
  let tag (x : X) (st : Model (w x) p r) := ((grid x,encode (publicZero k (w x)) st),tally (fuel x))
  have parse : Poly parsed := hb.compose FrameProgram.padded_poly
  have seedP : Poly (fun x => encode (publicZero k (w x)) (seed x)) :=
    (Code.Poly.const (Label.mk (Phase.returned (p:=p)),([] : Bank))).pair
      ((Code.Poly.const (([] : Bits.Word),([] : WriteBytes))).pair (zero_poly w hw))
  have setup : Poly (fun x => (tapes x,tag x (seed x))) :=
    parse.sndCompose.pair ((g.pair seedP).pair hf)
  have run : Poly (fun x => tag x (finalState x)) :=
    Task.BT.compose setup (chain_on T read hr size w fuel grid tapes base rd (unary_dom hw)
      (unary_dom hf) g.length parse.sndCompose.length)
  have readout := run.fstCompose.sndCompose.compose output_poly
  let eval (x : X) := bif (parsed x).1 then output (encode (publicZero k (w x)) (finalState x)) else none
  refine ⟨eval,Poly.choose parse.fstCompose readout (Code.Poly.const _),?_⟩
  intro x P
  let pub := publicZero k (w x)
  have eq := chain_result T (base x) (fuel x) (tapes x) (some 0) []
  change result (finalState x) = (runSegment P (fuel x) (some 0) (base x) (tapes x)).map _ at eq
  rw [replay_padded]
  change (bif (parsed x).1 then output (encode pub (finalState x)) else none) = _
  rw [output_encode,eq]
  cases (FrameProgram.padded (bits x)).1 with
  | false => rfl
  | true =>
    cases runSegment P (fuel x) (some 0) (base x) (tapes x) with
    | none => rfl
    | some rs => cases z : endState (some (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word (w x))) rs <;> simp [z,acceptLog]

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DescriptorProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The sparse formula descriptor program on the variable-count decision tapes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords BurstRAM
open DyadicBudget
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] BlockProgram.script OnlineWorkspace.table entryMemory scale

/-- A single polynomial-time binary tape program returns the written words
of the final descriptor memory from a unary volume and a binary history.
It rejects exactly the candidates rejected by the native scheduler. -/
theorem descriptor_program :
    ∃ evaluate : Candidate → Option WriteBytes, Poly evaluate ∧ ∀ q,
      let s := index (4*stepSize B) q.1.length
      let u := stepSize B*s
      let n := scale B s
      let w := CursorBounds.wordBits 1 n
      let P := OnlineWorkspace.program (BlockProgram.script B).plan (fun _ : Fin 11 => (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
      let m := entryMemory B (3*u) u n s w
      evaluate q = (replay P (n+24) (some 0) m q.2).map
        (fun rs => writes (CallProgram.storeEvents [] (eventLog rs))) := by
  let s (q : Candidate) := index (4*stepSize B) q.1.length
  let n (q : Candidate) := scale B (s q)
  let w (q : Candidate) := CursorBounds.wordBits 1 (n q)
  let m (q : Candidate) := entryMemory B (3*(stepSize B*s q)) (stepSize B*s q) (n q) (s q) (w q)
  let T := OnlineWorkspace.table (BlockProgram.script B).plan
  obtain ⟨ix,fuel,width⟩ := clocks B
  obtain ⟨read,hr,spec⟩ := descriptor_memory_program B
  obtain ⟨eval,poly,valid⟩ := CallProgram.compile T read hr (fun q : Candidate => tally (s q)) w
    (fun q => n q+24) Prod.snd m (Easy.fst.poly.compose ix) (Easy.fst.poly.compose width)
    (Easy.fst.poly.compose fuel) Easy.snd.poly (fun q => spec (s q))
  exact ⟨eval,poly,valid⟩

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.VPVNP_PairTerminalPrefix
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing final arc offsets and total bit width

The terminal prefix worker reads the final state's outgoing widths in physical
base, lane and slot order. The running total before each arc is precisely the
offset expected by the endpoint reader. The accumulator after the last arc
holds the exclusive end of the shared bit array, relative to its base.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TerminalPrefix

open BurstRAM BurstRAM.PrivateRAM CompressorRecords Compression LocalHistory PrimedStackRAM
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (actualWidth)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (scanWidth)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (scanWidth_sum)

variable {a g w : ℕ}

theorem width_sum (X : State a g) : ∑ i, width X i = X.totalWidth := scanWidth_sum X

theorem actualPort_eq (X : State a g) (e : X.network.Edge) :
    IncidenceDirectory.actualPort (w := w) X e =
      (((edgeOrder X).entries.symm e).val : Word w) :=
  IncidenceDirectory.actualPort_number X e

end PairSimulation.TerminalPrefix

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Enumerating all shared payloads of a terminal graph on the decision tapes -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code VPVNP Compression PairSimulation
open scoped Classical
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros_poly)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros_iff)

theorem unpack_poly : Poly unpack := by
  have split : Easy (cutLists (X:=Bool)) := easy_cut Easy.identity
  have ok := split.sndCompose.poly.compose zeros_poly
  have done := Poly.choose ok (split.fstCompose.compose Easy.some).poly (Code.Poly.const none)
  exact Poly.choose (Easy.exchange.compose Iter.small_easy).poly (Code.Poly.const none) done

end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalColumns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scanning the two terminal incidence columns on binary tapes -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM Compression CompressorRecords PairSimulation
open NativeGrid TerminalGatherGeometry LocalHistory
open scoped Fin.CommRing
noncomputable section

variable {A : Type} [Codec A] (read : A × Bits.Word → Bits.Word)

theorem scan_poly [Inhabited A] (hr : Poly read) : Poly (scan read) := by
  have addr : Poly (fun q : Column A => address (q.1.1.2,q.2)) :=
    (((Easy.fst.compose Easy.fst).compose Easy.snd).pair Easy.snd).poly.compose address_poly
  have ctx : Poly (fun q : Column A => q.1.1.1) := ((Easy.fst.compose Easy.fst).compose Easy.fst).poly
  have cap : Poly (fun q : Column A => q.1.2) := (Easy.fst.compose Easy.snd).poly
  have get := (((ctx.pair addr).compose hr).pair cap).compose capped_poly
  exact (Easy.fst.poly.pair (Easy.snd.poly.compose Iter.poly_line)).compose (Poly.push default [] get)

omit [Codec A] in
theorem scan_eq {w : ℕ} (ctx : A) (m : Memory w)
    (reads : ∀ h : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, Bits.value (read (ctx,wordBits h)) = (m h.val).val)
    (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (cap count : ℕ) :
    scan read (((ctx,wordBits head),tally cap),tally count) =
      List.ofFn (fun j : Fin count => tally (min (m (head+(j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val).val cap)) := by
  simp [scan,Iter.lined,List.map_ofFn,Function.comp_def,capped,address_eq,reads]

variable {w a g : ℕ}
  (X : State a g)
  (T : IncidenceDirectory w)
  (ctx : A)
  (m : Memory w)
  (reads : ∀ h : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, Bits.value (read (ctx,wordBits h)) = (m h.val).val)
  (cols : T.ActualColumns X m)

private theorem ordinal (i : Fin (TerminalPrefix.arcCount X)) :
    IncidenceDirectory.actualPort (w:=w) X ((edgeOrder X).entries i) = (i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) :=
  (TerminalPrefix.actualPort_eq X _).trans
    (congrArg (fun j : Fin (TerminalPrefix.arcCount X) => (j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
      ((edgeOrder X).entries.symm_apply_apply i))

include cols reads
omit [Codec A] in
theorem scan_inverse (fit : TerminalPrefix.arcCount X ≤ 2^w) :
    scan read (((ctx,wordBits T.actualIn),tally (TerminalPrefix.arcCount X)),tally (TerminalPrefix.arcCount X)) =
      inverse X := by
  rw [scan_eq read ctx m reads]
  apply congrArg List.ofFn
  funext i
  let e := (edgeOrder X).entries i
  let j := number X (X.slots.actualGraph.target.symm e)
  have cell := cols.actualIn e
  rw [ordinal X i] at cell
  have result := cell.trans (TerminalPrefix.actualPort_eq (w:=w) X (X.slots.actualGraph.target.symm e))
  have val : (m (T.actualIn+(i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val).val = j.val :=
    (congrArg Fin.val result).trans (Nat.mod_eq_of_lt (j.isLt.trans_le fit))
  simp only [val,Nat.min_eq_left j.isLt.le]
  rfl

omit [Codec A] in
theorem scan_widths (cap : ℕ) (allow : X.totalWidth ≤ cap) (fit : X.totalWidth < 2^w) :
    scan read (((ctx,wordBits T.width),tally cap),tally (TerminalPrefix.arcCount X)) = widths X := by
  rw [scan_eq read ctx m reads]
  apply congrArg List.ofFn
  funext i
  have le := Finset.single_le_sum (f:=TerminalPrefix.width X) (fun j _ => Nat.zero_le (TerminalPrefix.width X j))
    (Finset.mem_univ i)
  rw [TerminalPrefix.width_sum] at le
  have cell := cols.width ((edgeOrder X).entries i)
  rw [ordinal X i] at cell
  have val : (m (T.width+(i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val).val = TerminalPrefix.width X i :=
    (congrArg Fin.val cell).trans (Nat.mod_eq_of_lt (le.trans_lt fit))
  rw [val,Nat.min_eq_left (le.trans allow)]

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The terminal directory on the sparse-volume grid -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords
open BurstRAM CursorBounds DyadicBudget DescriptorSpace PairSimulation
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (clocks)
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] BlockProgram.script source scale

set_option maxHeartbeats 1200000 in
theorem data_poly : Poly (data B) := by
  let s (q : Tally) := index (4*stepSize B) q.length
  let w (q : Tally) := CursorBounds.wordBits 1 (scale B (s q))
  let L (q : Tally) := BlockProgram.layout B 0 (source B (s q)).positions (s q)
  obtain ⟨ix,_,width⟩ := clocks B
  obtain ⟨P,head₀,stride₀,_⟩ := layout_sizes B
  let head := Figure.of_spoken head₀
  let stride := Figure.of_spoken stride₀
  let nat := fun t => Figure.natural (r:=regime_p2) t
  have cnt : Figure regime_p2 (fun q => count B (s q)) :=
    ((Figure.of_spoken P).quotients ((nat S.positionFactor).repeated ix)).multiplied (nat (2^S.degreeExponent 0))
  have paid := cnt.pay (((diameter _ P).mul (Dom.const _ (2^S.degreeExponent 0))).mono (fun q =>
    Nat.mul_le_mul_right _ (Nat.div_le_self ..)))
  let last := (Figure.of_spoken ix).multiplied (nat (S.steps+1))
  have start : Figure regime_p2 (fun q => incidenceStart (L q) (s q*(S.steps+1))) :=
    (head.added (last.multiplied stride)).added (nat 66)
  have column (c : Fin 6) : Poly (fun q => BurstRAM.wordBits ((lastDirectory B (s q) (w q)).column c)) := by
    let addr := start.added ((nat c.val).multiplied cnt)
    have code : Poly (fun q => Bits.short (w q) (incidenceBase (L q) (s q*(S.steps+1)) (count B (s q)) c)) := addr.write width
    convert code using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    rw [lastDirectory,packed_column]
    exact encoded_short _ _
  have ip : Poly (fun q => tally (s q)) := ix
  have cp : Poly (fun q => tally (count B (s q))) := paid
  exact (ip.pair cp).pair ((column 5).pair (column 4))

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalBanks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering both terminal graph columns from the descriptor's actual write log -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget
open DescriptorSpace PairSimulation LocalHistory TraversalRoles TraversalRows TerminalWords
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory

/-- A single polynomial-time tape readout of a descriptor log yields the
outgoing widths and the inverse slot directory. The proof applies only
terminal storage obligations, so it also handles colliding final memories. -/
theorem banks_program : ∃ eval : LogQuery → Banks, Poly eval ∧ ∀ (volume : Tally),
    let s := index (4*stepSize B) volume.length
    let u := stepSize B*s
    let n := scale B s
    let w := CursorBounds.wordBits 1 n
    let base := entryMemory B (3*u) u n s w
    ∀ {a g : ℕ} (Y : State a g) (log : CallProgram.Stores w),
      count B s = TerminalPrefix.arcCount Y → TerminalPrefix.arcCount Y ≤ 2^w →
      Y.totalWidth ≤ volume.length → Y.totalWidth < 2^w →
      (lastDirectory B s w).ActualColumns Y (memory base log) →
      eval (volume,writes log) = (widths Y,inverse Y) := by
  obtain ⟨read,hr,spec⟩ := descriptor_memory_program B
  let rd (q : LogQuery × Bits.Word) := read ((q.1.1,q.2),q.1.2)
  have rdp : Poly rd := (((Easy.fst.compose Easy.fst).pair Easy.snd).pair (Easy.fst.compose Easy.snd)).poly.compose hr
  let D (q : LogQuery) := data B q.1
  let ctx (q : LogQuery) : LogQuery := ((D q).1.1,q.2)
  let one (width : Bool) (q : LogQuery) :=
    scan rd (((ctx q, bif width then (D q).2.1 else (D q).2.2), bif width then q.1 else (D q).1.2),(D q).1.2)
  have dp : Poly D := Easy.fst.poly.compose (data_poly B)
  have cp : Poly ctx := dp.fstCompose.fstCompose.pair Easy.snd.poly
  have program (b : Bool) : Poly (one b) := by
    cases b with
    | true => exact (((cp.pair dp.sndCompose.fstCompose).pair Easy.fst.poly).pair dp.fstCompose.sndCompose).compose (scan_poly rd rdp)
    | false => exact (((cp.pair dp.sndCompose.sndCompose).pair dp.fstCompose.sndCompose).pair dp.fstCompose.sndCompose).compose (scan_poly rd rdp)
  refine ⟨fun q => (one true q,one false q),(program true).pair (program false),?_⟩
  intro volume s u n w base a g Y log size fit cap word cols
  let ctx' : LogQuery := (tally s,writes log)
  have rdval (h : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) : Bits.value (rd (ctx',wordBits h)) = (memory base log h.val).val :=
    (congrArg Bits.value (spec s log h)).trans (value_native _)
  apply Prod.ext
  · change scan rd (((ctx',wordBits (lastDirectory B s w).width),volume),tally (count B s)) = _
    rw [size,← recover_tally volume]
    exact scan_widths rd Y _ ctx' _ rdval cols volume.length cap word
  · change scan rd (((ctx',wordBits (lastDirectory B s w).actualIn),tally (count B s)),tally (count B s)) = _
    rw [size]
    exact scan_inverse rd Y _ ctx' _ rdval cols fit

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A physical candidate for the outer and shared-wire searches -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget TerminalWords
noncomputable section

private theorem withBanks_poly (banks : LogQuery → Banks) (hb : Poly banks) : Poly (withBanks banks) := by
  let X := SharedQuery × WriteBytes
  have b : Poly (fun q : X => banks (q.1.1.1,q.2)) :=
    ((((Easy.fst.compose Easy.fst).compose Easy.fst).pair Easy.snd).poly).compose hb
  have payload := ((b.fstCompose.compose Easy.flatten.poly).pair (Easy.fst.compose Easy.snd).poly).compose unpack_poly
  have fields := Easy.snd.poly.pair b
  have pack : Poly (fun q : X × Bits.Word => some ((q.1.2,banks (q.1.1.1.1,q.1.2)),q.2)) :=
    ((Easy.fst.poly.compose fields).pair Easy.snd.poly).compose Easy.some.poly
  convert bind_poly [] payload pack using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  dsimp only [withBanks]
  cases unpack ((banks (q.1.1.1,q.2)).1.flatten,q.1.2) <;> rfl

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] BlockProgram.script OnlineWorkspace.table source scale entryMemory

/-- The two binary candidates and unary volume suffice for a uniform
polynomial-time tape program. Each successful readout includes the
bounded binary payload, its graph columns, and its descriptor history. -/
theorem shared_program_oai :
    ∃ (banks : LogQuery → Banks) (eval : SharedQuery → Option SharedData), Poly banks ∧ Poly eval ∧
    ∀ volume : Tally,
      let s := index (4*stepSize B) volume.length
      let u := stepSize B*s
      let n := scale B s
      let w := CursorBounds.wordBits 1 n
      let m := entryMemory B (3*u) u n s w
      let P := OnlineWorkspace.program (BlockProgram.script B).plan (fun _ : Fin 11 => (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
      (∀ outer inner, eval ((volume,outer),inner) = (replay P (n+24) (some 0) m outer).bind
        (fun rs => withBanks banks (((volume,outer),inner),writes (CallProgram.storeEvents [] (eventLog rs))))) ∧
      (∀ {a g : ℕ} (Y : State a g) (log : CallProgram.Stores w),
        count B s = PairSimulation.TerminalPrefix.arcCount Y → PairSimulation.TerminalPrefix.arcCount Y ≤ 2^w →
        Y.totalWidth ≤ volume.length → Y.totalWidth < 2^w → (lastDirectory B s w).ActualColumns Y (memory m log) →
        banks (volume,writes log) = (widths Y,inverse Y)) := by
  obtain ⟨banks,hb,read⟩ := banks_program B
  obtain ⟨run,hr,execute⟩ := descriptor_program B
  let eval (q : SharedQuery) := (run q.1).bind (fun log => withBanks banks (q,log))
  refine ⟨banks,eval,hb,bind_poly [] (Easy.fst.poly.compose hr) (withBanks_poly banks hb),?_⟩
  intro volume s u n w m P
  refine ⟨?_,read volume⟩
  intro outer inner
  change (run (volume,outer)).bind _ = _
  rw [execute]
  change ((replay P (n+24) (some 0) m outer).map _).bind _ = _
  cases replay P (n+24) (some 0) m outer <;> rfl

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.NativeGrid.shared_program_oai := @OAI.Computability.MultitapeWeakETH.NativeGrid.shared_program_oai
