-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.NativeGrid.factorEval_poly
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:42:44.399312+00:00
-- url     : https://prove2.me/submissions/e80ef191-5a4c-4151-a2c3-b04e12734595

import Lean.Elab.Tactic.Omega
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
import Mathlib.Algebra.Order.Archimedean.Basic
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
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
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
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.MinMax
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
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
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
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Definitions.hex_81.hex_88.Def_OAIQ684E012
import Definitions.hex_d0.hex_1a.Def_OAIQ684E013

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
-- module Solutions.OAIQ684.MultitapeWeakETH_FrameDecoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

private theorem zeros_poly : Poly zeros := by
  have empty : Easy (List.isEmpty (α := Bool)) := by
    convert Easy.listCase (X:=Bool) true (Easy.const false) using 1
    all_goals try with_reducible_and_instances rfl
    funext xs
    cases xs <;> rfl
  exact (Poly.filter id Poly.identity).compose empty.poly

end OAI.Computability.MultitapeWeakETH.FrameProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gathering the two ends of the terminal wires from a shared assignment -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code VPVNP Compression PairSimulation TerminalGatherGeometry
noncomputable section

theorem slice_poly : Poly slice := by
  have ws : Easy (fun q : Fields × Tally => q.1.1) := Easy.fst.compose Easy.fst
  have start := (easy_cut (Easy.snd.pair ws)).fstCompose.compose Easy.flatten
  have bit : Easy (fun q : Fields × Tally => q.1.2) := Easy.fst.compose Easy.snd
  have rest := (easy_cut (start.pair bit)).sndCompose
  have len := (ws.pair Easy.snd).compose (Iter.facile [])
  exact (easy_cut (len.pair rest)).fstCompose.poly

theorem gather_poly : Poly gather :=
  (Poly.push ([],[]) [] slice_poly).compose Easy.flatten.poly

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing the actual endpoint slots of a terminal vertex -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation
open TerminalGatherGeometry LocalHistory
noncomputable section

theorem slots_poly : Poly slots := by
  have start : Poly (fun q : SlotQuery => q.1.1) := (Easy.fst.compose Easy.fst).poly
  have degree : Poly (fun q : SlotQuery => q.1.2) := (Easy.fst.compose Easy.snd).poly
  have add : Poly (fun p : Tally × Tally => p.1 ++ p.2) := Easy.fst.poly.app Easy.snd.poly
  have out := (start.pair (degree.compose Iter.poly_line)).compose (Poly.push [] [] add)
  exact out.app ((Easy.snd.poly.pair out).compose (Poly.push [] [] (Iter.facile []).poly))

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_VisitedTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Passive absolute-coordinate instrumentation for the primitive machine.
The interval on every tape includes its initial input cells and every visited
head coordinate. The instrumentation never changes a primitive transition. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

open OAI.Algorithms.SubexponentialSAT.Computation
open scoped BigOperators

@[simp] theorem LocatedCfg.monitor_config {machine : PrimitiveMachine}
    (c : LocatedCfg machine) (config : machine.Cfg) :
    (c.monitor config).config = config := by
  cases hs : c.config.state with
  | inl answer => simp [LocatedCfg.monitor, hs]
  | inr q =>
      cases ht : machine.transition q (c.config.tapes (machine.scan q)).head with
      | inl answer => simp [LocatedCfg.monitor, hs, ht]
      | inr result =>
          obtain ⟨next, action⟩ := result
          simp [LocatedCfg.monitor, hs, ht]


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Depth-first tape traversal of the placed child packets in a local witness -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code

private theorem data_poly {A : Type} [Codec A] [Inhabited A] : Poly (data? (A:=A)) :=
  (NearSquareRoot.PhaseTable.easyOption default id Easy.identity).poly

private theorem present_poly {A : Type} [Codec A] : Poly (present (A:=A)) :=
  (NearSquareRoot.PhaseTable.easyOption false _ (Easy.const true)).poly

variable {D : Type} (visit : Visit D)

theorem tick_poly [Codec D] (h : Poly visit) : Poly (tick visit) := by
  have st : Poly (fun q : D × Option Store => data? q.2) := Easy.snd.poly.compose data_poly
  have pending := st.fstCompose.fstCompose
  have hd : Poly first := (Easy.listCase default Easy.fst).poly
  have tl : Poly rest := (Easy.listCase [] Easy.snd).poly
  have nil : Poly empty := (Easy.listCase true (Easy.const false)).poly
  have called := ((Easy.fst.poly.pair (pending.compose hd)).pair st.fstCompose.sndCompose).compose h
  have a := called.compose data_poly
  have result := (((a.fstCompose.fstCompose.app (pending.compose tl)).pair a.fstCompose.sndCompose).pair
    (st.sndCompose.app a.sndCompose)).compose Easy.some.poly
  exact Poly.choose (Easy.snd.poly.compose present_poly)
    (Poly.choose (pending.compose nil) Easy.snd.poly (Poly.choose (called.compose present_poly) result (Code.Poly.const none)))
    (Code.Poly.const none)

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform space and fuel cutoffs for the private witness traversal -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data?)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data_poly)

private theorem fits_poly : Poly fits := by
  have test : Easy (fun xs : Tally => xs.isEmpty) := by
    convert Easy.listCase (X:=Unit) true (Easy.const false) using 1
    all_goals try with_reducible_and_instances rfl
    funext xs; cases xs <;> rfl
  exact ((easy_cut Easy.identity).compose Easy.snd).poly.compose test.poly

private theorem fits_iff (cap n : Tally) : fits (cap,n) = true ↔ n.length ≤ cap.length := by
  simp [fits,cutLists,List.isEmpty_iff]

theorem clip_poly : Poly clip :=
  Poly.choose ((Easy.fst.poly.pair (Easy.snd.poly.compose (data_poly.compose stored.program))).compose fits_poly)
    Easy.snd.poly (Code.Poly.const none)

theorem clip_size (cap : Tally) (q : Option Store) : size (clip (cap,q)) ≤ cap.length+2 := by
  unfold clip
  cases h : fits (cap,stored.count (data? q))
  · simp
  · have bound := (fits_iff _ _).mp h
    cases q with
    | none => simp
    | some v =>
      change (stored.count v).length ≤ cap.length at bound
      rw [stored.length] at bound
      simpa only [Bool.cond_true,size_some] using Nat.add_le_add_right bound 2

variable {D : Type} [Codec D] (visit : Visit D)

private theorem clockStep_poly (h : Poly visit) : Poly (clockStep visit) :=
  Easy.fst.poly.pair (((Easy.fst.compose Easy.snd).poly.pair
    (((Easy.fst.compose Easy.fst).pair Easy.snd).poly.compose (tick_poly visit h))).compose clip_poly)

/-- Uniform polynomial bit time on every encoded candidate, including histories
that try to create more pending jobs or coefficient names than the budget allows. -/
theorem clockRun_poly (h : Poly visit) : Poly (clockRun visit) := by
  have fuel : Dom (size (X:=Tally × ClockState D)) (fun p : Tally × ClockState D => p.1.length) := (Dom.base _).mono (fun p => by
    rw [size_prod,size_tally]; omega)
  have context (p : ClockState D) (j : ℕ) : ((clockStep visit)^[j] p).1 = p.1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih
  have reachable (p : Tally × ClockState D) (j : ℕ) : size ((clockStep visit)^[j] p.2) ≤ 3*(size p+1) := by
    cases j with
    | zero => change size p.2 ≤ _; simp only [size_prod]; omega
    | succ j =>
      let prev := (clockStep visit)^[j] p.2
      have same : prev.1 = p.2.1 := context p.2 j
      rw [Function.iterate_succ_apply']
      change size (prev.1,clip (prev.1.2,tick visit (prev.1.1,prev.2))) ≤ _
      have bound := clip_size prev.1.2 (tick visit (prev.1.1,prev.2))
      rw [size_prod,same]
      rw [same] at bound
      simp only [size_prod,size_tally] at *
      omega
  have run := bounded_iteration size (fun p : Tally × ClockState D => p.1.length) Prod.snd (clockStep visit) (clockStep_poly visit h)
    fuel 3 1 (fun p j _ => by simpa only [pow_one] using reachable p j)
  unfold Code.Poly clockRun
  simpa only [recover_tally,Prod.mk.eta] using run

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkResult
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Acceptance of the polynomially clocked witness traversal -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data?)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data_poly)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (present)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (present_poly)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (empty)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (fits)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (stored)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (Meter.count)

variable {D : Type} (visit : Visit D) (ctx : D) (cap : Tally)

private theorem finish_poly : Poly finish := by
  have emp : Poly empty := (Easy.listCase true (Easy.const false)).poly
  exact Poly.choose present_poly
    (Poly.choose (data_poly.fstCompose.fstCompose.compose emp)
      ((data_poly.fstCompose.sndCompose.pair data_poly.sndCompose).compose Easy.some.poly) (Code.Poly.const none))
    (Code.Poly.const none)

theorem evaluate_poly [Codec D] (h : Poly visit) : Poly (evaluate visit) :=
  (clockRun_poly visit h).sndCompose.compose finish_poly

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_GuardedHistory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preserving all valid private codes under a uniform local size cutoff -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation NetworkKernel
open LocalHistory NodeArguments TraversalRows WitnessWalk DyadicBudget
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) {f : B.Entry → R} {hf : B.IsSolution f}

theorem visitRoom_poly (B : S.Templates) : Poly (visitRoom B) := by
  let reg : Strip.Regime VisitContext := ⟨size,send,Dom.base _⟩
  have n : Staff.Realizes reg (fun q => q.1.1.length) := by
    change Poly (fun q : VisitContext => tally q.1.1.length)
    simpa only [recover_tally] using (show Poly (fun q : VisitContext => q.1.1) by fun_prop)
  let t := (Staff.Realizes.fix (2^(4*stepSize B))).times n
  have s : Staff.Realizes reg (fun q => (2^(4*stepSize B)*q.1.1.length)^4) := by
    convert (t.times t).times (t.times t) using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    ring
  let packet := ((Staff.Realizes.fix 2).times ((((Staff.Realizes.fix (S.steps+1)).times s).plus s).plus
    (((Staff.Realizes.fix 2).times s).times s))).plus (Staff.Realizes.fix 5)
  exact (((packet.plus (.fix 1)).times (.fix (B.recordLimit+1))).plus (.fix 5))

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryEvaluator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing the full private site reader on bit tapes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NodeArguments WitnessWalk DyadicBudget NetworkKernel
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates) (hist : ℕ)

private theorem fixed_pow {f : PrivateQuery → ℕ} (input : Staff.Realizes reg f) (d : ℕ) :
    Staff.Realizes reg (fun q => f q ^ d) := by
  induction d with
  | zero => exact (by simpa only [pow_zero] using Staff.Realizes.fix (r:=reg) 1)
  | succ d ih => simpa only [pow_succ] using ih.times input

theorem siteEval_poly {visit : Visit VisitContext} (h : Poly visit) : Poly (siteEval B hist visit) := by
  have vol : Staff.Realizes reg (fun q => q.1.1.1.1.length) := by
    change Poly (fun q : PrivateQuery => tally q.1.1.1.1.length)
    simpa only [recover_tally] using (show Poly (fun q : PrivateQuery => q.1.1.1.1) by fun_prop)
  have fuel : Staff.Realizes reg (fun q => visitFuel B q.1.1.1.1.length) :=
    fixed_pow ((Staff.Realizes.fix (2^(4*stepSize B))).times vol) _
  have ctx : Poly (fun q : PrivateQuery => q.1.1) := by fun_prop
  have room : Staff.Realizes reg (fun q => (visitRoom B q.1.1).length) := by
    change Poly (fun q : PrivateQuery => tally (visitRoom B q.1.1).length)
    simpa only [recover_tally] using ctx.compose (visitRoom_poly B)
  have len : Staff.Realizes reg (fun q => q.2.length) := by
    change Poly (fun q : PrivateQuery => tally q.2.length)
    convert (Easy.ruler (Easy.snd (X:=VisitContext × Job) (Y:=Bits.Word))).poly using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    rw [← ruler_length q.2,recover_tally]
  have bound : Staff.Realizes reg (fun q => cap B hist q.1.1 q.2) :=
    (((((room.plus (.fix 1)).times fuel).plus ((Staff.Realizes.fix 2).times len)).plus
      ((Staff.Realizes.fix (2*hist+2)).times vol)).plus (.fix 5))
  have clock : Poly (fun q : PrivateQuery => tally (visitFuel B q.1.1.1.1.length)) := fuel
  have space : Poly (fun q : PrivateQuery => tally (cap B hist q.1.1 q.2)) := bound
  have singleton : Poly (fun q : PrivateQuery => [q.1.2]) :=
    ((show Poly (fun q : PrivateQuery => q.1.2) by fun_prop).pair (Code.Poly.const [])).compose Poly.cons
  have store := (((singleton.pair Easy.snd.poly).pair (Code.Poly.const ([] : List Tally))).compose Easy.some.poly)
  exact (clock.pair ((ctx.pair space).pair store)).compose (evaluate_poly _ h)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PrivateCandidate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a terminal factor from a shared assignment and a padded private word -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NodeArguments WitnessWalk DyadicBudget NetworkKernel TerminalWords TerminalGatherGeometry
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros_poly)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical
noncomputable section

private theorem padding_poly : Poly padding :=
  Poly.choose (Easy.fst.poly.compose zeros_poly) (Easy.snd.compose Easy.some).poly (Code.Poly.const none)

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

private theorem prepare_poly : Poly (prepareJob B) := by
  let reg := (⟨size,send,Dom.base _⟩ : Strip.Regime SiteQuery)
  have pos : Staff.Realizes reg (fun q => q.2.length) := by
    change Poly (fun q : SiteQuery => tally q.2.length)
    simpa only [recover_tally] using (show Poly (fun q : SiteQuery => q.2) by fun_prop)
  have idx : Staff.Realizes reg (fun q => gridIndex B q.1.1.1) :=
    (show Poly (fun q : SiteQuery => q.1.1.1) by fun_prop).compose
      (show Poly (fun v : Tally => tally (gridIndex B v)) from CNFNetwork.SyntaxProgram.index_program _)
  have layer : Poly (fun q : SiteQuery => tally (gridIndex B q.1.1.1*(S.steps+1))) := idx.times (.fix _)
  have first : Poly (fun q : SiteQuery => tally (q.2.length*(2^S.degreeExponent 0))) := pos.times (.fix _)
  let cols := (((first.pair (Code.Poly.const (tally (2^S.degreeExponent 0)))).pair (show Poly (fun q : SiteQuery => q.1.2.1.2.2) by fun_prop))).compose slots_poly
  let data := (show Poly (fun q : SiteQuery => (q.1.2.1.2.1,q.1.2.2)) by fun_prop)
  let ctx := (show Poly (fun q : SiteQuery => (q.1.1,q.1.2.1.1)) by fun_prop)
  exact ctx.pair ((layer.pair Easy.snd.poly).pair ((data.pair cols).compose gather_poly))

theorem factorEval_poly_oai (hist : ℕ) {visit : Visit VisitContext} (h : Poly visit) : Poly (factorEval B hist visit) :=
  bind_poly ([],[]) ((((Easy.fst.poly.compose (prepare_poly B)).pair Easy.snd.poly).compose (siteEval_poly B hist h)))
    (Easy.snd.poly.compose padding_poly)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.NativeGrid.factorEval_poly_oai := @OAI.Computability.MultitapeWeakETH.NativeGrid.factorEval_poly_oai
