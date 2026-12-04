-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.SparsePreparation.split_program
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:58:32.601393+00:00
-- url     : https://prove2.me/submissions/113c5b19-7e49-4369-adef-0b3df64159c1

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.CastCard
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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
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
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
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
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016
import Theorems.hex_d7.hex_69.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLogSpace_DisjointReuse_DisjointBranchProgram_program_runsIn_q684
import Theorems.hex_33.hex_bc.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityProgram_Selector_command_eval_q684

section
-- module Solutions.OAIQ684.SubexponentialSAT_Encoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# An explicit binary encoding of finite CNF formulas

Numeric fields are unary on the binary alphabet: `n` is `n` true bits and
one false bit. Lists use an explicit escape frame, and both levels of finite
sets are sorted before encoding. No enumeration of semantic truth values or
noncomputable choice participates in the encoding.
-/

namespace SubexponentialSAT.Encoding

theorem encodeNat_injective : Function.Injective encodeNat := by
  intro n m h
  have hr := congrArg (fun bits => readNat (bits ++ [])) h
  simpa using hr

end SubexponentialSAT.Encoding

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_Computation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Measured machine execution for the candidate SAT theorem

The definitions here use the transition semantics of mathlib's finite TM2 machines.
A bound is accompanied by an actual execution certificate; no cost is assigned to
an arbitrary mathematical function. TM2 counts executions of finite statements.
Each fixed statement contains finitely many primitive stack operations.
-/

namespace SubexponentialSAT.Computation

universe u v w

namespace Trace

variable {α : Type u} {step : α → Option α} {n m : ℕ} {a b c : α}

theorem iterate (h : Trace step n a b) :
    (fun s : Option α => s.bind step)^[n] (some a) = some b := by
  induction h with
  | refl => rfl
  | cons hs ht ih =>
      simpa only [Function.iterate_succ_apply, Option.bind_some, hs] using ih

theorem of_iterate
    (h : (fun s : Option α => s.bind step)^[n] (some a) = some b) :
    Trace step n a b := by
  induction n generalizing a with
  | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst b
      exact .refl a
  | succ n ih =>
      cases hs : step a with
      | none =>
          have hn :
              (fun s : Option α => s.bind step)^[n] none = none :=
            Function.iterate_fixed rfl n
          simp only [Function.iterate_succ_apply, Option.bind_some, hs, hn] at h
          cases h
      | some a' =>
          apply Trace.cons hs
          apply ih
          simpa only [Function.iterate_succ_apply, Option.bind_some, hs] using h

theorem trans (h₁ : Trace step n a b) (h₂ : Trace step m b c) :
    Trace step (n + m) a c := by
  apply of_iterate
  rw [Nat.add_comm, Function.iterate_add_apply, h₁.iterate, h₂.iterate]

end Trace

end SubexponentialSAT.Computation

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BitProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A first-order finite program language. Unbounded data lives only in Boolean
stacks; every register is one bit and all control labels are fixed finite data. -/

namespace SubexponentialSAT.BitProgram

theorem step_code {r s l : ℕ} (p : Program r s l) (c : Cfg r s l)
    (label : Fin l) (instr : Instr r s l) (hp : c.pc = some label)
    (hc : p.code label = instr) : step p c = some (execInstr instr c) := by
  simp [step, hp, hc]

theorem readRegs_value {r : ℕ} (regs : Fin r → Bool)
    (value present : Fin r) (top : Option Bool) (h : value ≠ present) :
    readRegs regs value present top value = top.getD false := by
  simp [readRegs, h]

end SubexponentialSAT.BitProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramLinking
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Finite program relocation and linking

Every linked block is an instruction table inside one finite program.  A block's
halt can be replaced by a jump to a caller-specified continuation.  The proofs
below transfer actual instruction traces, including that final instruction, and
preserve all ambient registers and stacks outside the block's assigned ports.

The finite sizes and maps are fixed when the linked program is constructed; they
do not inspect the unbounded input stacks.
-/

namespace SubexponentialSAT.ProgramLinking

open BitProgram

variable {r s l R S L : ℕ}

theorem extend_update {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (g : α → γ) (base : β → γ)
    (a : α) (value : γ) :
    Function.extend f (Function.update g a value) base =
      Function.update (Function.extend f g base) (f a) value := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨x, rfl⟩ := hb
    simp only [hf.extend_apply, Function.update_apply, hf.eq_iff]
  · have hne : b ≠ f a := by
      intro h
      exact hb ⟨a, h.symm⟩
    simp only [Function.extend_apply' _ _ _ hb, Function.update_of_ne hne]

theorem embedCfg_register_frame (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (label : Fin l → Fin L)
    (returnPc : Option (Fin L)) (frame : Cfg R S L) (c : Cfg r s l)
    (a : Fin R) (ha : ¬ ∃ b, register b = a) :
    (embedCfg register stack label returnPc frame c).regs a = frame.regs a :=
  Function.extend_apply' _ _ _ ha

theorem embedCfg_stack_frame (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (label : Fin l → Fin L)
    (returnPc : Option (Fin L)) (frame : Cfg R S L) (c : Cfg r s l)
    (a : Fin S) (ha : ¬ ∃ b, stack b = a) :
    (embedCfg register stack label returnPc frame c).stacks a = frame.stacks a :=
  Function.extend_apply' _ _ _ ha

/-- Relocation commutes with every instruction, even when read value/presence
registers alias.  Injective port maps preserve exactly the source aliases. -/
theorem execInstr_relocate (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (instr : Instr r s l) (c : Cfg r s l) :
    execInstr (relocateInstr register stack label returnPc instr)
        (embedCfg register stack label returnPc frame c) =
      embedCfg register stack label returnPc frame (execInstr instr c) := by
  cases instr <;> cases returnPc <;>
    simp [relocateInstr, execInstr, embedCfg, relocatePc, readRegs,
      hregister.extend_apply, hstack.extend_apply,
      extend_update hregister, extend_update hstack, apply_ite]
  all_goals split <;> simp_all

theorem relocate_step_at (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {c c' : Cfg r s l}
    (hcode : ∀ pc, c.pc = some pc →
      q.code (label pc) = relocateInstr register stack label returnPc (p.code pc))
    (hstep : step p c = some c') :
    step q (embedCfg register stack label returnPc frame c) =
      some (embedCfg register stack label returnPc frame c') := by
  cases hpc : c.pc with
  | none => simp [step, hpc] at hstep
  | some pc =>
      have hc' : execInstr (p.code pc) c = c' := by
        simpa [step, hpc] using hstep
      simp only [step, embedCfg, hpc, relocatePc, Option.map_some]
      rw [hcode pc hpc]
      change some (execInstr (relocateInstr register stack label returnPc (p.code pc))
        (embedCfg register stack label returnPc frame c)) = _
      rw [execInstr_relocate register stack label returnPc frame hregister hstack, hc']
      rfl

theorem relocate_step (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : CodeEmbedding p q register stack label returnPc)
    {c c' : Cfg r s l} (hstep : step p c = some c') :
    step q (embedCfg register stack label returnPc frame c) =
      some (embedCfg register stack label returnPc frame c') :=
  relocate_step_at p q register stack label returnPc frame hregister hstack
    (fun pc _ => hcode pc) hstep

/-- Complete block traces transfer with exactly the same number of steps.
In particular a source halt is the target's actual return-jump instruction. -/
theorem relocate_trace (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : CodeEmbedding p q register stack label returnPc)
    {steps : ℕ} {c c' : Cfg r s l} (htrace : Trace p steps c c') :
    Trace q steps (embedCfg register stack label returnPc frame c)
      (embedCfg register stack label returnPc frame c') := by
  induction htrace with
  | refl c => exact .refl _
  | cons hs ht ih =>
      exact .cons
        (relocate_step p q register stack label returnPc frame hregister hstack hcode hs) ih

theorem liftProgram_trace (p : Program r s l) (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (frame : Cfg R S l)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {n : ℕ} {a b : Cfg r s l} (h : Trace p n a b) :
    Trace (liftProgram p register stack) n
      (embedCfg register stack id none frame a) (embedCfg register stack id none frame b) :=
  relocate_trace p _ register stack id none frame hregister hstack (fun _ => rfl) h

/-! ## Concrete disjoint linking -/

theorem linkInto_leftCode {r' s' m : ℕ} (p : Program r s l) (q : Program r' s' m)
    (registerP : Fin r → Fin R) (stackP : Fin s → Fin S)
    (registerQ : Fin r' → Fin R) (stackQ : Fin s' → Fin S) :
    CodeEmbedding p (linkInto p q registerP stackP registerQ stackQ)
      registerP stackP (Fin.castAdd m) (some (Fin.natAdd l q.entry)) := by
  intro pc
  simp []

theorem linkInto_rightCode {r' s' m : ℕ} (p : Program r s l) (q : Program r' s' m)
    (registerP : Fin r → Fin R) (stackP : Fin s → Fin S)
    (registerQ : Fin r' → Fin R) (stackQ : Fin s' → Fin S) :
    CodeEmbedding q (linkInto p q registerP stackP registerQ stackQ)
      registerQ stackQ (Fin.natAdd l) none := by
  intro pc
  simp []

theorem link_left_trace {m : ℕ} (p : Program r s l) (q : Program r s m)
    {n : ℕ} {a b : Cfg r s l} (h : Trace p n a b) :
    Trace (link p q) n
      (relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) a)
      (relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) b) := by
  let frame := relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) a
  simpa only [embedCfg_id] using
    relocate_trace p (link p q) id id (Fin.castAdd m)
      (some (Fin.natAdd l q.entry)) frame Function.injective_id Function.injective_id
      (linkInto_leftCode p q id id id id) h

theorem link_right_trace {m : ℕ} (p : Program r s l) (q : Program r s m)
    {n : ℕ} {a b : Cfg r s m} (h : Trace q n a b) :
    Trace (link p q) n
      (relabelCfg (Fin.natAdd l) none a) (relabelCfg (Fin.natAdd l) none b) := by
  let frame := relabelCfg (Fin.natAdd l) none a
  simpa only [embedCfg_id] using
    relocate_trace q (link p q) id id (Fin.natAdd l) none frame
      Function.injective_id Function.injective_id (linkInto_rightCode p q id id id id) h

/-- No dispatcher or subroutine oracle is added: the replaced halt itself is
the one-step return jump, so the composed trace length is exactly the sum. -/
theorem link_trace {m : ℕ} (p : Program r s l) (q : Program r s m)
    {n₁ n₂ : ℕ} {a b : Cfg r s l} {c : Cfg r s m}
    (hp : Trace p n₁ a b) (hb : b.pc = none)
    (hq : Trace q n₂ (enter q b) c) :
    Trace (link p q) (n₁ + n₂)
      (relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) a)
      (relabelCfg (Fin.natAdd l) none c) := by
  have boundary : relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) b =
      relabelCfg (Fin.natAdd l) none (enter q b) := by
    simp [relabelCfg, relocatePc, hb]
  have hp' := link_left_trace p q hp
  rw [boundary] at hp'
  exact hp'.trans (link_right_trace p q hq)

end SubexponentialSAT.ProgramLinking

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StructuredProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Structured programs compiled to finite bit instruction tables

The syntax has no unbounded natural-number registers or semantic-function
instructions. All data operations are the concrete Boolean-register and stack
instructions of BitProgram. Loops inspect a Boolean register, and changing data
never changes the finite generated instruction table.
-/

namespace SubexponentialSAT.StructuredProgram

open SubexponentialSAT.BitProgram

namespace Atom

theorem exec_instr {r s l : ℕ} (a : Atom r s) (d : State r s)
    (pc : Option (Fin l)) (next : Fin l) :
    execInstr (a.instr next) (d.withPC pc) = (a.eval d).withPC (some next) := by
  cases a <;> rfl

end Atom

/-- The compiler correctness statement is about the actual BitProgram step.
The local table-agreement premise is discharged by the whole-program compiler. -/
theorem eval_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) :
    ∀ {l : ℕ} (p : Program r s l) (embed : Site c → Fin l) (exit : Fin l),
    (∀ q, p.code (embed q) = code c embed exit q) →
    Trace p n (a.withPC (some (entry c embed exit))) (b.withPC (some exit)) := by
  induction h with
  | skip d =>
      intro l p embed exit hcode
      exact .refl _
  | atom op d =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      rw [← Atom.exec_instr op d (some (entry (.atom op) embed exit)) exit]
      exact step_code p _ (embed ()) (op.instr exit) rfl (hcode ())
  | @seq first second n m a b c hf hs ihf ihs =>
      intro l p embed exit hcode
      exact (ihf p (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit)
        (fun q => hcode (.inl q))).trans
        (ihs p (embed ∘ Sum.inr) exit (fun q => hcode (.inr q)))
  | @ite_true test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inl q))) exit (fun q => hcode (some (.inl q))))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @ite_false test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inr q))) exit (fun q => hcode (some (.inr q))))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_false test body a ht =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_true test body n m a b c ht hb hw ihb ihw =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        ((ihb p (embed ∘ some) (embed none) (fun q => hcode (some q))).trans
          (ihw p embed exit hcode))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]

end SubexponentialSAT.StructuredProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StructuredCalls
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Structured invocation of existing finite bit programs

A call contains a fixed finite instruction table. Its execution premise is an
actual trace of that table, rather than a semantic or cost oracle. Compilation
relocates all its instructions and replaces each halt by a return jump. Thus
arbitrary cyclic subroutines can occur inside structured loops without manually
assigning global labels.
-/

namespace SubexponentialSAT.StructuredCalls

open SubexponentialSAT.BitProgram

/-- Exact execution preservation, proved with the concrete subroutine linker
in the call case. -/
theorem eval_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) :
    ∀ {l : ℕ} (p : Program r s l) (embed : Site c → Fin l) (exit : Fin l),
    (∀ q, p.code (embed q) = code c embed exit q) →
    Trace p n (a.withPC (some (entry c embed exit))) (b.withPC (some exit)) := by
  induction h with
  | base he =>
      intro l p embed exit hcode
      exact StructuredProgram.eval_trace he p embed exit hcode
  | @call labels routine n a b ht =>
      intro l p embed exit hcode
      have hrun := ProgramLinking.relocate_trace routine p id id embed (some exit)
        (a.withPC (some (embed routine.entry))) Function.injective_id Function.injective_id
        hcode ht
      simpa [ProgramLinking.embedCfg, ProgramLinking.relocatePc,
        StructuredProgram.State.withPC, entry] using hrun
  | @seq first second n m a b c hf hs ihf ihs =>
      intro l p embed exit hcode
      exact (ihf p (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit)
        (fun q => hcode (.inl q))).trans
        (ihs p (embed ∘ Sum.inr) exit (fun q => hcode (.inr q)))
  | @ite_true test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inl q))) exit (fun q => hcode (some (.inl q))))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @ite_false test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inr q))) exit (fun q => hcode (some (.inr q))))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_false test body a ht =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_true test body n m a b c ht hb hw ihb ihw =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        ((ihb p (embed ∘ some) (embed none) (fun q => hcode (some q))).trans
          (ihw p embed exit hcode))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]

theorem compiled_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) (inputStack outputStack : Fin s) :
    Trace (compiled c inputStack outputStack) n
      (a.withPC (some (compiled c inputStack outputStack).entry))
      (b.withPC (some (exitAddress c))) :=
  eval_trace h _ _ _ (compiled_site c inputStack outputStack)

theorem compiled_halt_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) (inputStack outputStack : Fin s) :
    Trace (compiled c inputStack outputStack) (n + 1)
      (a.withPC (some (compiled c inputStack outputStack).entry)) (b.withPC none) := by
  apply (compiled_trace h inputStack outputStack).trans
  refine .cons ?_ (.refl _)
  rw [step]
  simp only [StructuredProgram.State.withPC, Option.map_some]
  rw [compiled_exit]
  rfl

theorem embedState_register {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hinj : Function.Injective register) (i : Fin r) :
    (embedState register stack frame d).regs (register i) = d.regs i :=
  hinj.extend_apply _ _ _

theorem embedState_stack {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hinj : Function.Injective stack) (i : Fin s) :
    (embedState register stack frame d).stacks (stack i) = d.stacks i :=
  hinj.extend_apply _ _ _

theorem embedState_stack_frame {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s) (i : Fin S)
    (hi : ¬ ∃ j, stack j = i) :
    (embedState register stack frame d).stacks i = frame.stacks i :=
  Function.extend_apply' _ _ _ hi

/-- Invoke an existing smaller program using fixed injective port assignments.
Its exact trace count is retained, and all unassigned caller data is framed. -/
theorem eval_call_lifted {r s l R S : ℕ} (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (frame : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {n : ℕ} {a b : State r s}
    (h : Trace p n (a.withPC (some p.entry)) (b.withPC none)) :
    Eval (.call (ProgramLinking.liftProgram p register stack)) n
      (embedState register stack frame a) (embedState register stack frame b) := by
  apply Eval.call
  simpa [ProgramLinking.embedCfg, ProgramLinking.relocatePc, embedState,
    StructuredProgram.State.withPC, ProgramLinking.liftProgram] using
    ProgramLinking.liftProgram_trace p register stack (frame.withPC none) hregister hstack h

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BitInterpreter
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calling bounded disjoint-sparsification routines on tree-encoded stacks -/

namespace OAI.Computability.MultitapeWeakETH.BitInterpreter

open IntegerMultiplication.Code StackInterpreter Algorithms.SubexponentialSAT BitProgram
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (top_easy)
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (size_modify)
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (ordinal)
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (pop_easy)
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (popBits)
open scoped Classical
noncomputable section

variable {r s l : ℕ}

private theorem dispatch_poly (i : Instr r s l) (bits : Fin r → Bool) : Poly (dispatch i bits) := by
  have top (j : Instr r s l) (k : Fin s) := ((get_easy k).compose top_easy).compose (Easy.finite (next j bits))
  cases i with
  | push k src t => exact ((Easy.const _).pair (modify_easy k _ (((Easy.const _).pair Easy.identity).compose Easy.cons))).poly
  | peek k v p t => exact ((top _ k).pair Easy.identity).poly
  | pop k v p t => exact ((top _ k).pair (modify_easy k _ pop_easy)).poly
  | _ => exact ((Easy.const _).pair Easy.identity).poly

private theorem act_poly (P : Program r s l) : Poly (act P) := by
  apply select_poly Prod.fst Easy.fst.poly
    (fun (q : Control r l) x => q.1.elim x (fun j => dispatch (P.code j) q.2 x.2)) _ id Poly.identity
  rintro ⟨pc,bits⟩
  cases pc with
  | none => exact Poly.identity
  | some j => exact Easy.snd.poly.compose (dispatch_poly _ _)

private theorem dispatch_bank (i : Instr r s l) (bits : Fin r → Bool) (b : Bank) :
    size (dispatch i bits b).2 ≤ size b+2 := by
  cases i with
  | push k src t => exact size_modify _ (fun x => by simp; omega) b (ordinal _ k).val
  | pop k v p t =>
    apply size_modify
    intro x
    cases x <;> simp [popBits]
    omega
  | _ => simp [dispatch]

private theorem act_size (P : Program r s l) (x : Image r l) :
    size (act P x) ≤ size x+(2*Fintype.card (Control r l)+3) := by
  cases h : x.1.val.1 with
  | none => simp [act,h]
  | some j =>
    simp only [act,h,Option.elim_some,size_prod]
    have bank := dispatch_bank (P.code j) x.1.val.2 x.2
    have label := label_size (dispatch (P.code j) x.1.val.2 x.2).1.val
    change size (dispatch (P.code j) x.1.val.2 x.2).1 ≤ _ at label
    omega

private theorem dispatch_eq (i : Instr r s l) (c : Cfg r s l) :
    dispatch i c.regs (pack c.stacks) = image (execInstr i c) := by
  cases i <;> simp [dispatch,image,next,execInstr,get_pack,modify_pack,popBits]

private theorem act_eq (P : Program r s l) (c e : Cfg r s l) (h : step P c = some e) :
    act P (image c) = image e := by
  cases hc : c.pc with
  | none => simp [BitProgram.step,hc] at h
  | some j =>
    simp only [BitProgram.step,hc,Option.map_some,Option.some.injEq] at h
    subst e
    simpa only [act,image,hc,Option.elim_some] using dispatch_eq (P.code j) c

theorem run_poly (P : Program r s l) : Poly (run P) :=
  Poly.rider _ (act_poly P) _ (act_size P)

theorem run_eq (P : Program r s l) {t : ℕ} {a b : Cfg r s l} (trace : BitProgram.Trace P t a b)
    (halt : b.pc = none) (fuel : ℕ) (enough : t ≤ fuel) :
    run P (tally fuel,image a) = image b := by
  simp only [run,ride_t,tally_length]
  induction trace generalizing fuel with
  | refl =>
    apply Function.iterate_fixed
    simp [act,image,halt]
  | cons h _ ih =>
    cases fuel with
    | zero => omega
    | succ k => rw [Function.iterate_succ_apply,act_eq P _ _ h]; exact ih halt _ (by omega)

theorem call_poly (c : StructuredCalls.Cmd r s) (port : Fin s) : Poly (call c port) := by
  let P := StructuredCalls.compiled c port port
  have enter := Easy.finite (fun x : Label (Fin r → Bool) => Label.mk (some P.entry,x.val))
  have leave := Easy.finite (fun x : Label (Control r (StructuredCalls.size c+1)) => Label.mk x.val.2)
  exact ((Easy.fst.pair (((Easy.snd.compose Easy.fst).compose enter).pair (Easy.snd.compose Easy.snd))).poly.compose
    (run_poly P)).compose (((Easy.fst.compose leave).pair Easy.snd).poly)

theorem call_eq (c : StructuredCalls.Cmd r s) (port : Fin s) {t : ℕ} {a b : StructuredProgram.State r s}
    (eval : StructuredCalls.Eval c t a b) (fuel : ℕ) (enough : t+1 ≤ fuel) :
    call c port (tally fuel,stateImage a) = stateImage b := by
  have result := run_eq _ (StructuredCalls.compiled_halt_trace eval port port) rfl fuel enough
  exact congrArg (fun x => (Label.mk x.1.val.2,x.2)) result

end
end OAI.Computability.MultitapeWeakETH.BitInterpreter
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
-- module Solutions.OAIQ684.SubexponentialSAT_StackRoutines
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-alphabet stack routines

This module records stack-state transformations and proves instruction traces
for concrete programs over Boolean stacks. The number of symbols in a stack is
runtime data; no growing alphabet is used.
-/

namespace SubexponentialSAT.StackRoutines

universe u

open BitProgram

theorem readRegs_reset {r : ℕ} (regs : Fin r → Bool) (value present : Fin r)
    (top : Option Bool) :
    readRegs (readRegs regs value present top) value present none =
      readRegs regs value present none := by
  funext j
  by_cases hp : j = present
  · subst j; simp [readRegs]
  · by_cases hv : j = value
    · subst j; simp [readRegs, hp]
    · simp [readRegs, hp, hv]

theorem transferStacks_cons_step {S : Type u} [DecidableEq S]
    (src dst : S) (stk : Stacks S) (a : Bool) (xs : List Bool)
    (hsd : src ≠ dst) (hxs : stk src = a :: xs) :
    transferStacks src dst
        (Function.update (Function.update stk src xs) dst (a :: stk dst)) =
      transferStacks src dst stk := by
  funext j
  by_cases hd : j = dst
  · subst j
    simp [transferStacks, hsd, hxs, List.reverse_cons, List.append_assoc]
  · by_cases hs : j = src
    · subst j
      simp [transferStacks, hsd ]
    · simp [transferStacks, hs, hd]

/-- A concrete transfer loop, with one pop, one branch, and one push per bit.
The final empty read and branch account for the additional two transitions. -/
theorem transfer_trace_aux {r s l : ℕ} (p : Program r s l)
    (src dst : Fin s) (value present : Fin r) (loop check put exit : Fin l)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put exit)
    (hput : p.code put = .push dst value loop)
    (xs : List Bool) (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (hxs : stk src = xs) :
    Trace p (3 * xs.length + 2) ⟨some loop, regs, stk⟩
      (transferResult exit src dst value present regs stk) := by
  induction xs generalizing regs stk with
  | nil =>
      have hst : transferStacks src dst stk = Function.update stk src [] := by
        funext j
        by_cases hd : j = dst
        · subst j; simp [transferStacks, hxs, hsd.symm]
        · simp [transferStacks, hd]
      refine .cons (b := ⟨some check, readRegs regs value present none,
        Function.update stk src []⟩) ?_ ?_
      · simp [step, hloop, execInstr, hxs]
      · refine .cons (b := transferResult exit src dst value present regs stk) ?_ (.refl _)
        simp [step, hcheck, execInstr, transferResult, hst, readRegs_present]
  | cons a xs ih =>
      let regs' := readRegs regs value present (some a)
      let stk₁ := Function.update stk src xs
      let stk₂ := Function.update stk₁ dst (a :: stk dst)
      have hxs' : stk₂ src = xs := by simp [stk₂, stk₁, hsd]
      have ht := ih regs' stk₂ hxs'
      have hst : transferStacks src dst stk₂ = transferStacks src dst stk :=
        transferStacks_cons_step src dst stk a xs hsd hxs
      have ht' : Trace p (3 * xs.length + 2) ⟨some loop, regs', stk₂⟩
          (transferResult exit src dst value present regs stk) := by
        simpa only [transferResult, regs', readRegs_reset, hst] using ht
      have total : Trace p (3 * xs.length + 2 + 1 + 1 + 1) ⟨some loop, regs, stk⟩
          (transferResult exit src dst value present regs stk) := by
        refine .cons (b := ⟨some check, regs', stk₁⟩) ?_ ?_
        · simp [step, hloop, execInstr, hxs, regs', stk₁]
        · refine .cons (b := ⟨some put, regs', stk₁⟩) ?_ ?_
          · simp [step, hcheck, execInstr, regs', readRegs_present]
          · refine .cons (b := ⟨some loop, regs', stk₂⟩) ?_ ht'
            simp [step, hput, execInstr, regs', stk₂, stk₁,
              readRegs_value, hvp, hsd.symm]
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using total

theorem transfer_trace {r s l : ℕ} (p : Program r s l)
    (src dst : Fin s) (value present : Fin r) (loop check put exit : Fin l)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put exit)
    (hput : p.code put = .push dst value loop)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace p (3 * (stk src).length + 2) ⟨some loop, regs, stk⟩
      (transferResult exit src dst value present regs stk) :=
  transfer_trace_aux p src dst value present loop check put exit hsd hvp
    hloop hcheck hput _ regs stk rfl

theorem transferProgram_trace {r s : ℕ} (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace (transferProgram src dst value present) (3 * (stk src).length + 2)
      ⟨some 0, regs, stk⟩ (transferResult 3 src dst value present regs stk) :=
  transfer_trace _ src dst value present 0 1 2 3 hsd hvp rfl rfl rfl regs stk

end SubexponentialSAT.StackRoutines

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramFrames
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Extensional frame rules for connecting finite programs on fixed ports. -/

namespace SubexponentialSAT.ProgramLinking

open BitProgram

/-- Identify an embedded configuration by its assigned ports and its frame.
This is a proof rule; the executable table uses the finite port maps directly. -/
theorem embedCfg_eq_of_ports {r s l R S L : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L))
    (frame target : Cfg R S L) (source : Cfg r s l)
    (hr : Function.Injective register) (hs : Function.Injective stack)
    (hpc : relocatePc label returnPc source.pc = target.pc)
    (hreg : ∀ i, target.regs (register i) = source.regs i)
    (hregFrame : ∀ i, (¬ ∃ j, register j = i) → target.regs i = frame.regs i)
    (hstack : ∀ i, target.stacks (stack i) = source.stacks i)
    (hstackFrame : ∀ i, (¬ ∃ j, stack j = i) → target.stacks i = frame.stacks i) :
    embedCfg register stack label returnPc frame source = target := by
  have hregs : (embedCfg register stack label returnPc frame source).regs = target.regs := by
    funext i
    classical
    by_cases hi : ∃ j, register j = i
    · obtain ⟨j, rfl⟩ := hi
      exact (embedCfg_register register stack label returnPc frame source hr j).trans
        (hreg j).symm
    · exact (embedCfg_register_frame register stack label returnPc frame source i hi).trans
        (hregFrame i hi).symm
  have hstacks : (embedCfg register stack label returnPc frame source).stacks = target.stacks := by
    funext i
    classical
    by_cases hi : ∃ j, stack j = i
    · obtain ⟨j, rfl⟩ := hi
      exact (embedCfg_stack register stack label returnPc frame source hs j).trans
        (hstack j).symm
    · exact (embedCfg_stack_frame register stack label returnPc frame source i hi).trans
        (hstackFrame i hi).symm
  cases target
  cases he : embedCfg register stack label returnPc frame source
  simp_all [embedCfg]

end SubexponentialSAT.ProgramLinking

namespace SubexponentialSAT.StructuredCalls

/-- The corresponding data-only frame rule for structured subroutine calls. -/
theorem embedState_eq_of_ports {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame target : State R S) (source : State r s)
    (hr : Function.Injective register) (hs : Function.Injective stack)
    (hreg : ∀ i, target.regs (register i) = source.regs i)
    (hregFrame : ∀ i, (¬ ∃ j, register j = i) → target.regs i = frame.regs i)
    (hstack : ∀ i, target.stacks (stack i) = source.stacks i)
    (hstackFrame : ∀ i, (¬ ∃ j, stack j = i) → target.stacks i = frame.stacks i) :
    embedState register stack frame source = target := by
  have h := ProgramLinking.embedCfg_eq_of_ports register stack (id : Fin 1 → Fin 1) none
    (frame.withPC none) (target.withPC none) (source.withPC none) hr hs rfl
    hreg hregFrame hstack hstackFrame
  exact congrArg StructuredProgram.State.ofCfg h

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BitProgramSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Data-size bounds for the concrete Boolean-stack machine. A single
instruction can allocate at most one new bit. These bounds concern the actual
configurations on measured traces, not an auxiliary cost annotation. -/

namespace SubexponentialSAT.BitProgram

open scoped BigOperators

theorem stackBits_update {s : ℕ} (stk : Fin s → List Bool) (k : Fin s)
    (word : List Bool) :
    stackBits (Function.update stk k word) + (stk k).length = stackBits stk + word.length := by
  have lengths : (fun i => (Function.update stk k word i).length) =
      Function.update (fun i => (stk i).length) k word.length := by
    funext i
    by_cases hi : i = k
    · subst i
      simp
    · simp only [Function.update_of_ne hi]
  unfold stackBits
  rw [lengths, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]
  have hsum := Finset.sum_erase_add Finset.univ (fun i => (stk i).length) (Finset.mem_univ k)
  omega

theorem execInstr_dataBits {r s l : ℕ} (i : Instr r s l) (c : Cfg r s l) :
    dataBits (execInstr i c) ≤ dataBits c + 1 := by
  cases i <;> try simp [dataBits, execInstr]
  · rename_i stack src next
    have h := stackBits_update c.stacks stack (c.regs src :: c.stacks stack)
    simp only [List.length_cons] at h
    change stackBits (Function.update c.stacks stack (c.regs src :: c.stacks stack)) ≤ _
    omega
  · rename_i stack value present next
    have h := stackBits_update c.stacks stack (c.stacks stack).tail
    have htail : (c.stacks stack).tail.length ≤ (c.stacks stack).length := by
      cases c.stacks stack <;> simp
    change stackBits (Function.update c.stacks stack (c.stacks stack).tail) ≤ _
    omega

theorem step_dataBits {r s l : ℕ} (p : Program r s l) {a b : Cfg r s l}
    (h : step p a = some b) : dataBits b ≤ dataBits a + 1 := by
  cases hp : a.pc with
  | none => simp [step, hp] at h
  | some label =>
      simp [step, hp] at h
      rw [← h]
      exact execInstr_dataBits _ _

theorem trace_dataBits {r s l : ℕ} (p : Program r s l) {a b : Cfg r s l} {n : ℕ}
    (h : Trace p n a b) : dataBits b ≤ dataBits a + n := by
  induction h with
  | refl a => simp
  | cons hs ht ih =>
      have hstep := step_dataBits p hs
      omega

end SubexponentialSAT.BitProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_CounterForPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# A finite binary-counted callback loop

The loop bound lives on a little-endian Boolean stack.  Fixed finite subroutines
perform zero testing and decrement, and an arbitrary fixed command is the loop
body.  The body may overwrite every register.  All measured evaluations below
compile to traces of a finite instruction table; proof-level state embeddings
are never used as executable instructions.
-/

namespace SubexponentialSAT.CounterForPrograms

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredProgram SubexponentialSAT.CounterPrograms

variable {R S : ℕ}

@[simp] theorem install_register (p : Ports R S) (d : Data R S)
    (b present flag : Bool) (xs ys : List Bool) (i : Fin 3) :
    (install p d b present flag xs ys).regs (p.register i) =
      counterRegs b present flag i :=
  StructuredCalls.embedState_register _ _ _ _ p.register.injective i

@[simp] theorem install_counter (p : Ports R S) (d : Data R S)
    (b present flag : Bool) (xs ys : List Bool) :
    (install p d b present flag xs ys).stacks p.counter = xs :=
  StructuredCalls.embedState_stack _ _ _ _ (stackPorts p).injective 0

@[simp] theorem install_scratch (p : Ports R S) (d : Data R S)
    (b present flag : Bool) (xs ys : List Bool) :
    (install p d b present flag xs ys).stacks p.scratch = ys :=
  StructuredCalls.embedState_stack _ _ _ _ (stackPorts p).injective 1

@[simp] theorem testResult_flag (p : Ports R S) (d : Data R S) :
    (testResult p d).regs (p.register 2) = !(isZero (d.stacks p.counter)) := by
  simp only [testResult, Atom.eval, State.ofCfg, Atom.instr, execInstr, Function.update_self]
  simp [zeroResult]

@[simp] theorem decrementResult_counter (p : Ports R S) (d : Data R S) :
    (decrementResult p d).stacks p.counter = ripple false (d.stacks p.counter) :=
  install_counter p d _ _ _ _ _

@[simp] theorem decrementResult_scratch (p : Ports R S) (d : Data R S) :
    (decrementResult p d).stacks p.scratch = [] := install_scratch p d _ _ _ _ _

end SubexponentialSAT.CounterForPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_Sunflower
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! The elementary sunflower bound and its literal-occurrence corollary. -/
namespace SubexponentialSAT.Sunflower

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Distinct unit sets give the separately specified bound `L₁ = 1`. -/
theorem unit_literal_occurrence_le (F : Finset (Finset α)) (x : α) :
    (F.filter (fun s => s.card = 1 ∧ x ∈ s)).card ≤ 1 := by
  have hsub : F.filter (fun s => s.card = 1 ∧ x ∈ s) ⊆ {{x}} := by
    intro s hs
    obtain ⟨_, hcard, hx⟩ := mem_filter.mp hs
    apply mem_singleton.mpr
    obtain ⟨y, rfl⟩ := card_eq_one.mp hcard
    have hxy : x = y := mem_singleton.mp hx
    rw [hxy]
  simpa using card_le_card hsub


/-- Summing the width-specific degrees bounds the total degree of one literal. -/
theorem literal_total_occurrence_le (F : Finset (Finset α)) (k : ℕ)
    (b : ℕ → ℕ) (x : α) (hWidth : ∀ s ∈ F, s.card ≤ k)
    (hBound : ∀ j, j ≤ k →
      (F.filter (fun s => s.card = j ∧ x ∈ s)).card ≤ b j) :
    (F.filter (fun s => x ∈ s)).card ≤ ∑ j ∈ range (k + 1), b j := by
  have hsub : F.filter (fun s => x ∈ s) ⊆
      (range (k + 1)).biUnion (fun j => F.filter (fun s => s.card = j ∧ x ∈ s)) := by
    intro s hs
    obtain ⟨hsF, hxs⟩ := mem_filter.mp hs
    apply mem_biUnion.mpr
    refine ⟨s.card, mem_range.mpr ?_, mem_filter.mpr ⟨hsF, rfl, hxs⟩⟩
    have := hWidth s hsF
    omega
  calc
    (F.filter (fun s => x ∈ s)).card ≤
        ((range (k + 1)).biUnion
          (fun j => F.filter (fun s => s.card = j ∧ x ∈ s))).card := card_le_card hsub
    _ ≤ ∑ j ∈ range (k + 1), (F.filter (fun s => s.card = j ∧ x ∈ s)).card :=
      card_biUnion_le
    _ ≤ ∑ j ∈ range (k + 1), b j := by
      apply sum_le_sum
      intro j hj
      exact hBound j (by have := mem_range.mp hj; omega)

/-- A variable has two signs, so a common literal-degree cap gives twice that cap
for the number of clauses containing the variable. -/
theorem variable_occurrence_le_of_literal_bound {V : Type*} [DecidableEq V]
    (F : SAT.CNF V) (B : ℕ)
    (hBound : ∀ x : SAT.Literal V, (F.filter (fun s => x ∈ s)).card ≤ B) :
    SAT.OccurrenceAtMost (2 * B) F := by
  intro v
  let pos : SAT.Literal V := ⟨v, true⟩
  let neg : SAT.Literal V := ⟨v, false⟩
  have hsub : F.filter (fun C => ∃ l ∈ C, l.variable = v) ⊆
      (F.filter (fun C => pos ∈ C)) ∪ (F.filter (fun C => neg ∈ C)) := by
    intro C hC
    obtain ⟨hCF, l, hl, hv⟩ := mem_filter.mp hC
    rcases l with ⟨w, sign⟩
    change w = v at hv
    subst w
    cases sign with
    | false => exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hCF, hl⟩))
    | true => exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hCF, hl⟩))
  calc
    SAT.occurrences v F ≤
        ((F.filter (fun C => pos ∈ C)) ∪ (F.filter (fun C => neg ∈ C))).card :=
      card_le_card hsub
    _ ≤ (F.filter (fun C => pos ∈ C)).card +
        (F.filter (fun C => neg ∈ C)).card := card_union_le _ _
    _ ≤ B + B := Nat.add_le_add (hBound pos) (hBound neg)
    _ = 2 * B := by omega

end SubexponentialSAT.Sunflower

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriority
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Appendix A: smallest-width, largest-core selection and marked degrees. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority

open OAI.Algorithms.SubexponentialSAT.SAT DisjointBranch
open scoped BigOperators

variable {n : ℕ}

theorem select_spec {F : CNF (Fin n)} {M c : ℕ} {H : Clause (Fin n)}
    (h : select F M = some (c, H)) :
    (∃ C ∈ F, C.card = c ∧ H ⊆ C) ∧ 0 < H.card ∧ H.card < c ∧
      M ^ (c - H.card) ≤ degree F c H := by
  have hm : (c, H) ∈ select F M := by simp [h]
  exact (mem_violatingCandidates F M c H).mp (List.argmin_mem hm)

private theorem mem_violating_of_degree {F : CNF (Fin n)} {M c : ℕ}
    {H : Clause (Fin n)} (hM : 0 < M) (hH : 0 < H.card) (hc : H.card < c)
    (hd : M ^ (c - H.card) ≤ degree F c H) :
    (c, H) ∈ violatingCandidates F M := by
  apply (mem_violatingCandidates F M c H).mpr
  have hpos : 0 < (selected F c H).card := lt_of_lt_of_le (pow_pos hM _) hd
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨C, (mem_selected.mp hC).1, (mem_selected.mp hC).2⟩, hH, hc, hd⟩

theorem select_none_degree_lt {F : CNF (Fin n)} {M c : ℕ} {H : Clause (Fin n)}
    (hM : 0 < M) (h : select F M = none) (hH : 0 < H.card) (hc : H.card < c) :
    degree F c H < M ^ (c - H.card) := by
  by_contra hnot
  have hm := mem_violating_of_degree hM hH hc (Nat.le_of_not_gt hnot)
  have he : violatingCandidates F M = [] := List.argmin_eq_none.mp h
  simp [he] at hm


theorem select_eq_none_of_degrees {F : CNF (Fin n)} {M : ℕ}
    (h : ∀ (c : ℕ) (H : Clause (Fin n)), 0 < H.card → H.card < c →
      degree F c H < M ^ (c - H.card)) : select F M = none := by
  cases hs : select F M with
  | none => rfl
  | some p =>
    have hp := select_spec hs
    exact (Nat.not_lt_of_ge hp.2.2.2 (h p.1 p.2 hp.2.1 hp.2.2.1)).elim

@[simp] theorem select_empty (M : ℕ) : select (∅ : CNF (Fin n)) M = none := by
  cases h : select (∅ : CNF (Fin n)) M with
  | none => rfl
  | some p =>
    obtain ⟨C, hC, _⟩ := (select_spec h).1
    simp at hC

@[simp] theorem select_singleton_empty (M : ℕ) :
    select ({∅} : CNF (Fin n)) M = none := by
  cases h : select ({∅} : CNF (Fin n)) M with
  | none => rfl
  | some p =>
    obtain ⟨⟨C, hC, hwidth, _⟩, hnonempty, hproper, _⟩ := select_spec h
    have hC' : C = ∅ := Finset.mem_singleton.mp hC
    simp only [hC', Finset.card_empty] at hwidth
    omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseBudget
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharp numerical budgets for disjoint counting sparsification

The frozen counting manuscript, Appendix A, lines 1991–2054. These numerical lemmas do not assert the
existence of a sparsification tree or a primitive implementation.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudget

open Finset
open scoped BigOperators

theorem sum_pow_le_twice_last (M : ℕ) (hM : 2 ≤ M) (j : ℕ) :
    ∑ i ∈ range (j + 1), M ^ i ≤ 2 * M ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    have hp : 2 * M ^ j ≤ M ^ (j + 1) := by
      rw [pow_succ]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right (M ^ j) hM
    omega

theorem occurrenceCap_le (k M : ℕ) (hk : 0 < k) (hM : 2 ≤ M) :
    occurrenceCap k M ≤ 4 * M ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h := sum_pow_le_twice_last M hM j
  dsimp [occurrenceCap]
  calc
    2 * ∑ i ∈ range (j + 1), M ^ i ≤ 2 * (2 * M ^ j) := Nat.mul_le_mul_left 2 h
    _ = 4 * M ^ (j + 1 - 1) := by simp <;> ring

open SparseCharging

/-- Terminality of the actual priority selector gives the sharp occurrence cap.
Unused variables contribute zero occurrences and are retained in the ambient type. -/
theorem leaf_occurrences_le {n : ℕ} (F : SAT.CNF (Fin n)) (k M : ℕ)
    (hM : 2 ≤ M) (hWidth : ∀ C ∈ F, C.card ≤ k)
    (hTerminal : SparsePriority.select F M = none) :
    ∀ v, SAT.occurrences v F ≤ occurrenceCap k M := by
  apply Sunflower.variable_occurrence_le_of_literal_bound F
    (∑ j ∈ range k, M ^ j)
  intro x
  calc
    (F.filter (fun C => x ∈ C)).card ≤
        ∑ j ∈ range (k + 1), if j = 0 then 0 else M ^ (j - 1) := by
      apply Sunflower.literal_total_occurrence_le F k _ x hWidth
      intro j _
      rcases j with _ | j
      · have hempty : F.filter (fun C => C.card = 0 ∧ x ∈ C) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro C hC
          obtain ⟨_, hc, hx⟩ := Finset.mem_filter.mp hC
          rw [Finset.card_eq_zero.mp hc] at hx
          simp at hx
        rw [hempty]
        simp
      · cases j with
        | zero => simpa using Sunflower.unit_literal_occurrence_le F x
        | succ j =>
          have hd := SparsePriority.select_none_degree_lt (F := F) (M := M)
            (c := j + 1 + 1) (H := {x}) (by omega) hTerminal (by simp) (by simp)
          simpa [SparsePriority.degree, DisjointBranch.selected] using hd.le
    _ = ∑ j ∈ range k, M ^ j := by rw [Finset.sum_range_succ']; simp

theorem leaf_occurrences_le_power {n : ℕ} (F : SAT.CNF (Fin n)) (k M : ℕ)
    (hk : 0 < k) (hM : 2 ≤ M) (hWidth : ∀ C ∈ F, C.card ≤ k)
    (hTerminal : SparsePriority.select F M = none) :
    ∀ v, SAT.occurrences v F ≤ 4 * M ^ (k - 1) := by
  intro v
  exact (leaf_occurrences_le F k M hM hWidth hTerminal v).trans (occurrenceCap_le k M hk hM)


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudget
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

theorem trace_prefix_exists {α : Type*} {step : α → Option α}
    {a b : α} {steps prefixSteps : ℕ}
    (tr : Computation.Trace step steps a b) (hle : prefixSteps ≤ steps) :
    ∃ intermediate, Computation.Trace step prefixSteps a intermediate := by
  induction tr generalizing prefixSteps with
  | refl a =>
      have hp : prefixSteps = 0 := by omega
      subst prefixSteps
      exact ⟨a, .refl a⟩
  | @cons steps a next final hs ht ih =>
      cases prefixSteps with
      | zero => exact ⟨a, .refl a⟩
      | succ prefixSteps =>
          obtain ⟨intermediate, hp⟩ := ih (prefixSteps := prefixSteps) (by omega)
          exact ⟨intermediate, .cons hs hp⟩

theorem trace_same_length_unique {α : Type*} {step : α → Option α}
    {a b c : α} {steps : ℕ}
    (hb : Computation.Trace step steps a b)
    (hc : Computation.Trace step steps a c) : b = c :=
  Option.some.inj (hb.iterate.symm.trans hc.iterate)


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_StructuredSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Prefix resource preservation for the actual finite instruction linker.
The source bound concerns every intermediate configuration. Unassigned caller
stacks retain their original contents. Local runtime bounds may be used for
polynomial subroutines, but no accumulated outer-loop time appears here. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.StructuredSpace

open BitProgram

/-- Every prefix of a relocated source execution is exactly the relocation of
the same-length source prefix, including a halt changed to a return jump. -/
theorem relocate_trace_prefix {r s l R S L : ℕ}
    (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : ProgramLinking.CodeEmbedding p q register stack label returnPc)
    {steps prefixSteps : ℕ} {a b : Cfg r s l}
    (tr : Trace p steps a b) {intermediate : Cfg R S L}
    (hle : prefixSteps ≤ steps)
    (hp : Trace q prefixSteps
      (ProgramLinking.embedCfg register stack label returnPc frame a) intermediate) :
    ∃ source, Trace p prefixSteps a source ∧
      intermediate = ProgramLinking.embedCfg register stack label returnPc frame source := by
  obtain ⟨source, hsource⟩ := trace_prefix_exists tr hle
  refine ⟨source, hsource, ?_⟩
  exact trace_same_length_unique hp
    (ProgramLinking.relocate_trace p q register stack label returnPc frame
      hregister hstack hcode hsource)

/-- Port embedding preserves a uniform local stack bound and the caller's
off-port bound separately. It never charges the caller's frame repeatedly. -/
theorem relocate_trace_stack_bound {r s l R S L : ℕ}
    (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : ProgramLinking.CodeEmbedding p q register stack label returnPc)
    {steps bound frameBound : ℕ} {a b : Cfg r s l}
    (tr : Trace p steps a b)
    (hsource : ∀ prefixSteps intermediate, prefixSteps ≤ steps →
      Trace p prefixSteps a intermediate →
      ∀ i, (intermediate.stacks i).length ≤ bound)
    (hframe : ∀ i, (frame.stacks i).length ≤ frameBound) :
    ∀ prefixSteps intermediate, prefixSteps ≤ steps →
      Trace q prefixSteps
        (ProgramLinking.embedCfg register stack label returnPc frame a) intermediate →
      ∀ i, (intermediate.stacks i).length ≤ max bound frameBound := by
  intro prefixSteps intermediate hle hp i
  obtain ⟨source, hs, rfl⟩ := relocate_trace_prefix p q register stack label
    returnPc frame hregister hstack hcode tr hle hp
  by_cases hi : ∃ j, stack j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [ProgramLinking.embedCfg_stack register stack label returnPc frame source hstack]
    exact (hsource prefixSteps source hle hs j).trans (Nat.le_max_left _ _)
  · rw [ProgramLinking.embedCfg_stack_frame register stack label returnPc frame source i hi]
    exact (hframe i).trans (Nat.le_max_right _ _)

theorem liftProgram_stack_bound {r s l R S : ℕ}
    (p : Program r s l) (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : Cfg R S l)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {steps bound frameBound : ℕ} {a b : Cfg r s l}
    (tr : Trace p steps a b)
    (hsource : ∀ prefixSteps intermediate, prefixSteps ≤ steps →
      Trace p prefixSteps a intermediate →
      ∀ i, (intermediate.stacks i).length ≤ bound)
    (hframe : ∀ i, (frame.stacks i).length ≤ frameBound) :
    ∀ prefixSteps intermediate, prefixSteps ≤ steps →
      Trace (ProgramLinking.liftProgram p register stack) prefixSteps
        (ProgramLinking.embedCfg register stack id none frame a) intermediate →
      ∀ i, (intermediate.stacks i).length ≤ max bound frameBound :=
  relocate_trace_stack_bound p _ register stack id none frame hregister hstack
    (fun _ => rfl) tr hsource hframe

/-- A structured call retains its callee's every-prefix stack bound in the
actual caller table. The table premise is the same one used by eval_trace. -/
theorem call_stack_bound {r s l L : ℕ} (routine : Program r s l)
    (caller : Program r s L) (label : Fin l → Fin L) (exit : Fin L)
    (hcode : ∀ pc, caller.code (label pc) =
      StructuredCalls.code (.call routine) label exit pc)
    {steps bound : ℕ} {a b : StructuredCalls.State r s}
    (tr : Trace routine steps (a.withPC (some routine.entry)) (b.withPC none))
    (hsource : ∀ prefixSteps intermediate, prefixSteps ≤ steps →
      Trace routine prefixSteps (a.withPC (some routine.entry)) intermediate →
      ∀ i, (intermediate.stacks i).length ≤ bound) :
    ∀ prefixSteps intermediate, prefixSteps ≤ steps →
      Trace caller prefixSteps (a.withPC (some (label routine.entry))) intermediate →
      ∀ i, (intermediate.stacks i).length ≤ bound := by
  intro prefixSteps intermediate hle hp i
  have hinitial : ProgramLinking.embedCfg id id label (some exit)
      (a.withPC (some (label routine.entry))) (a.withPC (some routine.entry)) =
      a.withPC (some (label routine.entry)) := by
    simp [ProgramLinking.embedCfg, ProgramLinking.relocatePc,
      StructuredProgram.State.withPC]
  rw [← hinitial] at hp
  obtain ⟨source, hs, rfl⟩ := relocate_trace_prefix routine caller id id label
    (some exit) (a.withPC (some (label routine.entry)))
    Function.injective_id Function.injective_id hcode tr hle hp
  simpa [ProgramLinking.embedCfg] using hsource prefixSteps source hle hs i

/-- The final concrete halt instruction changes no stack and preserves the
bound already established through the command's exit boundary. -/
theorem compiled_halt_stack_bound {r s : ℕ} {command : StructuredCalls.Cmd r s}
    {steps bound : ℕ} {a b : StructuredCalls.State r s}
    (heval : StructuredCalls.Eval command steps a b) (inputStack outputStack : Fin s)
    (hsource : ∀ prefixSteps intermediate, prefixSteps ≤ steps →
      Trace (StructuredCalls.compiled command inputStack outputStack) prefixSteps
        (a.withPC (some (StructuredCalls.compiled command inputStack outputStack).entry))
        intermediate → ∀ i, (intermediate.stacks i).length ≤ bound) :
    ∀ prefixSteps intermediate, prefixSteps ≤ steps + 1 →
      Trace (StructuredCalls.compiled command inputStack outputStack) prefixSteps
        (a.withPC (some (StructuredCalls.compiled command inputStack outputStack).entry))
        intermediate → ∀ i, (intermediate.stacks i).length ≤ bound := by
  intro prefixSteps intermediate hle hp
  by_cases hbefore : prefixSteps ≤ steps
  · exact hsource prefixSteps intermediate hbefore hp
  · have hlast : prefixSteps = steps + 1 := by omega
    subst prefixSteps
    have heq := trace_same_length_unique hp
      (StructuredCalls.compiled_halt_trace heval inputStack outputStack)
    rw [heq]
    have hend := hsource steps (b.withPC (some (StructuredCalls.exitAddress command))) le_rfl
      (StructuredCalls.compiled_trace heval inputStack outputStack)
    exact hend

/-- The local runtime estimate applies to one concrete routine invocation.
Reusing it in an outer loop requires its boundary input bound on every call. -/
theorem local_stack_bound {r s l : ℕ} (p : Program r s l)
    {a : Cfg r s l} {steps initialBound : ℕ}
    (ha : dataBits a ≤ initialBound) :
    ∀ prefixSteps intermediate, prefixSteps ≤ steps →
      Trace p prefixSteps a intermediate →
      ∀ i, (intermediate.stacks i).length ≤ initialBound + steps := by
  intro prefixSteps intermediate hle hp i
  have hsum : (intermediate.stacks i).length ≤ dataBits intermediate :=
    Finset.single_le_sum (fun j _ => Nat.zero_le ((intermediate.stacks j).length))
      (Finset.mem_univ i)
  have hgrowth := trace_dataBits p hp
  omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.StructuredSpace
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFRecords
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-control skipping of framed CNF records

The program below has three Boolean registers, one Boolean stack, and eleven
fixed labels. It consumes an escaped frame or one tagged list item without
materializing the payload. The payload may itself encode a list of literals,
a clause, or a more deeply nested record. Every bound is proved for actual
`BitProgram.step` traces, rather than assigned to a semantic list operation.
-/

namespace SubexponentialSAT.ExecCNFRecords
open SubexponentialSAT.BitProgram

theorem capture_pop_start (b v p : Bool) (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 0) v p (b :: input) output scratch) =
      some (copyCfg (some 1) b true input output scratch) := by
  simp [step, copyCfg, execInstr, readRegs]

theorem capture_present_start (v : Bool) (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 1) v true input output scratch) =
      some (copyCfg (some 2) v true input output scratch) := by
  simp [step, copyCfg, execInstr]

theorem capture_true_start (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 2) true true input output scratch) =
      some (copyCfg (some 3) true true input output scratch) := by
  simp [step, copyCfg, execInstr]

theorem capture_push_start (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 3) true true input output scratch) =
      some (copyCfg (some 4) true true input output (true :: scratch)) := by
  simp [step, copyCfg, execInstr]

theorem capture_pop_tag (b v p : Bool) (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 4) v p (b :: input) output scratch) =
      some (copyCfg (some 5) b true input output scratch) := by
  simp [step, copyCfg, execInstr, readRegs]

theorem capture_present_tag (v : Bool) (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 5) v true input output scratch) =
      some (copyCfg (some 6) v true input output scratch) := by
  simp [step, copyCfg, execInstr]

theorem capture_push_tag (v : Bool) (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 6) v true input output scratch) =
      some (copyCfg (some 7) v true input output (v :: scratch)) := by
  simp [step, copyCfg, execInstr]

theorem capture_true_tag (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 7) true true input output scratch) =
      some (copyCfg (some 8) true true input output scratch) := by
  simp [step, copyCfg, execInstr]

theorem capture_pop_data (b v p : Bool) (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 8) v p (b :: input) output scratch) =
      some (copyCfg (some 9) b true input output scratch) := by
  simp [step, copyCfg, execInstr, readRegs]

theorem capture_present_data (v : Bool) (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 9) v true input output scratch) =
      some (copyCfg (some 10) v true input output scratch) := by
  simp [step, copyCfg, execInstr]

theorem capture_push_data (b : Bool) (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 10) b true input output scratch) =
      some (copyCfg (some 4) b true input output (b :: scratch)) := by
  simp [step, copyCfg, execInstr]

theorem capture_false_tag (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 7) false true input output scratch) =
      some (copyCfg (some 11) false true input output scratch) := by
  simp [step, copyCfg, execInstr]

theorem capture_halt (v p : Bool) (input output scratch : List Bool) :
    step captureProgram (copyCfg (some 11) v p input output scratch) =
      some (copyCfg none v p input output scratch) := by
  simp [step, copyCfg, execInstr]

theorem capture_prefix (v p : Bool) (input output scratch : List Bool) :
    Trace captureProgram 4 (copyCfg (some 0) v p (true :: input) output scratch)
      (copyCfg (some 4) true true input output (true :: scratch)) :=
  .cons (capture_pop_start true v p input output scratch)
    (.cons (capture_present_start true input output scratch)
      (.cons (capture_true_start input output scratch)
        (.cons (capture_push_start input output scratch) (.refl _))))

theorem capture_cycle (b v p : Bool) (input output scratch : List Bool) :
    Trace captureProgram 7 (copyCfg (some 4) v p (true :: b :: input) output scratch)
      (copyCfg (some 4) b true input output (b :: true :: scratch)) :=
  .cons (capture_pop_tag true v p (b :: input) output scratch)
    (.cons (capture_present_tag true (b :: input) output scratch)
      (.cons (capture_push_tag true (b :: input) output scratch)
        (.cons (capture_true_tag (b :: input) output (true :: scratch))
          (.cons (capture_pop_data b true true input output (true :: scratch))
            (.cons (capture_present_data b input output (true :: scratch))
              (.cons (capture_push_data b input output (true :: scratch)) (.refl _)))))))

theorem capture_finish (v p : Bool) (input output scratch : List Bool) :
    Trace captureProgram 5 (copyCfg (some 4) v p (false :: input) output scratch)
      (copyCfg none false true input output (false :: scratch)) :=
  .cons (capture_pop_tag false v p input output scratch)
    (.cons (capture_present_tag false input output scratch)
      (.cons (capture_push_tag false input output scratch)
        (.cons (capture_false_tag input output (false :: scratch))
          (.cons (capture_halt false true input output (false :: scratch)) (.refl _)))))

theorem capture_frame_trace (bits rest output scratch : List Bool) (v p : Bool) :
    Trace captureProgram (7 * bits.length + 5)
      (copyCfg (some 4) v p (Encoding.frame bits ++ rest) output scratch)
      (copyCfg none false true rest output ((Encoding.frame bits).reverse ++ scratch)) := by
  induction bits generalizing v p scratch with
  | nil => simpa [Encoding.frame_nil] using capture_finish v p rest output scratch
  | cons b bits ih =>
      have h := (capture_cycle b v p (Encoding.frame bits ++ rest) output scratch).trans
        (ih (b :: true :: scratch) b true)
      have ht : 7 + (7 * bits.length + 5) = 7 * (b :: bits).length + 5 := by
        simp only [List.length_cons]
        omega
      simpa only [ht, Encoding.frame_cons, List.cons_append, List.reverse_cons,
        List.append_assoc, List.singleton_append, List.nil_append] using h

theorem capture_record_trace (bits rest output scratch : List Bool) (v p : Bool) :
    Trace captureProgram (7 * bits.length + 9)
      (copyCfg (some 0) v p (true :: (Encoding.frame bits ++ rest)) output scratch)
      (copyCfg none false true rest output ((true :: Encoding.frame bits).reverse ++ scratch)) := by
  have h := (capture_prefix v p (Encoding.frame bits ++ rest) output scratch).trans
    (capture_frame_trace bits rest output (true :: scratch) true true)
  have ht : 4 + (7 * bits.length + 5) = 7 * bits.length + 9 := by omega
  simpa only [ht, List.reverse_cons, List.append_assoc, List.singleton_append] using h

theorem restoreCaptured_trace (input output scratch : List Bool) (v p : Bool) :
    Trace restoreCapturedProgram (3 * scratch.length + 3)
      (copyCfg (some 0) v p input output scratch)
      (copyCfg none false false input (scratch.reverse ++ output) []) := by
  have h := StackRoutines.transferProgram_trace (r := 2) (s := 3)
    2 1 0 1 (by decide) (by decide) (ParserProgram.pair v p) (ports input output scratch)
  have ht : Trace restoreCapturedProgram (3 * scratch.length + 2)
      (copyCfg (some 0) v p input output scratch)
      (copyCfg (some 3) false false input (scratch.reverse ++ output) []) := by
    simpa [restoreCapturedProgram, copyCfg, StackRoutines.transferResult,
      StackRoutines.transferStacks, readRegs] using h
  have hh : step restoreCapturedProgram
      (copyCfg (some 3) false false input (scratch.reverse ++ output) []) =
      some (copyCfg none false false input (scratch.reverse ++ output) []) := by
    simp [step, copyCfg, execInstr]
  simpa [Nat.add_assoc] using ht.trans (.cons hh (.refl _))

/-- Copy a tagged record in original encoded order; scratch is restored empty. -/
theorem copy_record_trace (bits rest output : List Bool) (v p : Bool) :
    Trace copyProgram (13 * bits.length + 18)
      (copyCfg (some 0) v p (true :: (Encoding.frame bits ++ rest)) output [])
      (copyCfg none false false rest ((true :: Encoding.frame bits) ++ output) []) := by
  have hp : Trace captureProgram (7 * bits.length + 9)
      (copyCfg (some 0) v p (true :: (Encoding.frame bits ++ rest)) output [])
      (copyCfg none false true rest output (true :: Encoding.frame bits).reverse) := by
    simpa using capture_record_trace bits rest output [] v p
  have hq : Trace restoreCapturedProgram (3 * (true :: Encoding.frame bits).length + 3)
      (ProgramLinking.enter restoreCapturedProgram
        (copyCfg (l := 12) none false true rest output (true :: Encoding.frame bits).reverse))
      (copyCfg none false false rest ((true :: Encoding.frame bits) ++ output) []) := by
    simpa [ProgramLinking.enter, restoreCapturedProgram, StackRoutines.transferProgram, copyCfg]
      using restoreCaptured_trace rest output (true :: Encoding.frame bits).reverse false true
  have h := ProgramLinking.link_trace captureProgram restoreCapturedProgram hp rfl hq
  have hc : (7 * bits.length + 9) + (3 * (true :: Encoding.frame bits).length + 3) =
      13 * bits.length + 18 := by
    simp only [List.length_cons, Encoding.length_frame]
    omega
  have hzero : Fin.castAdd 4 (0 : Fin 12) = (0 : Fin 16) := rfl
  simpa only [hc, copyProgram, ProgramLinking.relabelCfg, ProgramLinking.relocatePc,
    copyCfg, hzero]
    using h

end SubexponentialSAT.ExecCNFRecords

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecWorklistProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSRefinement.pendingBytes_cons _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Local encoded worklist updates by a fixed Boolean-stack program

The branch decision and child records are supplied as data. No formula search
or splitting callback is an instruction. Pending work, accumulated leaves, and
both child sources may have arbitrary suffixes; only the current records are
read. The five stack ports are pending, leaves, child A, child B, and scratch.
-/

namespace SubexponentialSAT.ExecWorklistProgram

open BitProgram StructuredCalls

private theorem extend_eq {α β γ : Type*} {f : α → β}
    (hf : Function.Injective f) (inner : α → γ) (frame target : β → γ)
    (hin : ∀ i, target (f i) = inner i)
    (hout : ∀ i, (¬ ∃ j, f j = i) → target i = frame i) :
    Function.extend f inner frame = target := by
  classical
  funext i
  by_cases hi : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [hf.extend_apply]
    exact (hin j).symm
  · rw [Function.extend_apply' _ _ _ hi]
    exact (hout i hi).symm

private theorem embed_eq {r s R S : ℕ} (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame target : StructuredProgram.State R S) (inner : StructuredProgram.State r s)
    (hri : ∀ i, target.regs (reg i) = inner.regs i)
    (hro : ∀ i, (¬ ∃ j, reg j = i) → target.regs i = frame.regs i)
    (hsi : ∀ i, target.stacks (stk i) = inner.stacks i)
    (hso : ∀ i, (¬ ∃ j, stk j = i) → target.stacks i = frame.stacks i) :
    embedState reg stk frame inner = target := by
  have he₁ := extend_eq hr inner.regs frame.regs target.regs hri hro
  have he₂ := extend_eq hs inner.stacks frame.stacks target.stacks hsi hso
  cases target
  simp only [embedState, he₁, he₂]

theorem workRegs_injective : Function.Injective workRegs := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [workRegs]

theorem copyPorts_injective (src dst : Fin 5)
    (hsd : src ≠ dst) (hst : src ≠ 4) (hdt : dst ≠ 4) :
    Function.Injective (copyPorts src dst) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [copyPorts]

/-- A framed copy reads one record only, including when the source contains
more records. The exact trace is inherited from the actual fixed copy program. -/
theorem copyAt_eval (src dst : Fin 5)
    (hsd : src ≠ dst) (hst : src ≠ 4) (hdt : dst ≠ 4)
    (d : Data) (bits rest : List Bool)
    (hsrc : d.stacks src = record bits ++ rest) (htmp : d.stacks 4 = []) :
    Eval (.call (copyAt src dst)) (13 * bits.length + 18) d (copyAfter src dst bits rest d) := by
  let a : StructuredProgram.State 2 3 :=
    ⟨ParserProgram.pair (d.regs 0) (d.regs 1),
      ExecCNFRecords.ports (record bits ++ rest) (d.stacks dst) []⟩
  let b : StructuredProgram.State 2 3 :=
    ⟨ParserProgram.pair false false, ExecCNFRecords.ports rest (record bits ++ d.stacks dst) []⟩
  have hr := workRegs_injective
  have hs := copyPorts_injective src dst hsd hst hdt
  have ha : embedState workRegs (copyPorts src dst) d a = d := by
    apply embed_eq _ _ hr hs
    · intro i; fin_cases i <;> rfl
    · intro i hi; rfl
    · intro i; fin_cases i
      · exact hsrc
      · rfl
      · exact htmp
    · intro i hi; rfl
  have hb : embedState workRegs (copyPorts src dst) d b = copyAfter src dst bits rest d := by
    apply embed_eq _ _ hr hs
    · intro i; fin_cases i <;> simp [copyAfter, workRegs, b, ParserProgram.pair]
    · intro i hi
      have h0 : i ≠ 0 := by intro he; exact hi ⟨0, he.symm⟩
      have h1 : i ≠ 1 := by intro he; exact hi ⟨1, he.symm⟩
      simp [copyAfter, h0, h1]
    · intro i; fin_cases i <;>
        simp [copyAfter, copyPorts, b, hsd, hst.symm, hdt.symm, htmp]
    · intro i hi
      have hsrc' : i ≠ src := by intro he; exact hi ⟨0, he.symm⟩
      have hdst' : i ≠ dst := by intro he; exact hi ⟨1, he.symm⟩
      simp [copyAfter, hsrc', hdst']
  have ht : Trace ExecCNFRecords.copyProgram (13 * bits.length + 18)
      (a.withPC (some ExecCNFRecords.copyProgram.entry)) (b.withPC none) := by
    convert ExecCNFRecords.copy_record_trace bits rest (d.stacks dst) (d.regs 0) (d.regs 1) using 1 <;> first | (with_reducible_and_instances rfl) | (simp [a, b, StructuredProgram.State.withPC, ExecCNFRecords.copyCfg, record, List.cons_append ])
  have he := eval_call_lifted ExecCNFRecords.copyProgram workRegs (copyPorts src dst) d hr hs ht
  rw [ha, hb] at he
  exact he

private theorem data_ext (a b : Data) (hr : a.regs = b.regs) (hs : a.stacks = b.stacks) : a = b := by
  cases a
  cases b
  simp_all

@[simp] theorem copyAfter_emit (terminal v p f : Bool)
    (bits rest leaves left right : List Bool) :
    copyAfter 0 1 bits rest (data terminal v p f (record bits ++ rest) leaves left right) =
      data terminal false false f rest (record bits ++ leaves) left right := by
  apply data_ext <;> funext i <;> fin_cases i <;> simp [copyAfter ]

@[simp] theorem copyAfter_right (terminal v p f : Bool)
    (bits rest pending leaves left : List Bool) :
    copyAfter 3 0 bits rest (data terminal v p f pending leaves left (record bits ++ rest)) =
      data terminal false false f (record bits ++ pending) leaves left rest := by
  apply data_ext <;> funext i <;> fin_cases i <;> simp [copyAfter ]

@[simp] theorem copyAfter_left (terminal v p f : Bool)
    (bits rest pending leaves right : List Bool) :
    copyAfter 2 0 bits rest (data terminal v p f pending leaves (record bits ++ rest) right) =
      data terminal false false f (record bits ++ pending) leaves rest right := by
  apply data_ext <;> funext i <;> fin_cases i <;> simp [copyAfter ]

end SubexponentialSAT.ExecWorklistProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpFrontend
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.select_singleton_empty _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Syntactic frontend for the variable-parameter SAT algorithm

The external input declares `n` Boolean coordinates. We first normalize the
finite CNF, then enumerate only its syntactically appearing coordinates in
increasing order. The resulting coordinate set is retained through all later
branching; this frontend is not reapplied at sparsification leaves.

All constructions inspect finite syntax. No satisfiability test, choice of a
satisfying assignment, or noncomputable enumeration is used by `prepare`.
-/

namespace SubexponentialSAT.SubexpFrontend

open SAT

theorem literalCode_negate {n : ℕ} (l : Literal (Fin n)) :
    Encoding.literalCode l.negate = negateCode (Encoding.literalCode l) := by
  rcases l with ⟨v, p⟩
  have hd0 : (2 * v.val) / 2 = v.val := by omega
  have hd1 : (2 * v.val + 1) / 2 = v.val := by omega
  have hm0 : (2 * v.val) % 2 = 0 := by omega
  have hm1 : (2 * v.val + 1) % 2 = 1 := by omega
  cases p <;> simp [Encoding.literalCode, Literal.negate, negateCode,
    hd0, hd1, hm0, hm1]

end SubexponentialSAT.SubexpFrontend

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseFrontierProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete LIFO storage for normalized formula bodies.

Stack zero is the current body, stack two is the framed pending list, and stack
three is scratch. Stack one is preserved and may hold the declared variable
count. The list's final false bit is retained; emptiness is tested by peeking,
so an empty frontier never causes an unguarded removal of a sentinel.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseFrontierProgram

open BitProgram StructuredCalls SubexpPostfixControl

theorem pushPair_eval (left right saved pending : List Bool) (terminal v p flag : Bool) :
    Eval pushPair (13 * right.length + 13 * left.length + 36)
      (ExecWorklistProgram.data terminal v p flag pending saved
        (ExecWorklistProgram.record left) (ExecWorklistProgram.record right))
      (ExecWorklistProgram.data terminal false false flag
        (ExecWorklistProgram.record left ++ (ExecWorklistProgram.record right ++ pending))
        saved [] []) := by
  have hb := ExecWorklistProgram.copyAt_eval 3 0 (by decide) (by decide) (by decide)
    (ExecWorklistProgram.data terminal v p flag pending saved
      (ExecWorklistProgram.record left ++ []) (ExecWorklistProgram.record right ++ []))
    right [] rfl rfl
  have ha := ExecWorklistProgram.copyAt_eval 2 0 (by decide) (by decide) (by decide)
    (ExecWorklistProgram.data terminal false false flag
      (ExecWorklistProgram.record right ++ pending) saved (ExecWorklistProgram.record left ++ []) [])
    left [] rfl rfl
  rw [ExecWorklistProgram.copyAfter_right] at hb
  rw [ExecWorklistProgram.copyAfter_left] at ha
  have h := hb.seq ha
  simp only [List.append_nil] at h
  convert h using 1 <;> first | rfl | omega

theorem pushPair_trace (left right saved pending : List Bool) (terminal v p flag : Bool) :
    Trace pushPairProgram (13 * right.length + 13 * left.length + 37)
      ((ExecWorklistProgram.data terminal v p flag pending saved
        (ExecWorklistProgram.record left) (ExecWorklistProgram.record right)).withPC
          (some pushPairProgram.entry))
      ((ExecWorklistProgram.data terminal false false flag
        (ExecWorklistProgram.record left ++ (ExecWorklistProgram.record right ++ pending))
        saved [] []).withPC none) := by
  simpa only [pushPairProgram, Nat.add_assoc] using compiled_halt_trace
    (pushPair_eval left right saved pending terminal v p flag) 2 0

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseFrontierProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramStateFrames
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Reusable data projection and framing for genuine finite subroutine calls.
The projection/embedding functions specify states; executable code uses only
the fixed instruction-port relocation already proved by ProgramLinking. -/

namespace SubexponentialSAT.StructuredCalls

open SubexponentialSAT.BitProgram

@[simp] theorem embedState_project {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (d : State R S)
    (hr : Function.Injective register) (hs : Function.Injective stack) :
    embedState register stack d (projectState register stack d) = d := by
  apply embedState_eq_of_ports register stack d d _ hr hs
  · intro i; rfl
  · intro i hi; rfl
  · intro i; rfl
  · intro i hi; rfl

@[simp] theorem projectState_embed {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hr : Function.Injective register) (hs : Function.Injective stack) :
    projectState register stack (embedState register stack frame d) = d := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    exact embedState_register register stack frame d hr i
  · funext i
    exact embedState_stack register stack frame d hs i

/-- A complete local run can be called directly from an arbitrary caller state. -/
theorem eval_call_from_state {r s l R S : ℕ} (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (d : State R S)
    (hr : Function.Injective register) (hs : Function.Injective stack)
    {n : ℕ} {b : State r s}
    (h : Trace p n ((projectState register stack d).withPC (some p.entry)) (b.withPC none)) :
    Eval (.call (ProgramLinking.liftProgram p register stack)) n
      d (embedState register stack d b) := by
  simpa only [embedState_project register stack d hr hs] using
    eval_call_lifted p register stack d hr hs h

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ArithmeticExpressionSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.ArithmeticExpressionSupport

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem bits_value (n : ℕ) : BinaryArithmetic.toNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp []
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      cases b <;> simp [BinaryArithmetic.toNat, ih, Nat.bit, Nat.add_comm]

end SubexponentialSAT.ArithmeticExpressionSupport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationsProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Preserving encoded clause relations

Two invocations of the concrete subset tester compute equivalence and strict
inclusion. The original encoded clauses occupy stacks 8 and 9 throughout;
stacks 0 through 7 are empty workspace at both boundaries. Registers 10 and
11 return equivalence and strict inclusion, respectively.
-/

namespace SubexponentialSAT.ExecClauseRelationsProgram

open BitProgram StructuredCalls

theorem encodeList_id_map {α : Type*} (enc : α → List Bool) (xs : List α) :
    Encoding.encodeList id (xs.map enc) = Encoding.encodeList enc xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Encoding.encodeList, ih]

theorem contains_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (x : α) (xs : List α) :
    ExecCNF.contains (f x) (xs.map f) = ExecCNF.contains x xs := by
  apply Bool.eq_iff_iff.mpr
  simp only [ExecCNF.contains_true, List.mem_map]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact hf heq ▸ ha
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem subset_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (source target : List α) :
    ExecCNF.subset (source.map f) (target.map f) = ExecCNF.subset source target := by
  induction source with
  | nil => rfl
  | cons x xs ih => simp [ExecCNF.subset, contains_map_injective f hf, ih]

end SubexponentialSAT.ExecClauseRelationsProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete components of the sharp clause/core search from Appendix A.
The guard counts actual framed literals and executes the preserving subset tester.
The complete search and its polynomial resource bound are developed separately below. -/


namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.EncodingLength

theorem length_perm {α : Type*} (enc : α → List Bool)
    {xs ys : List α} (h : xs.Perm ys) :
    (Encoding.encodeList enc xs).length = (Encoding.encodeList enc ys).length := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [Encoding.length_encodeList_cons, ih]
  | swap a b xs => simp only [Encoding.length_encodeList_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem length_reverse {α : Type*} (enc : α → List Bool) (xs : List α) :
    (Encoding.encodeList enc xs.reverse).length = (Encoding.encodeList enc xs).length :=
  length_perm enc (List.reverse_perm xs)

theorem length_le_of_sublist {α : Type*} (enc : α → List Bool)
    {xs ys : List α} (h : xs.Sublist ys) :
    (Encoding.encodeList enc xs).length ≤ (Encoding.encodeList enc ys).length := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih =>
      rw [Encoding.length_encodeList_cons]
      omega
  | cons_cons a h ih =>
      rw [Encoding.length_encodeList_cons, Encoding.length_encodeList_cons]
      omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.EncodingLength

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram

open OAI.Algorithms.SubexponentialSAT.BitProgram OAI.Algorithms.SubexponentialSAT.StructuredCalls

theorem selectedRaw_set {V : Type*} [DecidableEq V]
    (F : List (List (SAT.Literal V))) (c : ℕ) (H : List (SAT.Literal V))
    (hF : ∀ C ∈ F, C.Nodup) :
    ExecCNF.formulaSet (selectedRaw F c H) =
      DisjointBranch.selected (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H) := by
  ext D
  simp only [ExecCNF.mem_formulaSet, DisjointBranch.mem_selected]
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨hCF, htest⟩ := List.mem_filter.mp hC
    obtain ⟨hc, hsub⟩ := Bool.and_eq_true_iff.mp htest
    have hcard := List.toFinset_card_of_nodup (hF C hCF)
    exact ⟨⟨C, hCF, rfl⟩, hcard.trans (of_decide_eq_true hc),
      (ExecCNF.subset_true H C).mp hsub⟩
  · rintro ⟨⟨C, hCF, rfl⟩, hc, hsub⟩
    refine ⟨C, List.mem_filter.mpr ⟨hCF, ?_⟩, rfl⟩
    apply Bool.and_eq_true_iff.mpr
    have hcard := List.toFinset_card_of_nodup (hF C hCF)
    exact ⟨decide_eq_true (hcard.symm.trans hc), (ExecCNF.subset_true H C).mpr hsub⟩

theorem selectedRaw_length {V : Type*} [DecidableEq V]
    (F : List (List (SAT.Literal V))) (c : ℕ) (H : List (SAT.Literal V))
    (hF : ∀ C ∈ F, C.Nodup) (hdistinct : (F.map ExecCNF.clauseSet).Nodup) :
    (selectedRaw F c H).length =
      SparsePriority.degree (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H) := by
  have hn : ((selectedRaw F c H).map ExecCNF.clauseSet).Nodup :=
    (List.Sublist.map ExecCNF.clauseSet List.filter_sublist).nodup hdistinct
  have hc := List.toFinset_card_of_nodup hn
  change (ExecCNF.formulaSet (selectedRaw F c H)).card = _ at hc
  rw [selectedRaw_set F c H hF, List.length_map] at hc
  exact hc.symm

theorem selectedRaw_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (F : List (List α)) (c : ℕ) (H : List α) :
    selectedRaw (F.map (List.map f)) c (H.map f) = (selectedRaw F c H).map (List.map f) := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    cases h : decide (C.length = c) && ExecCNF.subset H C <;>
      simp [selectedRaw, List.length_map,
        ExecClauseRelationsProgram.subset_map_injective f hf, h] at ih ⊢
    all_goals exact ih

theorem masked_sublist {α : Type*} (mask : List Bool) (C : List α) :
    (masked mask C).Sublist C := by
  induction C generalizing mask with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [masked]
    split
    · exact .cons_cons x (ih mask.tail)
    · exact .cons x (ih mask.tail)

theorem masked_map {α β : Type*} (f : α → β) (mask : List Bool) (C : List α) :
    masked mask (C.map f) = (masked mask C).map f := by
  induction C generalizing mask with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, masked]; split <;> simp [ih]

theorem masked_membership {α : Type*} [DecidableEq α] (C : List α) (H : Finset α)
    (suffix : List Bool) :
    masked (C.map (fun x => decide (x ∈ H)) ++ suffix) C = C.filter (fun x => decide (x ∈ H)) := by
  induction C with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x ∈ H <;> simp [masked, hx, ih]

theorem exists_masked {α : Type*} [DecidableEq α] (k : ℕ) (C : List α) (H : Finset α)
    (hC : C.length ≤ k) (hH : H ⊆ C.toFinset) :
    ∃ mask ∈ masks k, (masked mask C).toFinset = H := by
  let mask := C.map (fun x => decide (x ∈ H)) ++ List.replicate (k - C.length) false
  refine ⟨mask, (mem_masks mask k).mpr ?_, ?_⟩
  · simp [mask, Nat.add_sub_of_le hC]
  · rw [show masked mask C = C.filter (fun x => decide (x ∈ H)) from masked_membership C H _]
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨by simpa using hH h, h⟩⟩

theorem rawCandidates_complete {α : Type*} [DecidableEq α]
    (k : ℕ) (F : List (List α)) (C : List α) (H : Finset α)
    (hC : C ∈ F) (hwidth : C.length ≤ k) (hH : H ⊆ C.toFinset) :
    ∃ core, (C.length, core) ∈ rawCandidates k F ∧ core.toFinset = H ∧ core.Sublist C := by
  obtain ⟨mask, hm, he⟩ := exists_masked k C H hwidth hH
  refine ⟨masked mask C, ?_, he, masked_sublist mask C⟩
  exact List.mem_flatMap.mpr ⟨C, hC, List.mem_map.mpr ⟨mask, hm, rfl⟩⟩

theorem rawCandidate_spec {α : Type*} (k : ℕ) (F : List (List α)) (c : ℕ) (H : List α)
    (h : (c, H) ∈ rawCandidates k F) :
    ∃ C ∈ F, C.length = c ∧ H.Sublist C := by
  obtain ⟨C, hC, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨mask, _, hp⟩ := List.mem_map.mp hm
  obtain ⟨hc, hH⟩ := Prod.mk.inj hp
  exact ⟨C, hC, hc, hH ▸ masked_sublist mask C⟩

theorem represent_core {n : ℕ} (k : ℕ) (F : List (List (SAT.Literal (Fin n))))
    (c : ℕ) (H : SAT.Clause (Fin n))
    (hwidth : ∀ C ∈ F, C.length ≤ k) (hnodup : ∀ C ∈ F, C.Nodup)
    (hdegree : 0 < SparsePriority.degree (ExecCNF.formulaSet F) c H) :
    ∃ core, (c, core) ∈ rawCandidates k F ∧ ExecCNF.clauseSet core = H ∧ core.length = H.card := by
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hdegree
  obtain ⟨hCF, hc, hH⟩ := DisjointBranch.mem_selected.mp hC
  obtain ⟨rawC, hrawC, rfl⟩ := ExecCNF.mem_formulaSet.mp hCF
  have hrawlen : rawC.length = c :=
    (List.toFinset_card_of_nodup (hnodup rawC hrawC)).symm.trans hc
  obtain ⟨core, hcore, he, hsub⟩ :=
    rawCandidates_complete k F rawC H hrawC (hwidth rawC hrawC) hH
  have hnodupCore := hsub.nodup (hnodup rawC hrawC)
  refine ⟨core, hrawlen ▸ hcore, he, ?_⟩
  exact (List.toFinset_card_of_nodup hnodupCore).symm.trans (congrArg Finset.card he)

/-- Source-level negative evidence obtained after every finite candidate fails. -/
theorem select_none_of_raw_failure {n : ℕ} (k : ℕ)
    (F : List (List (SAT.Literal (Fin n)))) (M : ℕ) (hM : 0 < M)
    (hwidth : ∀ C ∈ F, C.length ≤ k) (hnodup : ∀ C ∈ F, C.Nodup)
    (hdistinct : (F.map ExecCNF.clauseSet).Nodup)
    (hfail : ∀ c core, (c, core) ∈ rawCandidates k F → 0 < core.length → core.length < c →
      (selectedRaw F c core).length < M ^ (c - core.length)) :
    SparsePriority.select (ExecCNF.formulaSet F) M = none := by
  apply SparsePriority.select_eq_none_of_degrees
  intro c H hH hc
  by_cases hz : SparsePriority.degree (ExecCNF.formulaSet F) c H = 0
  · rw [hz]
    exact pow_pos hM _
  obtain ⟨core, hcore, he, hlen⟩ := represent_core k F c H hwidth hnodup (Nat.pos_of_ne_zero hz)
  have hf := hfail c core hcore (by omega) (by omega)
  simpa only [selectedRaw_length F c core hnodup hdistinct, he, hlen] using hf

theorem RawPriority.toPriority {n : ℕ} {k : ℕ} {F : List (List (SAT.Literal (Fin n)))}
    {M c : ℕ} {H : List (SAT.Literal (Fin n))} (h : RawPriority k F M c H) (hM : 0 < M)
    (hwidth : ∀ C ∈ F, C.length ≤ k) (hnodup : ∀ C ∈ F, C.Nodup)
    (hdistinct : (F.map ExecCNF.clauseSet).Nodup) :
    SparsePriority.Priority (ExecCNF.formulaSet F) M c (ExecCNF.clauseSet H) := by
  obtain ⟨C, hCF, hc, hsub⟩ := rawCandidate_spec k F c H h.candidate
  have hHnodup := hsub.nodup (hnodup C hCF)
  have hHcard : (ExecCNF.clauseSet H).card = H.length := List.toFinset_card_of_nodup hHnodup
  have hCcard : (ExecCNF.clauseSet C).card = c :=
    (List.toFinset_card_of_nodup (hnodup C hCF)).trans hc
  refine ⟨⟨ExecCNF.clauseSet C, ExecCNF.mem_formulaSet.mpr ⟨C, hCF, rfl⟩, hCcard, ?_⟩,
    hHcard.symm ▸ h.core_nonempty, hHcard.symm ▸ h.core_proper, ?_, ?_, ?_⟩
  · intro l hl
    exact ExecCNF.mem_clauseSet.mpr (hsub.subset (ExecCNF.mem_clauseSet.mp hl))
  · simpa only [hHcard, selectedRaw_length F c H hnodup hdistinct] using h.threshold
  · intro d S hS hSd hdc
    by_cases hz : SparsePriority.degree (ExecCNF.formulaSet F) d S = 0
    · rw [hz]; exact pow_pos hM _
    obtain ⟨core, hcore, he, hlen⟩ := represent_core k F d S hwidth hnodup (Nat.pos_of_ne_zero hz)
    have hf := h.minimum d core hcore (by omega) (by omega) hdc
    simpa only [selectedRaw_length F d core hnodup hdistinct, he, hlen] using hf
  · intro S hHS hSc
    by_cases hz : SparsePriority.degree (ExecCNF.formulaSet F) c S = 0
    · rw [hz]; exact pow_pos hM _
    obtain ⟨core, hcore, he, hlen⟩ := represent_core k F c S hwidth hnodup (Nat.pos_of_ne_zero hz)
    have hf := h.maximum core hcore (by omega) (by omega)
    simpa only [selectedRaw_length F c core hnodup hdistinct, he, hlen] using hf

namespace ThresholdPower

theorem runtime_polynomial (exponent : ℕ) (base : List Bool) :
    PowerPrograms.runtimeBound base exponent.bits + 4 * exponent.bits.length + 3 ≤
      (100 * (exponent + 1) ^ 2 + 20 * (exponent + 1) * (exponent.bits.length + 1) + 6) *
        (base.length + 1) ^ 2 := by
  simp only [PowerPrograms.runtimeBound, PowerPrograms.workBound,
    PowerPrograms.callbackBound, ArithmeticExpressionSupport.bits_value]
  have hsq : 1 ≤ (base.length + 1) ^ 2 := one_le_pow₀ (by omega)
  have hinner : 2 + (exponent + 1) * base.length ≤
      2 * (exponent + 1) * (base.length + 1) := by
    ring_nf
    omega
  have hmain := Nat.mul_le_mul_left (exponent * (50 * (base.length + 1))) hinner
  have hexp : exponent ≤ exponent + 1 := by omega
  have hmain' := Nat.mul_le_mul_right
    (100 * (exponent + 1) * (base.length + 1) ^ 2) hexp
  have htail : (exponent + 1) * (16 * exponent.bits.length + 16) +
      4 * exponent.bits.length + 6 ≤
      20 * (exponent + 1) * (exponent.bits.length + 1) + 6 := by
    ring_nf
    omega
  have hprod := Nat.mul_le_mul_left
    (20 * (exponent + 1) * (exponent.bits.length + 1) + 6) hsq
  nlinarith only [hmain, hmain', htail, hprod]

end ThresholdPower

namespace Selector

theorem formulaCode_selectedFamily_length_le (F : Formula) (H : Clause) (width : List Bool) :
    (Filter.formulaCode (selectedFamily F H width)).length ≤ (Filter.formulaCode F).length := by
  unfold selectedFamily Filter.formulaCode
  rw [EncodingLength.length_reverse]
  exact EncodingLength.length_le_of_sublist Filter.clauseCode List.filter_sublist

theorem rawCandidate_witness {α : Type*} (k : ℕ) (F : List (List α)) (c : ℕ) (H : List α)
    (h : (c, H) ∈ rawCandidates k F) :
    ∃ C ∈ F, ∃ mask, mask.length = k ∧ C.length = c ∧ masked mask C = H := by
  obtain ⟨C, hCF, hC⟩ := List.mem_flatMap.mp h
  obtain ⟨mask, hm, heq⟩ := List.mem_map.mp hC
  obtain ⟨hc, hH⟩ := Prod.mk.inj heq
  exact ⟨C, hCF, mask, (mem_masks mask k).mp hm, hc, hH⟩

theorem rawCandidate_map {α β : Type*} (f : α → β) (k : ℕ) (F : List (List α))
    (c : ℕ) (H : List α) (hraw : (c, H) ∈ rawCandidates k F) :
    (c, H.map f) ∈ rawCandidates k (F.map (List.map f)) := by
  obtain ⟨C, hCF, mask, hm, hc, hH⟩ := rawCandidate_witness k F c H hraw
  apply List.mem_flatMap.mpr
  refine ⟨C.map f, List.mem_map.mpr ⟨C, hCF, rfl⟩,
    List.mem_map.mpr ⟨mask, (mem_masks mask k).mpr hm, ?_⟩⟩
  simp [List.length_map, hc, masked_map, hH]

theorem rawPriority_of_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (k : ℕ) (F : List (List α)) (M c : ℕ)
    (word : List β) (priority : RawPriority k (F.map (List.map f)) M c word) :
    ∃ H : List α, H.map f = word ∧ RawPriority k F M c H := by
  obtain ⟨Cword, hCF, mask, hm, hc, hH⟩ :=
    rawCandidate_witness k (F.map (List.map f)) c word priority.candidate
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hCF
  let H := masked mask C
  have hmap : H.map f = word := by simpa only [masked_map] using hH
  have hlen : H.length = word.length := by rw [← hmap, List.length_map]
  have hclen : C.length = c := by simpa only [List.length_map] using hc
  refine ⟨H, hmap, ?_⟩
  constructor
  · apply List.mem_flatMap.mpr
    exact ⟨C, hC, List.mem_map.mpr ⟨mask, (mem_masks mask k).mpr hm, by simp [hclen, H]⟩⟩
  · simpa only [hlen] using priority.core_nonempty
  · simpa only [hlen] using priority.core_proper
  · have ht := priority.threshold
    rw [← hmap, List.length_map, selectedRaw_map f hf, List.length_map] at ht
    exact ht
  · intro d core hraw hpos hproper hdc
    have hh := priority.minimum d (core.map f) (rawCandidate_map f k F d core hraw)
      (by simpa only [List.length_map] using hpos)
      (by simpa only [List.length_map] using hproper) hdc
    simpa only [List.length_map, selectedRaw_map f hf] using hh
  · intro core hraw hlarge hproper
    have hh := priority.maximum (core.map f) (rawCandidate_map f k F c core hraw)
      (by simpa only [List.length_map, ← hlen] using hlarge)
      (by simpa only [List.length_map] using hproper)
    simpa only [List.length_map, selectedRaw_map f hf] using hh

theorem widthFamily_code_length_le (F : Formula) (width : List Bool) :
    (Filter.formulaCode (widthFamily F width)).length ≤ (Filter.formulaCode F).length :=
  formulaCode_selectedFamily_length_le F [] width

theorem familyInitBound_le (F : Formula) (width : List Bool) :
    familyInitBound F width ≤ 1000 * ((Filter.formulaCode F).length + width.length + 2) ^ 3 := by
  let L := (Filter.formulaCode F).length + width.length + 2
  have hf := widthFamily_code_length_le F width
  have hlin : L ≤ L ^ 3 := Nat.le_self_pow (by decide) L
  have hL : 1 ≤ L ^ 3 := by apply one_le_pow₀; dsimp [L]; omega
  change _ ≤ 1000 * L ^ 3
  unfold familyInitBound
  change 3 + (2 * width.length + 1) + (7 * (Filter.formulaCode F).length + 5) +
    (600 * L ^ 3 + 3) + 5 + (6 * (Filter.formulaCode (widthFamily F width)).length + 6) ≤ _
  have hF : (Filter.formulaCode F).length ≤ L := by dsimp [L]; omega
  have hW : width.length ≤ L := by dsimp [L]; omega
  have hF3 := hF.trans hlin
  have hW3 := hW.trans hlin
  omega

theorem parameterInitBound_le (F : Formula) (base size : List Bool) (c exponent : ℕ) :
    parameterInitBound exponent size base (Filter.formulaCode (widthFamily F c.bits)) ≤
      (powerCoefficient exponent + 2 * size.length + 14) * inputVolume F base ^ 2 := by
  let V := inputVolume F base
  have hp := ThresholdPower.runtime_polynomial exponent base
  change PowerPrograms.runtimeBound base exponent.bits + 4 * exponent.bits.length + 3 ≤
    powerCoefficient exponent * (base.length + 1) ^ 2 at hp
  have hb : base.length + 1 ≤ V := by dsimp [V, inputVolume]; omega
  have hp' := hp.trans (Nat.mul_le_mul_left (powerCoefficient exponent) (Nat.pow_le_pow_left hb 2))
  have hV : 1 ≤ V := by dsimp [V, inputVolume]; omega
  have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV
  have hlin : V ≤ V ^ 2 := Nat.le_self_pow (by decide) V
  have hf := widthFamily_code_length_le F c.bits
  have hfamily : (Filter.formulaCode (widthFamily F c.bits)).length ≤ V ^ 2 := by
    have hF : (Filter.formulaCode F).length ≤ V := by dsimp [V, inputVolume]; omega
    exact hf.trans (hF.trans hlin)
  have hconst := Nat.mul_le_mul_left (2 * size.length + 7) hV2
  unfold parameterInitBound
  change _ ≤ (powerCoefficient exponent + 2 * size.length + 14) * V ^ 2
  nlinarith only [hp', hfamily, hconst]

theorem phaseVolume_le (F : Formula) (base : List Bool) (c h : ℕ) (mask : List Bool) :
    phaseVolume F base c h mask ≤ phaseScale c h mask * inputVolume F base := by
  let V := inputVolume F base
  have hV : 1 ≤ V := by dsimp [V, inputVolume]; omega
  have hF : (Filter.formulaCode F).length ≤ V := by dsimp [V, inputVolume]; omega
  have hb : base.length ≤ V := by dsimp [V, inputVolume]; omega
  have hf := widthFamily_code_length_le F c.bits
  have hprod := Nat.mul_le_mul_left (c - h) hb
  have hc := Nat.mul_le_mul_left (mask.length + c.bits.length + h.bits.length + 2) hV
  unfold phaseVolume phaseScale
  change _ ≤ (2 + mask.length + c.bits.length + h.bits.length + (c - h) + 2) * V
  nlinarith only [hF, hf, hprod, hc]

theorem phaseBound_polynomial (F : Formula) (base : List Bool) (c h : ℕ) (mask : List Bool) :
    phaseBound F base c h mask ≤ phaseCoefficient c h mask * inputVolume F base ^ 4 := by
  let V := inputVolume F base
  have hV : 1 ≤ V := by dsimp [V, inputVolume]; omega
  have hV4 : 1 ≤ V ^ 4 := one_le_pow₀ hV
  have hlin : V ≤ V ^ 4 := Nat.le_self_pow (by decide) V
  have hsq : V ^ 2 ≤ V ^ 4 := pow_le_pow_right₀ hV (by decide)
  have hcube : V ^ 3 ≤ V ^ 4 := pow_le_pow_right₀ hV (by decide)
  have hsize : (Filter.formulaCode F).length + c.bits.length + 2 ≤ (c.bits.length + 2) * V := by
    have hvf : (Filter.formulaCode F).length + 1 ≤ V := by dsimp [V, inputVolume]; omega
    have hh := Nat.mul_le_mul_left (c.bits.length + 1) hV
    nlinarith only [hvf, hh]
  have hf := (familyInitBound_le F c.bits).trans
    (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hsize 3))
  rw [mul_pow, ← Nat.mul_assoc] at hf
  have hf' := hf.trans (Nat.mul_le_mul_left (1000 * (c.bits.length + 2) ^ 3) hcube)
  have hp := (parameterInitBound_le F base h.bits c (c - h)).trans
    (Nat.mul_le_mul_left (powerCoefficient (c - h) + 2 * h.bits.length + 14) hsq)
  have hv := phaseVolume_le F base c h mask
  have hv4 := Nat.mul_le_mul_left 3000 (Nat.pow_le_pow_left hv 4)
  rw [mul_pow, ← Nat.mul_assoc] at hv4
  have hclean := Nat.mul_le_mul_left (10 * phaseScale c h mask) hlin
  have hconst := Nat.mul_le_mul_left 15 hV4
  unfold phaseBound phaseCoefficient
  change _ ≤ (1000 * (c.bits.length + 2) ^ 3 +
    (powerCoefficient (c - h) + 2 * h.bits.length + 14) +
    3000 * phaseScale c h mask ^ 4 + (10 * phaseScale c h mask + 15)) * V ^ 4
  nlinarith only [hf', hp, hv4, hv, hclean, hconst]

theorem chainBudget_polynomial (F : Formula) (base : List Bool) (ps : List (ℕ × ℕ × List Bool)) :
    chainBudget F base ps ≤
      ((ps.map fun p => phaseCoefficient p.1 p.2.1 p.2.2).sum + 2 * ps.length) *
        inputVolume F base ^ 4 := by
  have hV : 1 ≤ inputVolume F base ^ 4 := by
    apply one_le_pow₀
    unfold inputVolume
    omega
  induction ps with
  | nil => simp [chainBudget]
  | cons p ps ih =>
    have hp := phaseBound_polynomial F base p.1 p.2.1 p.2.2
    simp only [chainBudget, List.map_cons, List.sum_cons, List.length_cons] at *
    nlinarith only [ih, hp, hV]

theorem commandBound_polynomial (k : ℕ) (F : Formula) (base : List Bool) :
    1 + chainBudget F base (passes k) ≤ selectorCoefficient k * inputVolume F base ^ 4 := by
  have hc := chainBudget_polynomial F base (passes k)
  have hV : 1 ≤ inputVolume F base ^ 4 := by
    apply one_le_pow₀
    unfold inputVolume
    omega
  unfold selectorCoefficient
  nlinarith only [hc, hV]

theorem Boundary.stack_length_le (F : Formula) (base : List Bool) (d : Data)
    (hd : Boundary F base d) (i : Fin 24) : (d.stacks i).length ≤ inputVolume F base := by
  by_cases hi13 : i = 13
  · subst i; rw [hd.formula_word]; unfold inputVolume; omega
  by_cases hi19 : i = 19
  · subst i; rw [hd.parameter_word]; unfold inputVolume; omega
  rw [hd.scratch i hi13 hi19]
  simp

theorem Boundary.dataBits_le (F : Formula) (base : List Bool) (d : Data)
    (hd : Boundary F base d) {l : ℕ} (pc : Option (Fin l)) :
    dataBits (d.withPC pc) ≤ 24 * inputVolume F base := by
  unfold dataBits
  calc
    _ ≤ ∑ _ : Fin 24, inputVolume F base := by
      apply Finset.sum_le_sum
      intro i _
      exact hd.stack_length_le F base d i
    _ = _ := by simp

theorem command_execution (k : ℕ) (F : Formula) (base : List Bool) (d : Data)
    (hd : Boundary F base d) (hwidth : ∀ C ∈ F, C.length ≤ k) :
    ∃ t ≤ selectorCoefficient k * inputVolume F base ^ 4, ∃ e : Data,
      Eval (command k) t d e ∧
      (∀ i : Fin 24, i ≠ 9 → i ≠ 12 → e.stacks i = d.stacks i) ∧
      (e.regs 23 = false → e.stacks = d.stacks ∧
        ∀ c H, (c, H) ∈ rawCandidates k F → 0 < H.length → H.length < c →
          (selectedRaw F c H).length < BinaryArithmetic.toNat base ^ (c - H.length)) ∧
      (e.regs 23 = true → ∃ c H, RawPriority k F (BinaryArithmetic.toNat base) c H ∧
        e.stacks 9 = Filter.clauseCode H ∧
        e.stacks 12 = Filter.formulaCode (selectedRaw F c H)) ∧
      (∀ prefixSteps intermediate, prefixSteps ≤ t →
        Trace (program k) prefixSteps (d.withPC (some (program k).entry)) intermediate →
        ∀ i, (intermediate.stacks i).length ≤
          (selectorCoefficient k + 24) * inputVolume F base ^ 4) := by
  obtain ⟨t, ht, e, he, hframe, hmiss, hhit⟩ := command_eval_q684 k F base d hd hwidth
  have ht' := ht.trans (commandBound_polynomial k F base)
  refine ⟨t, ht', e, he, hframe, hmiss, hhit, ?_⟩
  intro prefixSteps intermediate hprefix htrace i
  have hl := StructuredSpace.local_stack_bound (program k)
    (steps := t) (hd.dataBits_le F base d (some (program k).entry))
    prefixSteps intermediate hprefix htrace i
  have hV : inputVolume F base ≤ inputVolume F base ^ 4 := Nat.le_self_pow (by decide) _
  nlinarith only [hl, ht', hV]

theorem command_execution_map {α : Type*} [DecidableEq α]
    (f : α → List Bool) (hf : Function.Injective f) (k : ℕ) (F : List (List α))
    (base : List Bool) (d : Data)
    (hd : Boundary (F.map (List.map f)) base d) (hwidth : ∀ C ∈ F, C.length ≤ k) :
    ∃ t ≤ selectorCoefficient k * inputVolume (F.map (List.map f)) base ^ 4, ∃ e : Data,
      Eval (command k) t d e ∧
      (∀ i : Fin 24, i ≠ 9 → i ≠ 12 → e.stacks i = d.stacks i) ∧
      (e.regs 23 = false → e.stacks = d.stacks ∧
        ∀ c H, (c, H) ∈ rawCandidates k F → 0 < H.length → H.length < c →
          (selectedRaw F c H).length < BinaryArithmetic.toNat base ^ (c - H.length)) ∧
      (e.regs 23 = true → ∃ c H, RawPriority k F (BinaryArithmetic.toNat base) c H ∧
        e.stacks 9 = Filter.clauseCode (H.map f) ∧
        e.stacks 12 = Filter.formulaCode ((selectedRaw F c H).map (List.map f))) ∧
      (∀ prefixSteps intermediate, prefixSteps ≤ t →
        Trace (program k) prefixSteps (d.withPC (some (program k).entry)) intermediate →
        ∀ i, (intermediate.stacks i).length ≤
          (selectorCoefficient k + 24) * inputVolume (F.map (List.map f)) base ^ 4) := by
  have hw : ∀ C ∈ F.map (List.map f), C.length ≤ k := by
    intro C hC
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
    simpa only [List.length_map] using hwidth D hD
  obtain ⟨t, ht, e, he, hframe, hmiss, hhit, hspace⟩ :=
    command_execution k (F.map (List.map f)) base d hd hw
  refine ⟨t, ht, e, he, hframe, ?_, ?_, hspace⟩
  · intro hfalse
    obtain ⟨hs, hfails⟩ := hmiss hfalse
    refine ⟨hs, ?_⟩
    intro c H hraw hpos hproper
    have hh := hfails c (H.map f) (rawCandidate_map f k F c H hraw)
      (by simpa only [List.length_map] using hpos)
      (by simpa only [List.length_map] using hproper)
    simpa only [selectedRaw_map f hf, List.length_map] using hh
  · intro htrue
    obtain ⟨c, word, hpriority, h9, h12⟩ := hhit htrue
    obtain ⟨H, hH, hpriority'⟩ := rawPriority_of_map f hf k F (BinaryArithmetic.toNat base) c word hpriority
    refine ⟨c, H, hpriority', ?_, ?_⟩
    · simpa only [hH] using h9
    · simpa only [← hH, selectedRaw_map f hf] using h12

end Selector

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationScanEncoding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Exact natural-code interfaces for the fixed encoded relation scanner. -/
namespace SubexponentialSAT.ExecClauseRelationScan
open BitProgram StructuredCalls

theorem encodeClause_codes (C : List ℕ) :
    encodeClause (codeClause C) = Encoding.encodeList Encoding.encodeNat C :=
  ExecClauseRelationsProgram.encodeList_id_map _ _

theorem encodeFormula_codes (F : List (List ℕ)) :
    encodeFormula (codeFormula F) =
      Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) F := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    simp only [encodeFormula, codeFormula, List.map_cons, Encoding.encodeList,
      encodeClause_codes]
    exact congrArg (fun tail => true :: Encoding.frame
      (Encoding.encodeList Encoding.encodeNat C) ++ tail) ih

end SubexponentialSAT.ExecClauseRelationScan

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFSemanticHelpers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.cleanLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.equivalent_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.strictSubset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.tautology_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.check_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.clauseSet_difference _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.clauseSet_intersection _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.core_nonempty_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.dedupClauses_length _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.dedupLiterals_length _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Exact list identities used when composing executable CNF filters. -/
namespace SubexponentialSAT.Encoding
universe u

/-- Filtering discards complete frames; this bound needs no property of the
payload encoder. -/
theorem length_encodeList_filter_le {α : Type u} (enc : α → List Bool)
    (keep : α → Bool) (values : List α) :
    (encodeList enc (values.filter keep)).length ≤ (encodeList enc values).length := by
  induction values with
  | nil => simp
  | cons a values ih =>
    cases h : keep a with
    | false =>
      simp [ h, length_encodeList_cons] ; omega
    | true =>
      simp [ h, length_encodeList_cons] ; omega

end SubexponentialSAT.Encoding

namespace SubexponentialSAT.ExecCNF
universe u
variable {α : Type u} [DecidableEq α]

/-- Clause deduplication retains a subsequence of the original payloads. -/
theorem length_encodeList_dedupClauses_le (enc : Clause α → List Bool) (F : Formula α) :
    (Encoding.encodeList enc (dedupClauses F)).length ≤
      (Encoding.encodeList enc F).length := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    by_cases h : F.any (fun D => equivalent C D) = true
    · simp [dedupClauses, h, Encoding.length_encodeList_cons] ; omega
    · simp [dedupClauses, h, Encoding.length_encodeList_cons] ; omega

/-- Absorption cannot increase the serialized formula length, even when the
payload encoder uses unequal-length clause encodings. -/
theorem length_encodeList_absorb_le (enc : Clause α → List Bool) (F : Formula α) :
    (Encoding.encodeList enc (absorb F)).length ≤
      (Encoding.encodeList enc F).length := by
  unfold absorb
  exact (Encoding.length_encodeList_filter_le enc _ _).trans
    (length_encodeList_dedupClauses_le enc F)

end SubexponentialSAT.ExecCNF

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFCodeTransport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Exact list transport through literal codes

These equalities preserve clause order and the last-occurrence conventions.
They connect the encoded normalization programs to the typed executable CNF
operations, rather than identifying only their finite-set semantics.
-/

namespace SubexponentialSAT.ExecCNFCodeTransport

open ExecCNF

universe u v
variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
private theorem filter_map_comm (f : α → β) (p : α → Bool) (q : β → Bool)
    (h : ∀ x, q (f x) = p x) (L : List α) :
    (L.map f).filter q = (L.filter p).map f := by
  induction L with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [ h, hx, ih]

@[simp] theorem removeTautologies_map (f : α → β) (hf : Function.Injective f)
    (negα : α → α) (negβ : β → β) (hn : ∀ x, f (negα x) = negβ (f x))
    (F : Formula α) : removeTautologies negβ (F.map (List.map f)) =
      (removeTautologies negα F).map (List.map f) := by
  apply filter_map_comm (List.map f)
  intro C
  simp only [tautology_map f hf negα negβ hn]

@[simp] theorem absorb_map (f : α → β) (hf : Function.Injective f)
    (F : Formula α) : absorb (F.map (List.map f)) = (absorb F).map (List.map f) := by
  unfold absorb
  rw [dedupClauses_map f hf]
  apply filter_map_comm (List.map f)
  intro C
  simp only [List.any_map, Function.comp_def, strictSubset_map f hf]

@[simp] theorem normalize_map (f : α → β) (hf : Function.Injective f)
    (negα : α → α) (negβ : β → β) (hn : ∀ x, f (negα x) = negβ (f x))
    (F : Formula α) : ExecCNF.normalize negβ (F.map (List.map f)) =
      (ExecCNF.normalize negα F).map (List.map f) := by
  simp only [ExecCNF.normalize, cleanLiterals_map f hf,
    removeTautologies_map f hf negα negβ hn, absorb_map f hf]

@[simp] theorem eraseClauses_map (f : α → β) (hf : Function.Injective f)
    (F S : Formula α) : eraseClauses (F.map (List.map f)) (S.map (List.map f)) =
      (eraseClauses F S).map (List.map f) := by
  apply filter_map_comm (List.map f)
  intro C
  simp only [List.any_map, Function.comp_def, equivalent_map f hf]

/-- The actual petal filter commutes with injective literal encoding. -/
theorem petal_filter_map (f : α → β) (hf : Function.Injective f)
    (C H : Clause α) :
    (C.map f).filter (fun x => !decide (x ∈ H.map f)) =
      (C.filter (fun x => !decide (x ∈ H))).map f := by
  apply filter_map_comm f
  intro x
  simp [List.mem_map, hf.eq_iff]

theorem petal_family_map (f : α → β) (hf : Function.Injective f)
    (G : Formula α) (H : Clause α) :
    (G.map (List.map f)).map (fun C => C.filter (fun x => !decide (x ∈ H.map f))) =
      (G.map (fun C => C.filter (fun x => !decide (x ∈ H)))).map (List.map f) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro C _
  exact petal_filter_map f hf C H

end SubexponentialSAT.ExecCNFCodeTransport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNegatedQueryProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Preserving complemented-literal queries

The clause iterator supplies a literal's unary word in reverse order. This
fixed program preserves that query on stack 0 and writes the reversed unary
word for the opposite literal on stack 1. Stacks 2 and 3 are empty workspaces
on entry and return. All costs below count actual finite-program transitions.
-/

namespace SubexponentialSAT.SubexpNegatedQueryProgram

open BitProgram StructuredCalls
open ParserProgram (pair)

theorem negateCode_le (c : ℕ) : SubexpFrontend.negateCode c ≤ c + 1 := by
  unfold SubexpFrontend.negateCode
  split <;> omega

end SubexponentialSAT.SubexpNegatedQueryProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNormalizationProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!+# Fixed-control encoded CNF normalization

The common boundary uses stack 13 for the formula and empty work stacks.
Literal cleanup and tautology removal are lifted into that boundary here;
clause deduplication and strict-subset deletion use the same boundary.
-/

namespace SubexponentialSAT.SubexpNormalizationProgram

open BitProgram StructuredCalls

theorem clauseCode_fields (C : List ℕ) :
    ExecClauseRelationScan.encodeClause (C.map Encoding.encodeNat) =
      ExecCleanLiteralsProgram.clauseCode C := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    simpa [ExecClauseRelationScan.encodeClause, ExecCleanLiteralsProgram.clauseCode,
      Encoding.encodeList] using ih

theorem formulaCode_fields (F : List (List ℕ)) :
    ExecClauseRelationScan.encodeFormula (bitFields F) = formulaCode F := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    simpa [ExecClauseRelationScan.encodeFormula, bitFields, formulaCode,
      ExecCleanLiteralsProgram.formulaCode, Encoding.encodeList, clauseCode_fields] using ih

end SubexponentialSAT.SubexpNormalizationProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCoreChildProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual encoded construction of the core child

The caller supplies a forward encoded core clause on stack 9, an encoded
selected family on stack 12, and the parent formula on stack 13. All other
stacks are empty. The program builds the core record, removes every clause
equivalent to a selected clause, restores record order, and calls the concrete
absorber. The result is on stack 13; every other stack is empty.

The finite program does not depend on any of its three input values. The
equivalence tests, framing, reversal, and absorption are actual bit programs.
-/

namespace SubexponentialSAT.ExecCoreChildProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)
open ExecClauseFiltersProgram


/-- The returned child adds at most the serialized core record to the parent
length. This is independent of list order and duplicate literal encodings. -/
theorem result_length_le (F selected : List (List ℕ)) (H : List ℕ) :
    (formulaCode (result F selected H)).length ≤
      (formulaCode F).length + 2 * (clauseCode H).length + 2 := by
  have hfilter := Encoding.length_encodeList_filter_le clauseCode
    (fun C => !(selected.any fun D => ExecCNF.equivalent C D)) F
  have habsorb := ExecCNF.length_encodeList_absorb_le clauseCode
    (H :: ExecCNF.eraseClauses F selected)
  change (formulaCode (ExecCNF.eraseClauses F selected)).length ≤ (formulaCode F).length at hfilter
  change (formulaCode (result F selected H)).length ≤
    (Encoding.encodeList clauseCode (H :: ExecCNF.eraseClauses F selected)).length at habsorb
  rw [Encoding.length_encodeList_cons] at habsorb
  change (formulaCode (result F selected H)).length ≤ 2 * (clauseCode H).length + 2 +
    (formulaCode (ExecCNF.eraseClauses F selected)).length at habsorb
  omega

theorem result_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f)
    (F selected : List (List α)) (H : List α) :
    result (F.map (List.map f)) (selected.map (List.map f)) (H.map f) =
      (result F selected H).map (List.map f) := by
  simp only [result, ExecCNFCodeTransport.eraseClauses_map f hf,
    ← List.map_cons, ExecCNFCodeTransport.absorb_map f hf]

end SubexponentialSAT.ExecCoreChildProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecBranchControllerSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Actual copying, child calls, and framed output for the two-child controller.
Ports 0--6 hold pending work, leaves, both outputs, parent, core, and selection.
Ports 7--22 are a reusable 16-stack child workspace. -/

namespace SubexponentialSAT.ExecBranchControllerSupport

open BitProgram StructuredCalls


@[simp] theorem reset_reset (regs : Regs) : reset (reset regs) = reset regs :=
  StackRoutines.readRegs_reset _ _ _ _

end SubexponentialSAT.ExecBranchControllerSupport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecPetalProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Actual stable subtraction of a core from an encoded clause. Membership
tests, core copies, record emission, and order restoration use finite code. -/
namespace SubexponentialSAT.ExecPetalProgram
open BitProgram StructuredCalls

theorem result_encoded_length_le {α : Type*} [DecidableEq α]
    (enc : α → List Bool) (C H : List α) :
    (Encoding.encodeList enc (result C H)).length ≤ (Encoding.encodeList enc C).length :=
  Encoding.length_encodeList_filter_le enc _ C

end SubexponentialSAT.ExecPetalProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecPetalChildProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Actual construction of the petal child. The core, selected family, and
parent occupy the same three ports as the core-child program. -/
namespace SubexponentialSAT.ExecPetalChildProgram
open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)
open ExecClauseFiltersProgram

theorem petals_length_le (selected : Formula) (H : Clause) :
    (encodeFormula (petals selected H)).length ≤ (encodeFormula selected).length := by
  induction selected with
  | nil => exact le_rfl
  | cons C F ih =>
    have hc := ExecPetalProgram.result_encoded_length_le id C H
    change (encodeClause (ExecPetalProgram.result C H)).length ≤ (encodeClause C).length at hc
    simp only [petals, List.map_cons, encodeFormula, Encoding.length_encodeList_cons] at ih ⊢
    omega

theorem formulaCode_encoding (F : List (List ℕ)) :
    formulaCode F = Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) F := by
  rw [← ExecClauseRelationScan.encodeFormula_codes]
  exact (SubexpNormalizationProgram.formulaCode_fields F).symm

theorem petals_codes (selected : List (List ℕ)) (H : List ℕ) :
    petals (ExecClauseRelationScan.codeFormula selected) (ExecClauseRelationScan.codeClause H) =
      ExecClauseRelationScan.codeFormula (petals selected H) := by
  simpa [petals, ExecPetalProgram.result, ExecClauseRelationScan.codeFormula,
    ExecClauseRelationScan.codeClause] using
    ExecCNFCodeTransport.petal_family_map Encoding.encodeNat Encoding.encodeNat_injective selected H

theorem encode_append_length_le {α : Type*} (enc : α → List Bool) (xs ys : List α) :
    (Encoding.encodeList enc (xs ++ ys)).length ≤
      (Encoding.encodeList enc xs).length + (Encoding.encodeList enc ys).length := by
  induction xs with
  | nil => simp [Encoding.encodeList]
  | cons x xs ih =>
    simp only [List.cons_append, Encoding.length_encodeList_cons]
    omega

theorem petals_code_length_le (selected : List (List ℕ)) (H : List ℕ) :
    (formulaCode (petals selected H)).length ≤ (formulaCode selected).length := by
  have h := petals_length_le (ExecClauseRelationScan.codeFormula selected)
    (ExecClauseRelationScan.codeClause H)
  simpa only [formulaCode_encoding, petals_codes,
    ExecClauseRelationScan.encodeFormula_codes] using h

theorem prepared_length_le (F selected : List (List ℕ)) (H : List ℕ) :
    (formulaCode (petals selected H ++ ExecCNF.eraseClauses F selected)).length + 1 ≤
      inputVolume F selected H := by
  have hp := petals_code_length_le selected H
  have he := Encoding.length_encodeList_filter_le clauseCode
    (fun C => !(selected.any fun D => ExecCNF.equivalent C D)) F
  change (formulaCode (ExecCNF.eraseClauses F selected)).length ≤ (formulaCode F).length at he
  have ha := encode_append_length_le clauseCode (petals selected H) (ExecCNF.eraseClauses F selected)
  change (formulaCode (petals selected H ++ ExecCNF.eraseClauses F selected)).length ≤
    (formulaCode (petals selected H)).length + (formulaCode (ExecCNF.eraseClauses F selected)).length at ha
  unfold inputVolume
  omega

theorem result_length_le (F selected : List (List ℕ)) (H : List ℕ) :
    (formulaCode (result F selected H)).length + 1 ≤ inputVolume F selected H := by
  have ha := ExecCNF.length_encodeList_absorb_le clauseCode
    (petals selected H ++ ExecCNF.eraseClauses F selected)
  change (formulaCode (result F selected H)).length ≤
    (formulaCode (petals selected H ++ ExecCNF.eraseClauses F selected)).length at ha
  exact (Nat.add_le_add_right ha 1).trans (prepared_length_le F selected H)

theorem result_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f)
    (F selected : List (List α)) (H : List α) :
    result (F.map (List.map f)) (selected.map (List.map f)) (H.map f) =
      (result F selected H).map (List.map f) := by
  have hp : petals (selected.map (List.map f)) (H.map f) =
      (petals selected H).map (List.map f) :=
    ExecCNFCodeTransport.petal_family_map f hf selected H
  simp only [result, hp, ExecCNFCodeTransport.eraseClauses_map f hf,
    ← List.map_append, ExecCNFCodeTransport.absorb_map f hf]

end SubexponentialSAT.ExecPetalChildProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_NegatedCoreProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete negated singleton generation for the disjoint B child.
The fixed routine consumes a unary literal-record list on stack 0 and prepends
its negated singleton clauses to the encoded formula on stack 2. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram

open BitProgram StructuredCalls

theorem output_length_le (H : List ℕ) (F : List (List ℕ)) :
    (formulaCode (units H ++ F)).length ≤
      (formulaCode F).length + 8 * (clauseCode H).length := by
  induction H generalizing F with
  | nil => simp [units]
  | cons c H ih =>
      have hneg : (Encoding.encodeNat (SubexpFrontend.negateCode c)).length ≤
          (Encoding.encodeNat c).length + 1 := by
        simpa only [Encoding.length_encodeNat] using
          Nat.add_le_add_right (SubexpNegatedQueryProgram.negateCode_le c) 1
      have hrec := ih ([SubexpFrontend.negateCode c] :: F)
      have heq : units (c :: H) ++ F = units H ++ ([SubexpFrontend.negateCode c] :: F) := by
        simp [units, List.reverse_cons, List.map_append, List.append_assoc]
      rw [heq]
      simp only [formulaCode, Encoding.length_encodeList_cons] at hrec ⊢
      simp only [clauseCode, SubexpTautologyProgram.encodedClause,
        Encoding.length_encodeList_cons, Encoding.length_encodeList_nil] at hrec ⊢
      omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointSparsifyProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.select_singleton_empty _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! List-level outputs for the concrete disjoint splitter.
The declared variable universe is retained by the surrounding controller.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranchProgram

open OAI.Algorithms.SubexponentialSAT.SAT

theorem negatedUnits_codes {n : ℕ} (H : List (Literal (Fin n))) :
    negatedUnits SubexpFrontend.negateCode (H.map Encoding.literalCode) =
      (negatedUnits Literal.negate H).map (List.map Encoding.literalCode) := by
  simp [negatedUnits, List.map_reverse, List.map_map, Function.comp_def,
    SubexpFrontend.literalCode_negate]

theorem resultB_codes {n : ℕ} (F S : List (List (Literal (Fin n))))
    (H : List (Literal (Fin n))) :
    resultB SubexpFrontend.negateCode (F.map (List.map Encoding.literalCode))
      (S.map (List.map Encoding.literalCode)) (H.map Encoding.literalCode) =
      (resultB Literal.negate F S H).map (List.map Encoding.literalCode) := by
  unfold resultB
  rw [negatedUnits_codes, ← List.map_append]
  exact ExecPetalChildProgram.result_map Encoding.literalCode Encoding.literalCode_injective _ _ _

open BitProgram StructuredCalls

theorem preparedB_volume_le (F S : List (List ℕ)) (H : List ℕ) :
    ExecPetalChildProgram.inputVolume
        (negatedUnits SubexpFrontend.negateCode H ++ F) S H ≤
      5 * ExecCoreChildProgram.inputVolume F S H := by
  have h := NegatedCoreProgram.output_length_le H F
  change (ExecCoreChildProgram.formulaCode
      (negatedUnits SubexpFrontend.negateCode H ++ F)).length ≤
    (ExecCoreChildProgram.formulaCode F).length +
      8 * (ExecCoreChildProgram.clauseCode H).length at h
  unfold ExecPetalChildProgram.inputVolume ExecCoreChildProgram.inputVolume
  dsimp only [ExecPetalChildProgram.formulaCode, ExecPetalChildProgram.clauseCode,
    ExecCoreChildProgram.formulaCode, ExecCoreChildProgram.clauseCode] at h ⊢
  omega

theorem resultB_length_le (F S : List (List ℕ)) (H : List ℕ) :
    (ExecCoreChildProgram.formulaCode (resultB SubexpFrontend.negateCode F S H)).length ≤
      5 * ExecCoreChildProgram.inputVolume F S H := by
  have h := ExecPetalChildProgram.result_length_le
    (negatedUnits SubexpFrontend.negateCode H ++ F) S H
  exact (Nat.le_add_right _ 1).trans (h.trans (preparedB_volume_le F S H))

open ExecBranchControllerSupport

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranchProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseDFSProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSRefinement.pendingBytes_cons _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Fixed finite control for the outer disjoint counting traversal.

The leaf command is an explicit piece of finite code chosen with `k`. Its
layout, reconstruction, input loading and output export are still
separate obligations until the concrete leaf implementation is substituted.
There is no oracle instruction or endpoint theorem in this module.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSProgram

open BitProgram StructuredCalls SubexpPostfixControl

theorem splitter_pair_projection (frame : Data) (pending header : List Bool)
    (F S : List (List ℕ)) (H : List ℕ) :
    projectState (registers 4 (by decide)) pairStack
      (embedState (registers 15 (by decide)) splitterStack frame
        (DisjointBranchProgram.outputState pending header F S H)) =
      ExecWorklistProgram.data false false false false pending header
        (ExecWorklistProgram.record
          (ExecCoreChildProgram.formulaCode (ExecCoreChildProgram.result F S H)))
        (ExecWorklistProgram.record (ExecCoreChildProgram.formulaCode
          (DisjointBranchProgram.resultB SubexpFrontend.negateCode F S H))) := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    fin_cases i
    · exact embedState_register (registers 15 (by decide)) splitterStack frame
        (DisjointBranchProgram.outputState pending header F S H)
        (registers 15 (by decide)).injective 0
    · exact embedState_register (registers 15 (by decide)) splitterStack frame
        (DisjointBranchProgram.outputState pending header F S H)
        (registers 15 (by decide)).injective 1
    · exact embedState_register (registers 15 (by decide)) splitterStack frame
        (DisjointBranchProgram.outputState pending header F S H)
        (registers 15 (by decide)).injective 2
    · exact embedState_register (registers 15 (by decide)) splitterStack frame
        (DisjointBranchProgram.outputState pending header F S H)
        (registers 15 (by decide)).injective 3
  · funext i
    fin_cases i
    · exact embedState_stack (registers 15 (by decide)) splitterStack frame
        (DisjointBranchProgram.outputState pending header F S H) splitterStack.injective 0
    · exact embedState_stack (registers 15 (by decide)) splitterStack frame
        (DisjointBranchProgram.outputState pending header F S H) splitterStack.injective 1
    · exact embedState_stack (registers 15 (by decide)) splitterStack frame
        (DisjointBranchProgram.outputState pending header F S H) splitterStack.injective 2
    · exact embedState_stack (registers 15 (by decide)) splitterStack frame
        (DisjointBranchProgram.outputState pending header F S H) splitterStack.injective 3
    · exact embedState_stack (registers 15 (by decide)) splitterStack frame
        (DisjointBranchProgram.outputState pending header F S H) splitterStack.injective 7

theorem branch_execution (frame : Data) (regs : Fin 15 → Bool)
    (pending header : List Bool) (F S : List (List ℕ)) (H : List ℕ) :
    ∃ t ≤ 621000 * (ExecCoreChildProgram.inputVolume F S H) ^ 2,
      ∃ e, Eval branch t
        (embedState (registers 15 (by decide)) splitterStack frame
          (DisjointBranchProgram.inputState regs pending header F S H)) e ∧
        e.stacks 257 =
          ExecWorklistProgram.record
            (ExecCoreChildProgram.formulaCode (ExecCoreChildProgram.result F S H)) ++
          (ExecWorklistProgram.record (ExecCoreChildProgram.formulaCode
            (DisjointBranchProgram.resultB SubexpFrontend.negateCode F S H)) ++ pending) ∧
        e.stacks 258 = header ∧ e.stacks 261 = [] ∧ e.stacks 262 = [] ∧
        e.stacks 265 = [] ∧ e.stacks 259 = frame.stacks 259 ∧
        e.stacks 260 = frame.stacks 260 := by
  let left := ExecCoreChildProgram.formulaCode (ExecCoreChildProgram.result F S H)
  let right := ExecCoreChildProgram.formulaCode
    (DisjointBranchProgram.resultB SubexpFrontend.negateCode F S H)
  let middle := embedState (registers 15 (by decide)) splitterStack frame
    (DisjointBranchProgram.outputState pending header F S H)
  obtain ⟨t, ht, hs⟩ := DisjointBranchProgram.program_runsIn_q684 regs pending header F S H
  have hsplit : Eval splitCurrent t
      (embedState (registers 15 (by decide)) splitterStack frame
        (DisjointBranchProgram.inputState regs pending header F S H)) middle :=
    eval_call_lifted DisjointBranchProgram.program (registers 15 (by decide))
      splitterStack frame (registers 15 (by decide)).injective splitterStack.injective hs
  have hpair := SparseFrontierProgram.pushPair_trace left right header pending
    false false false false
  rw [← splitter_pair_projection frame pending header F S H] at hpair
  have hp := eval_call_from_state SparseFrontierProgram.pushPairProgram
    (registers 4 (by decide)) pairStack middle (registers 4 (by decide)).injective
    pairStack.injective hpair
  refine ⟨t + (13 * right.length + 13 * left.length + 37), ?_, _, hsplit.seq hp,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hl := ExecCoreChildProgram.result_length_le F S H
    have hr := DisjointBranchProgram.resultB_length_le F S H
    have hv : 0 < ExecCoreChildProgram.inputVolume F S H := by
      unfold ExecCoreChildProgram.inputVolume
      omega
    have hla : left.length ≤ ExecCoreChildProgram.inputVolume F S H := by
      dsimp [left]
      unfold ExecCoreChildProgram.inputVolume
      omega
    dsimp [right] at hr ⊢
    nlinarith only [ht, hr, hla, hv]
  · exact embedState_stack (registers 4 (by decide)) pairStack middle _ pairStack.injective 0
  · exact embedState_stack (registers 4 (by decide)) pairStack middle _ pairStack.injective 1
  · exact embedState_stack (registers 4 (by decide)) pairStack middle _ pairStack.injective 2
  · exact embedState_stack (registers 4 (by decide)) pairStack middle _ pairStack.injective 3
  · rw [embedState_stack_frame (registers 4 (by decide)) pairStack middle _ 265 (by decide)]
    exact embedState_stack (registers 15 (by decide)) splitterStack frame
      (DisjointBranchProgram.outputState pending header F S H) splitterStack.injective 4
  · rw [embedState_stack_frame (registers 4 (by decide)) pairStack middle _ 259 (by decide)]
    exact embedState_stack_frame (registers 15 (by decide)) splitterStack frame
      (DisjointBranchProgram.outputState pending header F S H) 259 (by decide)
  · rw [embedState_stack_frame (registers 4 (by decide)) pairStack middle _ 260 (by decide)]
    exact embedState_stack_frame (registers 15 (by decide)) splitterStack frame
      (DisjointBranchProgram.outputState pending header F S H) 260 (by decide)



theorem splitter_input_projection (d : Data) (F S : List (List ℕ)) (H : List ℕ)
    (hF : d.stacks 265 = ExecCoreChildProgram.formulaCode F)
    (hH : d.stacks 9 = ExecCoreChildProgram.clauseCode H)
    (hS : d.stacks 12 = ExecCoreChildProgram.formulaCode S)
    (hleft : d.stacks 261 = []) (hright : d.stacks 262 = [])
    (hscratch : ∀ i : Fin 23, 7 ≤ i.val → d.stacks (splitterStack i) = []) :
    projectState (registers 15 (by decide)) splitterStack d =
      DisjointBranchProgram.inputState (d.regs ∘ registers 15 (by decide))
        (d.stacks 257) (d.stacks 258) F S H := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  refine Fin.addCases (m := 7) (n := 16) (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · rfl
    · rfl
    · exact hleft
    · exact hright
    · exact hF
    · exact hH
    · exact hS
  · simpa [ExecBranchControllerSupport.emptyBank] using
      hscratch (Fin.natAdd 7 j) (by simp)

theorem splitter_input_projection_of_clean (d : Data)
    (F S : List (List ℕ)) (H : List ℕ)
    (hF : d.stacks 265 = ExecCoreChildProgram.formulaCode F)
    (hH : d.stacks 9 = ExecCoreChildProgram.clauseCode H)
    (hS : d.stacks 12 = ExecCoreChildProgram.formulaCode S)
    (hleft : d.stacks 261 = []) (hright : d.stacks 262 = [])
    (hclean : ∀ i : Fin 1220, i.val < 24 → i ≠ 9 → i ≠ 12 → d.stacks i = []) :
    projectState (registers 15 (by decide)) splitterStack d =
      DisjointBranchProgram.inputState (d.regs ∘ registers 15 (by decide))
        (d.stacks 257) (d.stacks 258) F S H := by
  apply splitter_input_projection d F S H hF hH hS hleft hright
  intro i hi
  have hrange : (splitterStack i).val < 24 ∧ splitterStack i ≠ 9 ∧ splitterStack i ≠ 12 := by
    have h : ∀ j : Fin 23, 7 ≤ j.val →
        (splitterStack j).val < 24 ∧ splitterStack j ≠ 9 ∧ splitterStack j ≠ 12 := by decide
    exact h i hi
  exact hclean _ hrange.1 hrange.2.1 hrange.2.2


/- The typed count identity for the concrete disjoint branch. -/



theorem branch_execution_from_state (d : Data) (F S : List (List ℕ)) (H : List ℕ)
    (hF : d.stacks 265 = ExecCoreChildProgram.formulaCode F)
    (hH : d.stacks 9 = ExecCoreChildProgram.clauseCode H)
    (hS : d.stacks 12 = ExecCoreChildProgram.formulaCode S)
    (hleft : d.stacks 261 = []) (hright : d.stacks 262 = [])
    (hclean : ∀ i : Fin 1220, i.val < 24 → i ≠ 9 → i ≠ 12 → d.stacks i = []) :
    ∃ t ≤ 621000 * (ExecCoreChildProgram.inputVolume F S H) ^ 2,
      ∃ e, Eval branch t d e ∧
        e.stacks 257 =
          ExecWorklistProgram.record
            (ExecCoreChildProgram.formulaCode (ExecCoreChildProgram.result F S H)) ++
          (ExecWorklistProgram.record (ExecCoreChildProgram.formulaCode
            (DisjointBranchProgram.resultB SubexpFrontend.negateCode F S H)) ++ d.stacks 257) ∧
        e.stacks 258 = d.stacks 258 ∧ e.stacks 261 = [] ∧ e.stacks 262 = [] ∧
        e.stacks 265 = [] ∧ e.stacks 259 = d.stacks 259 ∧
        e.stacks 260 = d.stacks 260 := by
  have hp := splitter_input_projection_of_clean d F S H hF hH hS hleft hright hclean
  have he := branch_execution d (d.regs ∘ registers 15 (by decide))
    (d.stacks 257) (d.stacks 258) F S H
  rw [← hp, embedState_project _ _ d
    (registers 15 (by decide)).injective splitterStack.injective] at he
  exact he


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseDFSResource
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Resource bounds for the actual outer DFS commands.

Cleanup is structurally nonallocating. The bounds below concern the concrete
finite tables and every source prefix, before applying the guarded primitive
compiler. The selector and leaf contracts still require their own executions.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSResource

open BitProgram StructuredCalls SparseDFSProgram

private theorem lifted_call_space {r s l steps localBound frameBound : ℕ}
    (routine : Program r s l) (register : Fin r ↪ Fin 80) (stack : Fin s ↪ Fin 1220)
    (frame : Data) {a b : State r s}
    (htrace : Trace routine steps (a.withPC (some routine.entry)) (b.withPC none))
    (hlocal : ∀ prefixSteps c, prefixSteps ≤ steps →
      Trace routine prefixSteps (a.withPC (some routine.entry)) c →
      ∀ i, (c.stacks i).length ≤ localBound)
    (hframe : ∀ i, (frame.stacks i).length ≤ frameBound) :
    ∀ prefixSteps c, prefixSteps ≤ steps →
      Trace (compiled (.call (ProgramLinking.liftProgram routine register stack)) 256 256)
        prefixSteps ((embedState register stack frame a).withPC
          (some (compiled (.call (ProgramLinking.liftProgram routine register stack)) 256 256).entry)) c →
      ∀ i, (c.stacks i).length ≤ max localBound frameBound := by
  have hsource := StructuredSpace.liftProgram_stack_bound routine register stack
    (frame.withPC none) register.injective stack.injective htrace hlocal hframe
  have he := eval_call_lifted routine register stack frame register.injective stack.injective htrace
  cases he with
  | call p ht =>
      apply StructuredSpace.call_stack_bound (ProgramLinking.liftProgram routine register stack)
        (compiled (.call (ProgramLinking.liftProgram routine register stack)) 256 256)
        (siteAddress (.call (ProgramLinking.liftProgram routine register stack)))
        (exitAddress (.call (ProgramLinking.liftProgram routine register stack)))
        (compiled_site (.call (ProgramLinking.liftProgram routine register stack)) 256 256) ht
      simpa only [ProgramLinking.embedCfg, ProgramLinking.relocatePc, embedState,
        StructuredProgram.State.withPC, id_eq] using hsource


/-- The real selector runs in the frozen root bank. Its semantic hit/miss
results and all-prefix storage bound come from the same local execution;
the final return instruction is included before relocation into the root. -/
theorem selectCurrent_execution_space {α : Type*} [DecidableEq α]
    (encode : α → List Bool) (hinjective : Function.Injective encode)
    (k : ℕ) (F : List (List α)) (base : List Bool)
    (initialLocal : SparsePriorityProgram.Selector.Data) (frame : Data) (frameBound : ℕ)
    (hlocal : SparsePriorityProgram.Selector.Boundary (F.map (List.map encode)) base initialLocal)
    (hwidth : ∀ C ∈ F, C.length ≤ k)
    (hframe : ∀ i, (frame.stacks i).length ≤ frameBound) :
    ∃ t ≤ SparsePriorityProgram.Selector.selectorCoefficient k *
        SparsePriorityProgram.Selector.inputVolume (F.map (List.map encode)) base ^ 4,
      ∃ e : SparsePriorityProgram.Selector.Data,
      Eval (selectCurrent k) (t + 1)
        (embedState (registers 24 (by decide)) selectorStack frame initialLocal)
        (embedState (registers 24 (by decide)) selectorStack frame e) ∧
      (∀ i : Fin 24, i ≠ 9 → i ≠ 12 → e.stacks i = initialLocal.stacks i) ∧
      (e.regs 23 = false → e.stacks = initialLocal.stacks ∧
        ∀ c H, (c, H) ∈ SparsePriorityProgram.rawCandidates k F →
          0 < H.length → H.length < c →
          (SparsePriorityProgram.selectedRaw F c H).length <
            BinaryArithmetic.toNat base ^ (c - H.length)) ∧
      (e.regs 23 = true → ∃ c H,
        SparsePriorityProgram.RawPriority k F (BinaryArithmetic.toNat base) c H ∧
        e.stacks 9 = SparsePriorityProgram.Filter.clauseCode (H.map encode) ∧
        e.stacks 12 = SparsePriorityProgram.Filter.formulaCode
          ((SparsePriorityProgram.selectedRaw F c H).map (List.map encode))) ∧
      ∀ prefixSteps c, prefixSteps ≤ t + 1 →
        Trace (compiled (selectCurrent k) 256 256) prefixSteps
          ((embedState (registers 24 (by decide)) selectorStack frame initialLocal).withPC
            (some (compiled (selectCurrent k) 256 256).entry)) c →
        ∀ i, (c.stacks i).length ≤ max
          ((SparsePriorityProgram.Selector.selectorCoefficient k + 24) *
            SparsePriorityProgram.Selector.inputVolume (F.map (List.map encode)) base ^ 4)
          frameBound := by
  obtain ⟨t, ht, e, he, hpreserve, hmiss, hhit, hspace⟩ :=
    SparsePriorityProgram.Selector.command_execution_map encode hinjective k F base initialLocal hlocal hwidth
  have htrace := compiled_halt_trace he 13 12
  have hhaltSpace := StructuredSpace.compiled_halt_stack_bound he 13 12 hspace
  refine ⟨t, ht, e, eval_call_lifted (SparsePriorityProgram.Selector.program k)
    (registers 24 (by decide)) selectorStack frame (registers 24 (by decide)).injective
    selectorStack.injective htrace, hpreserve, hmiss, hhit, ?_⟩
  exact lifted_call_space (SparsePriorityProgram.Selector.program k)
    (registers 24 (by decide)) selectorStack frame htrace hhaltSpace hframe


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSResource
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_CountDFS
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Typed refinement of the concrete streaming frontier.

Depths and derivation trees below are proof indices. The physical pending tape
contains only formula bodies, and every formula keeps the same declared `Fin n`.
The selector and leaf execution contracts must still be supplied by their actual
finite programs; this module does not postulate a final counting service.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSRefinement

open SAT SparsePriorityProgram BitProgram StructuredCalls

variable {n : ℕ}


/-- The encoded core child agrees with the typed result literal by literal. -/
theorem childA_body {n : ℕ} (F S : RawCNF n) (H : List (SAT.Literal (Fin n))) :
    ExecCoreChildProgram.formulaCode
      (ExecCoreChildProgram.result (F.map (List.map Encoding.literalCode))
        (S.map (List.map Encoding.literalCode)) (H.map Encoding.literalCode)) =
      SparseCountProgram.encodeBody (ExecCoreChildProgram.result F S H) := by
  rw [ExecCoreChildProgram.result_map Encoding.literalCode Encoding.literalCode_injective]
  rfl

theorem childB_body {n : ℕ} (F S : RawCNF n) (H : List (SAT.Literal (Fin n))) :
    ExecCoreChildProgram.formulaCode
      (DisjointBranchProgram.resultB SubexpFrontend.negateCode (F.map (List.map Encoding.literalCode))
        (S.map (List.map Encoding.literalCode)) (H.map Encoding.literalCode)) =
      SparseCountProgram.encodeBody (DisjointBranchProgram.resultB SAT.Literal.negate F S H) := by
  rw [DisjointBranchProgram.resultB_codes]
  rfl

theorem typed_branch_execution {n : ℕ} (d : SparseDFSProgram.Data)
    (F S : RawCNF n) (H : List (SAT.Literal (Fin n)))
    (hF : d.stacks 265 = SparseCountProgram.encodeBody F)
    (hH : d.stacks 9 = Encoding.encodeList Encoding.encodeNat (H.map Encoding.literalCode))
    (hS : d.stacks 12 = SparseCountProgram.encodeBody S)
    (hleft : d.stacks 261 = []) (hright : d.stacks 262 = [])
    (hclean : ∀ i : Fin 1220, i.val < 24 → i ≠ 9 → i ≠ 12 → d.stacks i = []) :
    ∃ t ≤ 621000 * (ExecCoreChildProgram.inputVolume
      (F.map (List.map Encoding.literalCode)) (S.map (List.map Encoding.literalCode))
      (H.map Encoding.literalCode)) ^ 2,
      ∃ e, Eval SparseDFSProgram.branch t d e ∧
        e.stacks 257 =
          ExecWorklistProgram.record (SparseCountProgram.encodeBody (ExecCoreChildProgram.result F S H)) ++
          (ExecWorklistProgram.record (SparseCountProgram.encodeBody
            (DisjointBranchProgram.resultB SAT.Literal.negate F S H)) ++ d.stacks 257) ∧
        e.stacks 258 = d.stacks 258 ∧ e.stacks 261 = [] ∧ e.stacks 262 = [] ∧
        e.stacks 265 = [] ∧ e.stacks 259 = d.stacks 259 ∧
        e.stacks 260 = d.stacks 260 := by
  obtain ⟨t, ht, e, he, hout, hframe⟩ := SparseDFSProgram.branch_execution_from_state d
    (F.map (List.map Encoding.literalCode)) (S.map (List.map Encoding.literalCode))
    (H.map Encoding.literalCode) hF hH hS hleft hright hclean
  rw [childA_body F S H, childB_body F S H] at hout
  exact ⟨t, ht, e, he, hout, hframe⟩


open SparseDFSProgram

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSRefinement
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LeafSyntax
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the sparse traversal's retained formula into grid input -/

namespace OAI.Computability.MultitapeWeakETH.LeafSyntax

open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open IntegerMultiplication.Code Encoding FormulaRanks
open _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks (cmp)

private theorem records_poly : Poly records :=
  FrameProgram.read_poly.compose (Easy.snd.compose Easy.fst).poly

private theorem records_encode {X : Type} (enc : X → Word) (xs : List X) :
    records (encodeList enc xs) = xs.map enc := by
  have eq : encodeList enc xs = ProgramEncoding.encodeRecords (xs.map enc) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ProgramEncoding.encodeRecords,encodeList,ih]
  simpa [records,eq] using congrArg (fun s => s.2.1) (FrameProgram.read_records (xs.map enc) [])

end OAI.Computability.MultitapeWeakETH.LeafSyntax
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_CounterPredProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Saturating predecessor by fixed Boolean-stack code

A preserving zero scan guards the verified borrow routine.  Zero words, including
arbitrarily padded zero representations, are retained; positive words are
decremented without increasing their length. The callback-free code is total.
-/

namespace SubexponentialSAT.CounterPredProgram

open BitProgram StructuredProgram CounterPrograms CounterForPrograms

variable {R S : ℕ}

@[simp] theorem zeroResult_counter (p : Ports R S) (d : Data R S) :
    (zeroResult p d).stacks p.counter = d.stacks p.counter := by simp [zeroResult]

@[simp] theorem zeroResult_scratch (p : Ports R S) (d : Data R S) :
    (zeroResult p d).stacks p.scratch = [] := by simp [zeroResult]

@[simp] theorem zeroResult_flag (p : Ports R S) (d : Data R S) :
    (zeroResult p d).regs (p.register 2) = isZero (d.stacks p.counter) := by
  simp [zeroResult]

end SubexponentialSAT.CounterPredProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparsePreparation
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executable threshold selection and normalization for variable-count sparsification -/

namespace OAI.Computability.MultitapeWeakETH.SparsePreparation

open IntegerMultiplication Code Bits Strip Staff Carry StackInterpreter BitInterpreter
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open scoped Classical
noncomputable section

theorem word_length {X A : Type} [Codec X] [Codec A] {f : X → List A} (hf : Poly f) :
    Realizes (tapeReg X) (fun x => (f x).length) := by
  change Poly (fun x => tally (f x).length)
  have eq (q : List A) : tally q.length = ruler q := by
    simpa only [ruler_length] using recover_tally (ruler q)
  simpa only [eq,id_eq] using hf.compose (Easy.ruler (X:=A) Easy.identity).poly

theorem unary_pow {X : Type} [Codec X] {f : X → ℕ} (hf : Realizes (tapeReg X) f) (D : ℕ) :
    Realizes (tapeReg X) (fun x => (f x)^D) := by
  induction D with
  | zero => simpa using (Realizes.fix (r:=tapeReg X) 1)
  | succ j ih => simpa only [pow_succ] using ih.times hf

attribute [local irreducible] SubexpNormalizationProgram.program

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseDFSInvariantSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Physical space at an actual refined DFS boundary.

Raw clause order is retained in the serialized frontier. Normalized syntax
and the strictly ordered DFS depths bound that word; the count mass bounds
the canonical accumulator. The raw input, two setup words and every reserved
high port are charged independently of the semantic count invariant.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSInvariantSpace

open SparseDFSRefinement SparseDFSBoundarySpace

variable {n : ℕ}

/-- The selected core and family retain at most the actual input body bytes.
This controls their physical padding and framing, not only their cardinality. -/
theorem selected_payload_lengths {k c : ℕ} (F : RawCNF n)
    (H : List (SAT.Literal (Fin n)))
    (hcandidate : (c, H) ∈ SparsePriorityProgram.rawCandidates k F) :
    (Encoding.encodeList Encoding.encodeNat (H.map Encoding.literalCode)).length ≤
        (SparseCountProgram.encodeBody F).length ∧
      (SparseCountProgram.encodeBody (SparsePriorityProgram.selectedRaw F c H)).length ≤
        (SparseCountProgram.encodeBody F).length := by
  obtain ⟨C, hC, _, hsub⟩ := SparsePriorityProgram.rawCandidate_spec k F c H hcandidate
  have hcore := EncodingLength.length_le_of_sublist Encoding.encodeNat
    (hsub.map Encoding.literalCode)
  have hmember := EncodingLength.length_le_of_sublist
    (Encoding.encodeList Encoding.encodeNat)
    ((List.singleton_sublist.mpr hC).map (List.map Encoding.literalCode))
  simp only [List.map_singleton, Encoding.length_encodeList_cons,
    Encoding.length_encodeList_nil] at hmember
  constructor
  · change _ ≤ (Encoding.encodeList (Encoding.encodeList Encoding.encodeNat)
      (F.map (List.map Encoding.literalCode))).length
    omega
  · exact EncodingLength.length_le_of_sublist (Encoding.encodeList Encoding.encodeNat)
      (List.filter_sublist.map (List.map Encoding.literalCode))

/-- All three simultaneous splitter inputs are bounded by one retained body.
The actual branch program still charges every copied and framed child. -/
theorem selected_inputVolume_le {k c : ℕ} (F : RawCNF n)
    (H : List (SAT.Literal (Fin n)))
    (hcandidate : (c, H) ∈ SparsePriorityProgram.rawCandidates k F) :
    ExecCoreChildProgram.inputVolume (F.map (List.map Encoding.literalCode))
      ((SparsePriorityProgram.selectedRaw F c H).map (List.map Encoding.literalCode))
      (H.map Encoding.literalCode) ≤ 4 * (SparseCountProgram.encodeBody F).length + 3 := by
  obtain ⟨hcore, hselected⟩ := selected_payload_lengths F H hcandidate
  change (SparseCountProgram.encodeBody (SparsePriorityProgram.selectedRaw F c H)).length +
    (SparseCountProgram.encodeBody F).length +
    2 * (Encoding.encodeList Encoding.encodeNat (H.map Encoding.literalCode)).length + 3 ≤ _
  omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSInvariantSpace
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseSelectorRefinement
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual root selector call and its typed Appendix A certificates.
The success and terminal conclusions, return instruction, and every-prefix
storage estimate all describe the same concrete execution. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseSelectorRefinement

open BitProgram StructuredCalls SparseDFSProgram SparsePriorityProgram

variable {n : ℕ}

theorem literalWord_injective : Function.Injective (literalWord (n := n)) :=
  Encoding.encodeNat_injective.comp Encoding.literalCode_injective

theorem clause_words (H : List (SAT.Literal (Fin n))) :
    Filter.clauseCode (H.map literalWord) =
      ExecCoreChildProgram.clauseCode (H.map Encoding.literalCode) := by
  induction H with
  | nil => rfl
  | cons l H ih =>
    change true :: (Encoding.frame (literalWord l) ++ Filter.clauseCode (H.map literalWord)) =
      true :: (Encoding.frame (literalWord l) ++
        ExecCoreChildProgram.clauseCode (H.map Encoding.literalCode))
    rw [ih]

theorem body_words (F : RawCNF n) :
    Filter.formulaCode (F.map (List.map literalWord)) = SparseCountProgram.encodeBody F := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    change true :: (Encoding.frame (Filter.clauseCode (C.map literalWord)) ++
        Filter.formulaCode (F.map (List.map literalWord))) =
      true :: (Encoding.frame (ExecCoreChildProgram.clauseCode (C.map Encoding.literalCode)) ++
        SparseCountProgram.encodeBody F)
    rw [clause_words, ih]

theorem inputVolume_eq (F : RawCNF n) (base : List Bool) :
    Selector.inputVolume (F.map (List.map literalWord)) base = inputVolume F base := by
  rw [Selector.inputVolume, body_words, inputVolume]

theorem projection_boundary (F : RawCNF n) (base : List Bool) (d : Data)
    (hF : d.stacks 265 = SparseCountProgram.encodeBody F) (hM : d.stacks 259 = base)
    (hclean : ∀ i : Fin 1220, i.val < 24 → d.stacks i = []) :
    Selector.Boundary (F.map (List.map literalWord)) base
      (projectState (registers 24 (by decide)) selectorStack d) := by
  constructor
  · change d.stacks 265 = _
    rw [hF, body_words]
  · exact hM
  · intro i hi13 hi19
    change d.stacks (selectorStack i) = []
    apply hclean
    have hports : ∀ j : Fin 24, j ≠ 13 → j ≠ 19 → (selectorStack j).val < 24 := by decide
    exact hports i hi13 hi19

/-- The actual root call preserves every physical stack except its two output
ports. A failed call restores those ports too and proves the sharp leaf cap. -/
theorem selectCurrent_execution {k : ℕ} (F : RawCNF n) (base : List Bool)
    (d : Data) (frameBound : ℕ) (hk : 2 ≤ k) (hM : 2 ≤ BinaryArithmetic.toNat base)
    (hwidth : ∀ C ∈ F, C.length ≤ k) (hnodup : ∀ C ∈ F, C.Nodup)
    (hdistinct : (F.map ExecCNF.clauseSet).Nodup)
    (hF : d.stacks 265 = SparseCountProgram.encodeBody F) (hbase : d.stacks 259 = base)
    (hclean : ∀ i : Fin 1220, i.val < 24 → d.stacks i = [])
    (hbound : ∀ i, (d.stacks i).length ≤ frameBound) :
    ∃ t ≤ Selector.selectorCoefficient k * inputVolume F base ^ 4 + 1, ∃ e : Data,
      Eval (selectCurrent k) t d e ∧
      (∀ i : Fin 1220, i ≠ 9 → i ≠ 12 → e.stacks i = d.stacks i) ∧
      (e.regs 23 = false → e.stacks = d.stacks ∧ e.stacks 9 = [] ∧ e.stacks 12 = [] ∧
        SparsePriority.select (ExecCNF.formulaSet F) (BinaryArithmetic.toNat base) = none ∧
        (∀ c H, (c, H) ∈ rawCandidates k F → 0 < H.length → H.length < c →
          (selectedRaw F c H).length < BinaryArithmetic.toNat base ^ (c - H.length)) ∧
        ∀ v, SAT.occurrences v (ExecCNF.formulaSet F) ≤
          4 * BinaryArithmetic.toNat base ^ (k - 1)) ∧
      (e.regs 23 = true → ∃ c H,
        RawPriority k F (BinaryArithmetic.toNat base) c H ∧
        SparsePriority.Priority (ExecCNF.formulaSet F) (BinaryArithmetic.toNat base) c
          (ExecCNF.clauseSet H) ∧
        e.stacks 9 = ExecCoreChildProgram.clauseCode (H.map Encoding.literalCode) ∧
        e.stacks 12 = SparseCountProgram.encodeBody (selectedRaw F c H)) ∧
      (∀ prefixSteps intermediate, prefixSteps ≤ t →
        Trace (compiled (selectCurrent k) 256 256) prefixSteps
          (d.withPC (some (compiled (selectCurrent k) 256 256).entry)) intermediate →
        ∀ i, (intermediate.stacks i).length ≤
          max ((Selector.selectorCoefficient k + 24) * inputVolume F base ^ 4) frameBound) := by
  let a := projectState (registers 24 (by decide)) selectorStack d
  have ha : Selector.Boundary (F.map (List.map literalWord)) base a :=
    projection_boundary F base d hF hbase hclean
  obtain ⟨t, ht, localFinal, he, hframe, hmiss, hhit, hspace⟩ :=
    SparseDFSResource.selectCurrent_execution_space literalWord literalWord_injective k F base
      a d frameBound ha hwidth hbound
  have hstart : embedState (registers 24 (by decide)) selectorStack d a = d :=
    embedState_project _ _ d (registers 24 (by decide)).injective selectorStack.injective
  rw [hstart] at he hspace
  rw [inputVolume_eq] at ht hspace
  let e := embedState (registers 24 (by decide)) selectorStack d localFinal
  have hflag : e.regs 23 = localFinal.regs 23 :=
    embedState_register (registers 24 (by decide)) selectorStack d localFinal
      (registers 24 (by decide)).injective 23
  have hstack (i : Fin 24) : e.stacks (selectorStack i) = localFinal.stacks i :=
    embedState_stack (registers 24 (by decide)) selectorStack d localFinal selectorStack.injective i
  have hstackFrame (i : Fin 1220) (hi : ¬ ∃ j, selectorStack j = i) : e.stacks i = d.stacks i :=
    embedState_stack_frame (registers 24 (by decide)) selectorStack d localFinal i hi
  have hphysical (i : Fin 1220) (hi9 : i ≠ 9) (hi12 : i ≠ 12) : e.stacks i = d.stacks i := by
    by_cases hi : ∃ j, selectorStack j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hstack]
      apply hframe j
      · intro h; subst j; exact hi9 rfl
      · intro h; subst j; exact hi12 rfl
    · exact hstackFrame i hi
  refine ⟨t + 1, by omega, e, he, hphysical, ?_, ?_, hspace⟩
  · intro hfalse
    obtain ⟨hs, hfails⟩ := hmiss (hflag.symm.trans hfalse)
    have hes : e.stacks = d.stacks := by
      funext i
      by_cases hi : ∃ j, selectorStack j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hstack, hs]
        rfl
      · exact hstackFrame i hi
    have hnone := select_none_of_raw_failure k F (BinaryArithmetic.toNat base) (by omega)
      hwidth hnodup hdistinct hfails
    refine ⟨hes, by rw [hes]; exact hclean 9 (by decide),
      by rw [hes]; exact hclean 12 (by decide), hnone, hfails, ?_⟩
    exact SparseBudget.leaf_occurrences_le_power (ExecCNF.formulaSet F) k
      (BinaryArithmetic.toNat base) (by omega) hM (formulaSet_width_le F hwidth) hnone
  · intro htrue
    obtain ⟨c, H, hp, h9, h12⟩ := hhit (hflag.symm.trans htrue)
    refine ⟨c, H, hp, hp.toPriority (by omega) hwidth hnodup hdistinct, ?_, ?_⟩
    · exact ((hstack 9).trans h9).trans (clause_words H)
    · exact ((hstack 12).trans h12).trans (body_words (selectedRaw F c H))

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseSelectorRefinement
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseNode
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A polynomial tape call identifying a sparse leaf or producing both disjoint children -/

namespace OAI.Computability.MultitapeWeakETH.SparsePreparation

open IntegerMultiplication Code Bits Strip Staff Carry StackInterpreter BitInterpreter
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSProgram SparseDFSRefinement SparsePriorityProgram
open _root_.OAI.Computability.MultitapeWeakETH.LeafSyntax (records)
open _root_.OAI.Computability.MultitapeWeakETH.LeafSyntax (records_poly)
open _root_.OAI.Computability.MultitapeWeakETH.LeafSyntax (records_encode)
open scoped Classical
noncomputable section

attribute [local irreducible] StructuredCalls.compiled SparseDFSProgram.selectCurrent SparseDFSProgram.branch Selector.selectorCoefficient

private theorem seed_poly : Poly (fun q => stateImage (seed q)) := by
  apply (Code.Poly.const (Label.mk (fun _ : Fin 80 => false))).pair (pack_poly (fun i q => (seed q).stacks i) _)
  intro i
  by_cases a : i=265
  · simpa [seed,a] using (Easy.snd (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word) (Y:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word)).poly
  by_cases b : i=259
  · simpa [seed,a,b] using (Easy.fst (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word) (Y:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word)).poly
  simpa [seed,a,b] using (Code.Poly.const (X:=Request) (if i=257 then [false] else []))

private theorem selectFuel_poly (C : ℕ) : Poly (selectFuelAt C) := by
  change Realizes (tapeReg Request) (fun q => C*(q.2.length+q.1.length+1)^4+2)
  have body := word_length (Easy.snd (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word) (Y:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word)).poly
  have threshold := word_length (Easy.fst (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word) (Y:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word)).poly
  exact ((Realizes.fix C).times (unary_pow ((body.plus threshold).plus (Realizes.fix 1)) 4)).plus (Realizes.fix 2)

private theorem branchFuel_poly (C : ℕ) : Poly (branchFuelAt C) :=
  ((Realizes.fix C).times (unary_pow (((Realizes.fix 4).times
    (word_length (Easy.snd (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word) (Y:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word)).poly)).plus (Realizes.fix 3)) 2)).plus (Realizes.fix 1)

private theorem children_poly (C D : ℕ) : Poly (children C D) := by
  have sel : Poly (selected C) := ((selectFuel_poly C).pair seed_poly).compose (call_poly (selectCurrent 3) 256)
  have flag := sel.fstCompose.compose (Easy.finite (fun r : Label (Fin 80 → Bool) => r.val 23)).poly
  have run := ((branchFuel_poly D).pair sel).compose (call_poly branch 256)
  exact Poly.choose flag ((run.sndCompose.compose (get_easy (257 : Fin 1220)).poly).compose
    (records_poly.compose Easy.some.poly)) (Code.Poly.const none)


/-- Each nonterminal call returns exactly the two normalized children of
one permitted priority branch. Terminal calls certify the missing selector. -/
theorem split_program_oai :
    ∃ split : _root_.OAI.Computability.IntegerMultiplication.Bits.Word × _root_.OAI.Computability.IntegerMultiplication.Bits.Word → Option (List _root_.OAI.Computability.IntegerMultiplication.Bits.Word), Poly split ∧
      ∀ {n : ℕ} (F : RawCNF n) (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word), Valid 3 F → 2 ≤ BinaryArithmetic.toNat w →
        let out := split (w,SparseCountProgram.encodeBody F)
        (out=none ∧ SparsePriority.select (ExecCNF.formulaSet F) (BinaryArithmetic.toNat w)=none) ∨
        ∃ c H, RawPriority 3 F (BinaryArithmetic.toNat w) c H ∧
          out=some [SparseCountProgram.encodeBody (childA F c H),SparseCountProgram.encodeBody (childB F c H)] := by
  refine ⟨children (Selector.selectorCoefficient 3) 621000,children_poly _ _,?_⟩
  intro n F w valid two out
  let q : Request := (w,SparseCountProgram.encodeBody F)
  let d := seed q
  have clean (i : Fin 1220) (h : i.val<24) : d.stacks i=[] := by
    have h1 : i ≠ 265 := by intro eq; subst i; contradiction
    have h2 : i ≠ 259 := by intro eq; subst i; contradiction
    have h3 : i ≠ 257 := by intro eq; subst i; contradiction
    simp [d,seed,h1,h2,h3]
  have cap (i : Fin 1220) : (d.stacks i).length ≤ q.1.length+q.2.length+1 := by
    dsimp only [d,seed]
    split <;> try omega
    split <;> try omega
    split <;> simp
  obtain ⟨t,ht,e,he,frame,miss,hit,_⟩ := SparseSelectorRefinement.selectCurrent_execution F w d _
    (by decide : 2 ≤ 3) two valid.width valid.literal_nodup valid.clause_nodup rfl rfl clean cap
  have scan : selected (Selector.selectorCoefficient 3) q = stateImage e := by
    unfold selected selectFuelAt
    apply call_eq _ _ he
    change t+1 ≤ Selector.selectorCoefficient 3*SparseSelectorRefinement.inputVolume F w ^ 4+2
    exact Nat.add_le_add_right ht 1
  change (children (Selector.selectorCoefficient 3) 621000 q=none ∧ _) ∨ _
  cases flag : e.regs 23 with
  | false =>
    refine Or.inl ⟨?_,(miss flag).2.2.2.1⟩
    simp only [children,scan,stateImage,flag,Bool.cond_false]
  | true =>
    obtain ⟨c,H,priority,_,hH,hS⟩ := hit flag
    let S := selectedRaw F c H
    have left := frame 261 (by decide) (by decide)
    have right := frame 262 (by decide) (by decide)
    obtain ⟨tb,hb,f,hf,pending,_⟩ := typed_branch_execution e F S H
      (frame 265 (by decide) (by decide)) hH hS left right
      (fun i hi h9 h12 => (frame i h9 h12).trans (clean i hi))
    have lim := SparseDFSInvariantSpace.selected_inputVolume_le F H priority.candidate
    have cost := hb.trans (Nat.mul_le_mul_left 621000 (Nat.pow_le_pow_left lim 2))
    have branchRun : call branch 256 (branchFuelAt 621000 q,stateImage e) = stateImage f := by
      apply call_eq _ _ hf
      exact Nat.add_le_add_right cost 1
    have before : e.stacks 257=[false] := frame 257 (by decide) (by decide)
    have after : f.stacks 257 = Encoding.encodeList SparseCountProgram.encodeBody [childA F c H,childB F c H] := by
      rw [pending,before]
      rfl
    refine Or.inr ⟨c,H,priority,?_⟩
    change children (Selector.selectorCoefficient 3) 621000 q = _
    simp only [children,scan,stateImage,flag,Bool.cond_true]
    change some (records (get (257 : Fin 1220) (call branch 256 (branchFuelAt 621000 q,stateImage e)).2)) = _
    rw [branchRun]
    simp [stateImage,get_pack,after,records_encode]

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end

-- the appended statement's `Word` would otherwise mean `MultitapeWeakETH.Word` here
abbrev OAI.Computability.MultitapeWeakETH.SparsePreparation.Word : Type := List Bool

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.SparsePreparation.split_program_oai := @OAI.Computability.MultitapeWeakETH.SparsePreparation.split_program_oai
