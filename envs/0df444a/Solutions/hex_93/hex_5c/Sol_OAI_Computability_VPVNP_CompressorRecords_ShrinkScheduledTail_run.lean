-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledTail.run
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:53:32.14368+00:00
-- url     : https://prove2.me/submissions/3e50a6f6-c0e1-472c-8ce5-3ec858403297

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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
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
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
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
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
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
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Definitions.hex_e2.hex_fa.Def_OAIQ684E037
import Theorems.hex_b0.hex_65.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockProgram_directory_rows
import Theorems.hex_00.hex_11.Thm_OAI_Computability_VPVNP_CompressorRecords_SourceOnline_Group_append

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online controller for repeated descriptor phases

The finite controller contains the planner tags for an initial sequence and
for one compression block. On each entry it reads the current ordinal and
the total number of phases. A quotient and remainder recover the current
block and its phase. The controller writes the planner tag and returns the address of the
current block header. The subsequent row launch increments the ordinal.
At the total it accepts. The same finite instruction table serves every block count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.LevelCalendar

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w d : ℕ}

theorem Calendar.block_phase (A : Calendar d) (t : ℕ) (i : Fin A.block.length) :
    A.phase (A.initial.length + t*A.block.length+i.val) = A.initial.length+i.val ∧
    A.level (A.initial.length + t*A.block.length+i.val) = t := by
  have hi := i.isLt
  simp only [Calendar.phase, Calendar.level, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_mod_of_lt hi]
  simp only [show ¬ A.initial.length+(t*A.block.length+i.val) < A.initial.length by omega, ↓reduceIte]
  rw [Nat.mul_comm t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
  trivial

end CompressorRecords.Schedule.LevelCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing a compressor worker row from a live level header

A recipe is a finite straight-line word program. It may read a public word,
the current level pointer carried in persistent state, or external memory
through any computed address. Its assignments finish before it writes the
destination row, so its values describe the input memory even when a row
overlaps cells used to compute it. Two additional registers hold the output
cursor and the constant one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RowRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {r k g w : ℕ}

/-- Every field is computed from entry memory. No disjointness between metadata
and the destination row is needed to install the result. -/
theorem row_stores (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (fit : (R.address pub s m).val + (g+3) ≤ 2^w) :
    Greedy.Stores (after m (R.report pub s m).events) (R.address pub s m) (R.words pub s m) := by
  rw [after_row]
  exact Greedy.writeRow_stores _ _ _ (by simpa [Recipe.words, fields_length] using fit)

end CompressorRecords.RowRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical header operands for online compressor recipes

Each recipe enters at the first level of its block. A fixed substep offset
and the runtime level stride select the input or output header. Scalar,
incidence, and scratch-array operands use the published pointer cells. The
directory holds exactly the rows visited by the calendar, which may occupy
less space than the polynomial bound reserved in the capacity calculation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.LevelFields

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

variable {L : DescriptorSpace.Layout} {first : ℕ} {pub : Fin 5 → Word w} {state : Word w}
    {m : Memory w}

theorem eval_calendar_entry {d : ℕ} (A : Schedule.LevelCalendar.Calendar d) (pub : Fin 5 → Word w)
    (m : Memory w) (L : DescriptorSpace.Layout)
    (dir : pub 1 = ((directoryBase L) : Word w)) (pitch : A.rowPitch = L.shape.arity + 3)
    (total : m (pub 3).val = ((directoryRows L) : Word w))
    (strideEq : m (pub 1 - 1).val = ((levelWords L) : Word w)) :
    Entry L (A.levelsPerBlock*A.level (m (pub 2).val).val) pub
      (Schedule.LevelCalendar.header A pub m) m := by
  refine ⟨?_,strideEq⟩
  unfold Schedule.LevelCalendar.header
  rw [dir, pitch, total, ← dir, strideEq, dir]
  simp only [levelStart, levelsBase, Nat.cast_add, Nat.cast_mul]
  ring

end CompressorRecords.LevelFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling a finite block of native scans

Each phase contains its worker and exactly the expressions for that worker's
public bank. The phase's position in the program determines the tag written
by its planner. The initial sequence and one complete block determine the
instruction table. The number of repeated blocks enters through the runtime
row count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe PrimedStackRAM Schedule
open scoped Fin.CommRing

theorem publish_native {w : ℕ} (dest value : Expr) (pub : Fin 2 → Word w) (s : Word w)
    (m : Memory w) :
    let M := ((publish dest value).worker.table.instantiate w pub).program
    let es := [.tick,.tick,.tick,.write (pub 0) (pub 1),.tick,.tick]
    execute M 7 (M.start s) m [] = some ⟨es,some (s+1)⟩ ∧
      after m es = writeMemory m (pub 0) (pub 1) ∧ countProbes es = 1 ∧ choiceBits es = [] := by
  refine ⟨?_,rfl,rfl,rfl⟩
  change execute ((PrimedStackRAM.template put 0).instantiate w pub).program (1+put.length)
    ⟨((PrimedStackRAM.template put 0).instantiate w pub).entry,s,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template,run_eq_trace]
  rfl

namespace Script

variable (A : Script)

theorem calendar_total (t : ℕ) : (Schedule.Online.calendar A.plan).total t =
    A.initial.length+t*A.block.length := by
  simp [Schedule.Online.calendar, Schedule.LevelCalendar.recipeCalendar,
    Schedule.LevelCalendar.Calendar.total]

theorem block_phase (t : ℕ) (j : Fin A.block.length) :
    (Schedule.Online.calendar A.plan).phase (A.initial.length+t*A.block.length+j.val) =
      (j.natAdd A.initial.length).val ∧
    (Schedule.Online.calendar A.plan).level (A.initial.length+t*A.block.length+j.val) = t := by
  let K := Schedule.Online.calendar A.plan
  have hb : K.block.length = A.block.length :=
    by simp [K,Schedule.Online.calendar,Schedule.LevelCalendar.recipeCalendar]
  have hi : K.initial.length = A.initial.length :=
    by simp [K,Schedule.Online.calendar,Schedule.LevelCalendar.recipeCalendar]
  simpa only [hb,hi,Fin.val_cast,Fin.val_natAdd] using K.block_phase t (j.cast hb.symm)

end Script

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursorInit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing the scheduler row for the cursor incidence scan

The initializer reads eight public words. It multiplies the degree, cursor
count and two binary radices to obtain the loop count. Successive additions
give the starts of the six incidence columns. A single burst then writes the
worker tag, first row, row count and the worker's eleven parameters.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CursorRAM.ScheduleInit

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

private theorem stores_at {m : Memory w} (xs : List (Word w)) (row : Word w)
    (h : Greedy.Stores m row xs) (fit : row.val + xs.length ≤ 2^w) {i : ℕ} (hi : i < xs.length) :
    m (row.val + i) = xs[i] := by
  induction xs generalizing row i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact h.1
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have room : row.val + 1 < 2^w := by simp only [List.length_cons] at fit; omega
      have inc : (row + 1).val = row.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2^w), Nat.mod_eq_of_lt room]
      have ht := ih (row+1) h.2 (by rw [inc]; simp only [List.length_cons] at fit; omega) hi'
      simpa only [inc, Nat.add_right_comm, Nat.add_assoc, Nat.one_add, List.getElem_cons_succ] using ht

end CompressorRecords.CursorRAM.ScheduleInit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological source kernels in external memory

The native descriptor recipe consists of heterogeneous kernels, with
each segment starting from the data memory produced by the preceding one.
Packets retain the source ordinal, actual input memory and report list
when the online dispatcher inserts its control calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords
open BurstRAM

theorem SourceWalk.singleton {w : ℕ} {J : Type*} {source : J → Memory w → List (Report w) → Prop}
    {i : J} {m : Memory w} {rs : List (Report w)} (h : source i m rs) :
    SourceWalk source [i] m rs := by simpa using SourceWalk.next h (SourceWalk.done _)

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFormulaFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses accessed by a compiled formula row

A load first evaluates its address in entry memory. The compiler's scratch
register then contains exactly that address when the read executes. After
the destination and field expressions finish, the row writer stores one
word at each consecutive machine address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (run)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (compile_value)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.formulas)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.scratch)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.slot)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.emit)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (room)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (slot_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (storeLog)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (eval_cost)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (FormulaRow.carrier)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (FormulaRow.paramIndex)

variable {w r k g : ℕ}

private theorem store_no_reads (data : ℕ → Prop) (dest : Word w) (vs : List (Word w)) :
    Reads data (storeLog dest vs) := by
  induction vs generalizing dest with
  | nil => simp [storeLog,Reads]
  | cons v vs ih =>
    intro a x hx
    apply ih (dest+1) a x
    simpa [storeLog] using hx

private theorem store_writes (data : ℕ → Prop) (dest : Word w) (vs : List (Word w))
    (cells : ∀ i : Fin vs.length, data (dest+(i.val : Word w)).val) : Writes data (storeLog dest vs) := by
  induction vs generalizing dest with
  | nil => simp [storeLog,Writes]
  | cons v vs ih =>
    intro a x hx
    simp only [storeLog,List.mem_cons,Event.write.injEq,reduceCtorEq,false_or] at hx
    rcases hx with ⟨rfl,rfl⟩ | hx
    · simpa only [Fin.val_zero,Nat.cast_zero,add_zero] using cells 0
    · apply ih (dest+1) _ a x hx
      intro i
      simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1 : Word w)] using cells i.succ

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadata
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the DFS descriptor and prefix of a compressor substep

The planner emits three one-call rows. The first worker copies twelve
computed operands into the input graph header. The other two workers set
the next graph's DFS layer base and producing role. The native writer
reads its public operand bank before its first external store.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockMetadata

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe RowRecipe DescriptorSpace BlockPlanner LevelFields
open scoped Fin.CommRing

variable {w : ℕ}

private theorem load_bank (pub : Fin 13 → Word w) (s : Word w) (m : Memory w)
    (js : List (Fin 13)) (regs : PrimedStackRAM.Regs w 13) (j : Fin 13) :
    (evaluate pub s m (js.map fun i ↦ (⟨i,.publicWord i⟩ : Assign 13 13)) regs).2 j =
      if j ∈ js then pub j else regs j := by
  induction js generalizing regs with
  | nil => simp [evaluate]
  | cons i js ih =>
    simp only [List.map_cons, evaluate, RHS.value, ih, List.mem_cons]
    by_cases e : j=i <;> by_cases h : j ∈ js <;> simp [e,h]

theorem writer_values (pub : Fin 13 → Word w) (s : Word w) (m : Memory w) :
    writer.values pub s m = pub := by
  funext i
  change (evaluate pub s m ((List.finRange 13).map _) _).2 i = _
  rw [load_bank,ite_eq_left (List.mem_finRange i)]

theorem writer_address (pub : Fin 13 → Word w) (s : Word w) (m : Memory w) :
    writer.address pub s m = pub 0 := by rw [Recipe.address, writer_values]; rfl

theorem writer_words (pub : Fin 13 → Word w) (s : Word w) (m : Memory w) :
    writer.words pub s m = List.ofFn (fun j : Fin 12 ↦ pub j.succ) := by
  rw [Recipe.words, writer_values]
  rfl

open _root_.OAI.Computability.VPVNP.CompressorRecords.CursorRAM.ScheduleInit (stores_at)

/-- The worker uses 12 external probes, all writes. The returned cursor
advances once even when the first input field has numerical value zero. -/
theorem write_native (pub : Fin 13 → Word w) (s : Word w) (m : Memory w)
    (fit : (pub 0).val+12 ≤ 2^w) :
    let M := writer.table.instantiate w pub
    let rep := writer.report pub s m
    execute M.program 42 (M.program.start s) m [] = some rep ∧ rep.result = some (s+1) ∧
      (∀ j : Fin 12, after m rep.events ((pub 0).val+j.val) = pub j.succ) ∧
      (∀ addr, addr < (pub 0).val ∨ (pub 0).val+12 ≤ addr → after m rep.events addr = m addr) ∧
      rep.events.length = 41 ∧ rep.probes = 12 ∧ choiceBits rep.events = [] := by
  intro M rep
  have room : (writer.address pub s m).val + (9+3) ≤ 2^w := by rwa [writer_address]
  have stored := row_stores writer pub s m room
  rw [writer_address,writer_words] at stored
  obtain ⟨ht,hp,hc⟩ := report_cost writer pub s m
  refine ⟨execute_row writer pub s m [] 42 (by decide),rfl,?_,?_,ht,hp,hc⟩
  · intro j
    have hj : j.val < (List.ofFn (fun i : Fin 12 ↦ pub i.succ)).length :=
      by simpa only [List.length_ofFn] using j.isLt
    exact (stores_at _ _ stored (by simpa using fit) hj).trans (List.getElem_ofFn hj)
  · intro addr h
    exact row_outside writer pub s m room addr (by rwa [writer_address])

open SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (storeLog)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (eval_cost)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (store_writes)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (store_no_reads)

/-- Native worker footprints. Planner evaluation of the operand expressions
takes place in a separate burst. -/
theorem writer_footprint (pub : Fin 13 → Word w) (s : Word w) (m : Memory w)
    (fit : (pub 0).val+12 ≤ 2^w) (data : ℕ → Prop) (cells : ∀ i : Fin 12, data ((pub 0).val+i.val)) :
    let es := (writer.report pub s m).events
    Reads (fun _ ↦ False) es ∧ Writes data es := by
  intro es
  have count : countProbes (evaluate pub s m writer.lines (fun _ ↦ 0)).1 = 0 :=
    (eval_cost pub s m writer.lines _).2
  have init := FlowFootprint.bounds_of_noProbes (fun _ ↦ False) data count
  have stores : Writes data (storeLog (writer.address pub s m) (writer.words pub s m)) := by
    rw [writer_address,writer_words]
    apply store_writes
    intro i
    have hi : i.val < 12 := by simpa only [List.length_ofFn] using i.isLt
    rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : i.val < 2^w),
      Nat.mod_eq_of_lt (by omega : (pub 0).val+i.val < 2^w)]
    exact cells ⟨i.val,hi⟩
  constructor <;> intro a v h
  all_goals simp only [es,Recipe.report,List.mem_append,List.mem_cons,List.not_mem_nil,reduceCtorEq,or_false] at h
  · exact h.elim (init.1 a v) (store_no_reads (fun _ ↦ False) _ _ a v)
  · exact h.elim (init.2 a v) (stores a v)

private theorem raw_store (dest val : Expr) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) :
    BlockHeaderRun.rawCall (BlockPlanner.publish dest val) pub s m 7 =
      some (storeReport (dest.eval pub s m) (val.eval pub s m)) := by
  let data : Fin 2 → Word w := bank (BlockPlanner.publish dest val) pub s m
  exact (BlockPlanner.publish_native dest val data 0 m).1

private theorem store_after (m : Memory w) (dest val : Word w) :
    after m (storeReport dest val).events = writeMemory m dest val := rfl

/-- The three visits run on consecutive memory images. All other addresses,
including the original layer base, cursor frame, and both pointer banks,
retain their original values. -/
theorem publish_metadata {L : Layout} {first step : ℕ} {pub : Fin 5 → Word w}
    {s : Word w} (m : Memory w) (entry : Entry L first pub s m)
    (recordLimit slotDegree : ℕ) (role : Role) (v : Fields) (oldSites : ℕ)
    (sitesEq : (sites step).eval pub s m = (oldSites : Word w))
    (wide : 30 ≤ L.shape.scalarFields) (nextLevel : first+(step+1) < L.levels)
    (room : endAddress L < 2^w) (pitchBefore : (pub 1-1).val < levelStart L (first+step)) :
    let head := levelStart L (first+step)
    let next := levelStart L (first+(step+1))
    ∃ rs, SourceWalk (Source pub s) (visits L.shape step recordLimit slotDegree role v) m rs ∧
      let out := after m (eventLog rs)
      (∀ j : Fin 12, out (head+15+j.val) = (fieldExprs L.shape step recordLimit slotDegree v j).eval pub s m) ∧
      out (next+14) = m (head+14) + ((recordLimit+2 : ℕ) : Word w) * (oldSites : Word w) ∧
      out (next+27) = (role.code : Word w) ∧
      (∀ x, (x < head+15 ∨ head+27 ≤ x) → x ≠ next+14 → x ≠ next+27 → out x = m x) ∧
      Reads (fun _ ↦ False) (eventLog rs) ∧
      Writes (fun x ↦ (head+15 ≤ x ∧ x<head+27) ∨ x=next+14 ∨ x=next+27) (eventLog rs) ∧
      rs.length = 3 ∧ RAMBuckets.cost Report.probes rs = 17 := by
  intro head next
  have advanceHead (i : ℕ) : levelStart L (i+1) = levelStart L i + levelWords L := by
    simp only [levelStart,Nat.succ_mul,Nat.add_assoc]
  have hw : 30 ≤ levelWords L := by unfold levelWords levelHeaderWords; omega
  have hn : head+30 ≤ next := by
    change levelStart L (first+step)+30 ≤ levelStart L (first+(step+1))
    rw [← Nat.add_assoc,advanceHead]
    omega
  have hi := level_room L room (⟨first+(step+1),nextLevel⟩ : Fin L.levels)
  have hnext : next+30 < 2^w := by
    change levelStart L ((first+(step+1))+1) < 2^w at hi
    rw [advanceHead] at hi
    change levelStart L (first+(step+1))+30 < _
    omega
  let data : Fin 13 → Word w := bank (current L.shape step recordLimit slotDegree v) pub s m
  have dest : (data 0).val = head+15 := by
    change ((address step 15).eval pub s m).val = _
    rw [eval_address entry,Fin.val_natCast,Nat.mod_eq_of_lt (by change head+15 < _; omega)]
  let r := writer.report data 0 m
  let m₁ := after m r.events
  obtain ⟨raw₁,_,fields,unchanged,_,probes,_⟩ := write_native data 0 m (by rw [dest]; omega)
  rw [dest] at fields unchanged
  have keep₁ (addr : ℕ) (h : addr < head+15 ∨ head+27 ≤ addr) : m₁ addr = m addr := by
    apply unchanged; omega
  have e₁ : Entry L first pub s m₁ := ⟨entry.pointer,(keep₁ _ (.inl (by omega))).trans entry.pitch⟩
  have prefixEq : (nextBase step recordLimit).eval pub s m₁ =
      m (head+14)+((recordLimit+2 : ℕ) : Word w)*(oldSites : Word w) := by
    have read (i : ℕ) (hi : i < 15) :
        (scalar step i).eval pub s m₁ = (scalar step i).eval pub s m := by
      rw [eval_scalar e₁,eval_scalar entry]
      · exact keep₁ _ (.inl (by change head+i < _; omega))
      all_goals change head+i < 2^w; omega
    have pos : (sites step).eval pub s m₁ = (sites step).eval pub s m := by
      change (scalar step 0).eval pub s m₁ * (scalar step 2).eval pub s m₁ =
        (scalar step 0).eval pub s m * (scalar step 2).eval pub s m
      rw [read 0 (by decide),read 2 (by decide)]
    change (scalar step 14).eval pub s m₁ + ((recordLimit+2 : ℕ) : Word w)*(sites step).eval pub s m₁ = _
    rw [read 14 (by decide),eval_scalar entry, pos,sitesEq]
    change head+14 < 2^w
    omega
  let prefixWord := m (head+14)+((recordLimit+2 : ℕ) : Word w)*(oldSites : Word w)
  let r₂ := storeReport ((next+14 : ℕ) : Word w) prefixWord
  let m₂ := after m₁ r₂.events
  have raw₂ : BlockHeaderRun.rawCall (outputBase step recordLimit) pub s m₁ 7 = some r₂ := by
    rw [outputBase, raw_store, eval_address e₁,prefixEq]
  have m₂eq : m₂ = writeMemory m₁ ((next+14 : ℕ) : Word w) prefixWord := store_after ..
  have keep₂ (addr : ℕ) (h : addr ≠ next+14) : m₂ addr = m₁ addr := by
    rw [m₂eq,writeMemory,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),ite_eq_right h]
  have e₂ : Entry L first pub s m₂ := ⟨entry.pointer,(keep₂ _ (by omega)).trans e₁.pitch⟩
  let r₃ := storeReport ((next+27 : ℕ) : Word w) (role.code : Word w)
  let m₃ := after m₂ r₃.events
  have raw₃ : BlockHeaderRun.rawCall (outputRole step role) pub s m₂ 7 = some r₃ := by
    rw [outputRole,raw_store,eval_address e₂]; rfl
  have m₃eq : m₃ = writeMemory m₂ ((next+27 : ℕ) : Word w) (role.code : Word w) := store_after ..
  have keep₃ (addr : ℕ) (h : addr ≠ next+27) : m₃ addr = m₂ addr := by
    rw [m₃eq,writeMemory,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),ite_eq_right h]
  let rs := [r,r₂,r₃]
  have singleton (mem : Memory w) (r : Report w) : after mem (eventLog [r]) = after mem r.events := by
    simp [eventLog]
  have seq₂ : SourceWalk (Source pub s) [outputBase step recordLimit,outputRole step role] m₁ [r₂,r₃] := by
    apply SourceWalk.next (rs := [r₂]) (ts := [r₃]) ⟨7,r₂,rfl,by decide,by decide,by simp [r₂,storeReport],raw₂⟩
    rw [singleton]
    exact SourceWalk.singleton ⟨7,r₃,rfl,by decide,by decide,by simp [r₃,storeReport],raw₃⟩
  have seq : SourceWalk (Source pub s) (visits L.shape step recordLimit slotDegree role v) m rs := by
    apply SourceWalk.next (rs := [r]) (ts := [r₂,r₃]) ⟨42,r,rfl,by decide,le_rfl,by simp [r,Recipe.report],raw₁⟩
    rwa [singleton]
  have final : after m (eventLog rs) = m₃ := by
    simp only [rs,eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,after,List.foldl_append]
    rfl
  refine ⟨rs,seq,?_⟩
  rw [final]
  refine ⟨?_,?_,?_,?_,?_,?_,rfl,?_⟩
  · intro j
    have hj := j.isLt
    rw [keep₃ _ (by omega),keep₂ _ (by omega)]
    exact fields j
  · rw [keep₃ _ (by omega),m₂eq,writeMemory,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),ite_eq_left rfl]
  · rw [m₃eq,writeMemory,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),ite_eq_left rfl]
  · intro x hx h₂ h₃
    exact (keep₃ _ h₃).trans ((keep₂ _ h₂).trans (keep₁ _ hx))
  · intro addr val read
    have hr := (writer_footprint data 0 m (by rw [dest]; omega) (fun _ ↦ True) (fun _ ↦ trivial)).1
    change Event.read addr val ∈ r.events ++ (r₂.events ++ (r₃.events ++ [])) at read
    exact hr addr val (by simpa [r₂,r₃,storeReport] using read)
  · intro addr val wr
    let region := fun x ↦ (head+15 ≤ x ∧ x<head+27) ∨ x=next+14 ∨ x=next+27
    have hw := (writer_footprint data 0 m (by rw [dest]; omega) region
      (fun i ↦ Or.inl (by rw [dest]; have := i.isLt; omega))).2
    change Event.write addr val ∈ r.events ++ (r₂.events ++ (r₃.events ++ [])) at wr
    rcases List.mem_append.mp wr with h | h
    · exact hw addr val h
    · simp only [r₂,r₃,storeReport,List.mem_append,List.mem_cons,List.not_mem_nil,reduceCtorEq,
        Event.write.injEq,false_or,or_false] at h
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact Or.inr (Or.inl (Nat.mod_eq_of_lt (by omega)))
      · exact Or.inr (Or.inr (Nat.mod_eq_of_lt (by omega)))
  · change (1+r.probes)+(1+1+(1+1+0)) = 17
    change r.probes = 12 at probes
    omega

open PairSimulation.TraversalRoles PairSimulation.TraversalRows

end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The online descriptor program for a fixed compression template

The initial four visits publish the cursor counts, construct its incidence
table and mark its role. One block contains the prescribed shrinking
substeps in increasing order and one degree refresh. Every phase computes
its operands from the live RAM. The script depends on the fixed compressor
template. The input size, iteration count and choices enter through RAM
and the branch tapes.

Table zero holds the greedy, rank, term and selected placement data of a
shrink, or the packed allocation of a refresh. Tables one through five
hold the AB intersections, surviving width and interval rows, sorted-slot
workspace, refresh preimages, and shrink resident tables, respectively.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockProgram

open BurstRAM PhaseRecipe BlockPlanner Compression DescriptorSpace
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem termPointers_length (step : ℕ) (h s l a : Expr) : (termPointers step h s l a).length =
    4 := by
  simp [termPointers]

end CompressorRecords.BlockProgram

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockGroups
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Windows for source runs in the online descriptor script

Each native source trace occupies a contiguous range in the fixed block.
The windows identify the worker for each visit and its ordinal among all
the heterogeneous substeps. They can be applied to the source packets
without numbering the repeated instances of the same instruction table by hand.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockGroups

open PhaseRecipe BlockPlanner Compression

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem shrink_offset (i : Fin S.steps) (j : Fin 12) :
    (shrink B i j).before.length = (BlockIndex.earlier B i).length+((parts B i).take
      j.val).flatten.length :=
  List.length_append ..

end CompressorRecords.BlockGroups

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceLaunch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical launch certificate for the current script phase -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM Schedule BlockPlanner DescriptorSpace

variable {w : ℕ} (A : Script) (base : Word w)
local notation "g₀" => arity A.catalog
local notation "P₀" => Workspace.ports g₀ base

/-- Public field evaluation is all that a typed source stage needs to supply
to identify its computed runtime launch. -/
theorem launch_of_evaluation (L : Layout) (hg : g₀=L.shape.arity) (hb : base.val=L.base) (fit : levelStart L 0 < 2^w)
    (m : Memory w) (v : Visit A w) (room : (m (P₀).ordinal.val).val < directoryRows L)
    (active : m (P₀).ordinal.val < m (P₀).rows.val)
    (st : A.operand base m v.phase (A.visit v.phase).initial = v.start)
    (stop : A.operand base m v.phase (A.visit v.phase).stop = v.stop)
    (args : ∀ i, A.operand base m v.phase ((A.visit v.phase).params i) = v.params i) : v.Launch P₀ m := by
  have eq : evaluated A base m v.phase v.fuel v.choices = v := by
    cases v
    simp_all [evaluated]
    exact funext args
  exact eq ▸ evaluated_launch A base L hg hb fit m v.phase v.fuel v.choices room active

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native header packets at their actual script occurrences -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.HeaderPacket

open BurstRAM PhaseRecipe BlockPlanner BlockHeaderRun DescriptorSpace SourceTransport SourceOnline
open scoped Fin.CommRing

variable {w : ℕ}

theorem attach_runs {L : Layout} (A : Script) (j : Fin A.size) {v pub s m rs fuel bits}
    (occurrence : A.visit j = v) (h : Run (w := w) L pub s v m rs fuel bits) :
    (attach A j pub s m fuel bits).Runs m rs := by
  subst v
  exact h.execute

theorem attach_checked {L : Layout} (A : Script) (j : Fin A.size) {v pub s m rs fuel bits}
    (occurrence : A.visit j = v) (h : Run (w := w) L pub s v m rs fuel bits) (cap : ℕ)
    (recipe : (A.plan.recipes j).2.code.length+1+2*Schedule.Online.N A.size A.size+5 ≤ cap)
    (clock : fuel+3+4*((A.catalog j).params+1)+2*Schedule.Online.N A.size A.size+5 ≤ cap) :
    Checked A L cap ⟨attach A j pub s m fuel bits,m,rs⟩ := by
  subst v
  exact ⟨h.positive,recipe,clock,h.progress,h.read,h.write⟩

theorem singleton {L : Layout} {v : BlockPlanner.Visit} {pub : Fin 5 → Word w} {s : Word w}
    {m : Memory w} {r : Report w} {fuel : ℕ} (positive : 0 < fuel)
    (run : rawCall v pub s m fuel = some r)
    (step : v.initial.eval pub s m < v.stop.eval pub s m)
    (ret : r.result = some (v.stop.eval pub s m))
    (rd : Reads (levelStart L 0 ≤ ·) r.events) (wr : Writes (levelStart L 0 ≤ ·) r.events) :
    Run L pub s v m [r] fuel [[]] := by
  refine ⟨positive,?_,.next step ret (.done le_rfl),?_,?_⟩
  · dsimp only
    rw [runSegment]
    change (match rawCall v pub s m fuel with
      | none => none
      | some rep => (some ([] : List (Report w))).map (rep :: ·)) = _
    rw [run]; rfl
  · simpa only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using rd
  · simpa only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using wr

open Compression LevelFields

end CompressorRecords.HeaderPacket

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPublishedHeadsRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native publication of consecutive DFS header words

Each published head executes one fixed six-instruction write and returns its
cursor at one. The following source packet evaluates its operands on the
memory left by that write. The frame and readback proofs ensure that each
value is the one computed from the original graph and its arena pointers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace PhaseRecipe BlockPlanner BlockHeaderRun SourceTransport SourceOnline
open scoped Fin.CommRing

variable {w N : ℕ}

theorem one (L : Layout) (pub : Fin 5 → Word w) (s : Word w) (dest val : Expr) (m : Memory w)
    (hw : 1 < 2^w) (hd : levelStart L 0 ≤ (dest.eval pub s m).val) :
    let d := dest.eval pub s m
    let x := val.eval pub s m
    HeaderPacket.Run L pub s (publish dest val) m [report d x] 7 [[]] ∧
      after m (eventLog [report d x]) = writeMemory m d x := by
  intro d x
  let par : Fin 2 → Word w := ![d,x]
  have raw : rawCall (publish dest val) pub s m 7 = some (report d x) := by
    have eq : (fun i ↦ ((publish dest val).params i).eval pub s m) = par := by
      funext i; fin_cases i <;> rfl
    unfold rawCall
    rw [eq]
    have h := (publish_native dest val par 0 m).1
    have i₀ : (publish dest val).initial.eval pub s m = 0 := Nat.cast_zero
    have p₀ : par 0 = d := rfl
    have p₁ : par 1 = x := rfl
    simpa only [i₀,p₀,p₁,report,zero_add] using h
  refine ⟨HeaderPacket.singleton (by decide) raw ?_ ?_ ?_ ?_,rfl⟩
  · apply Fin.lt_def.mpr
    change 0 % 2^w < 1 % 2^w
    simp [Nat.mod_eq_of_lt hw]
  · change some (1 : Word w) = some ((1 : ℕ) : Word w); simp
  · intro a v hv; simp [report] at hv
  · intro a v hv; simp [report] at hv; exact hv.1 ▸ hd

variable (L : Layout) (pub : Fin 5 → Word w) (state : Word w) (original : Memory w)
    (base : ℕ) (dst rhs : Fin N → Expr)

local notation "stage" => (fun j ↦ publish (dst j) (rhs j))
local notation "packet" => (fun j : Fin N ↦ report ((base + Fin.val j : ℕ) : Word w) (Expr.eval pub state original (rhs j)))
local notation "kernel" => (fun v m rs ↦ HeaderPacket.Run L pub state v m rs 7 [[]])

variable (hw : 1 < 2^w) (data : levelStart L 0 ≤ base) (fit : base+N ≤ 2^w)
    (stable : ∀ m, Agree (Outside base N) m original → ∀ j : Fin N,
      (dst j).eval pub state m = ((base+j.val : ℕ) : Word w) ∧
      (rhs j).eval pub state m = (rhs j).eval pub state original)

include hw data fit stable in
private theorem run_list (js : List (Fin N)) (nd : js.Nodup) (mem : Memory w)
    (frame : Agree (Outside base N) mem original) :
    let rs := js.map packet
    SourceWalk kernel (js.map stage) mem rs ∧
      (∀ j ∈ js, after mem (eventLog rs) (base+j.val) = (rhs j).eval pub state original) ∧
      ∀ a, (∀ j ∈ js, a ≠ base+j.val) → after mem (eventLog rs) a = mem a := by
  induction js generalizing mem with
  | nil =>
    refine ⟨.done _,?_,fun _ _ ↦ rfl⟩
    intro j hj; cases hj
  | cons j js ih =>
    let addr : Word w := ((base+j.val : ℕ) : Word w)
    let x := (rhs j).eval pub state original
    let mid := writeMemory mem addr x
    have atAddr : addr.val = base+j.val := Nat.mod_eq_of_lt (by have := j.isLt; omega)
    obtain ⟨dval,xval⟩ := stable mem frame j
    have hmin : levelStart L 0 ≤ ((dst j).eval pub state mem).val := by
      rw [dval]; change _ ≤ addr.val; rw [atAddr]; omega
    obtain ⟨call,update⟩ := one L pub state (dst j) (rhs j) mem hw hmin
    rw [dval,xval] at call update
    have midFrame : Agree (Outside base N) mid original := by
      intro a ha
      have neq : a ≠ base+j.val := by have := j.isLt; unfold Outside at ha; omega
      change (if a = addr.val then _ else _) = _
      rw [atAddr,ite_eq_right neq]
      exact frame _ ha
    obtain ⟨tail,read,keep⟩ := ih (List.nodup_cons.mp nd).2 mid midFrame
    have eq : after mem (eventLog ((j::js).map packet)) = after mid (eventLog (js.map packet)) := by
      exact (SourceWalk.after_append mem [packet j] (js.map packet)).trans
        (congrArg (fun m ↦ after m (eventLog (js.map packet))) update)
    have tail' : SourceWalk kernel (js.map stage) (after mem (eventLog [packet j])) (js.map packet) := by
      rw [update]; exact tail
    refine ⟨SourceWalk.next call tail',?_,?_⟩
    · intro k hk
      rw [eq]
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [keep _ (fun l hl e ↦ (List.nodup_cons.mp nd).1 (by
          rw [show k = l from Fin.ext (Nat.add_left_cancel e)]; exact hl))]
        simp [mid,writeMemory,atAddr,x]
      · exact read k hk
    · intro a ha
      rw [eq,keep _ (fun k hk ↦ ha k (List.mem_cons_of_mem _ hk))]
      simp [mid,writeMemory,atAddr,ha j (List.mem_cons_self ..)]

include hw data fit stable in
theorem run : Published L pub state original base dst rhs := by
  obtain ⟨walk,read,keep⟩ := run_list L pub state original base dst rhs hw data fit stable
    (List.finRange N) (List.nodup_finRange _) original (fun _ _ ↦ rfl)
  have ofFn {α : Type} (f : Fin N → α) : (List.finRange N).map f = List.ofFn f := by
    apply List.ext_getElem <;> simp
  rw [ofFn stage,ofFn packet] at walk
  rw [ofFn packet] at read keep
  refine ⟨walk,fun j ↦ read j (List.mem_finRange _),fun a ha ↦ keep _ (fun j _ ↦ ?_)⟩
  have := j.isLt
  unfold Outside at ha
  omega

/-- Specialize the consecutive destinations to fields of the old level
header. Its physical pitch survives every publication. -/
theorem run_fields (L : Layout) (first step offset : ℕ) (pub : Fin 5 → Word w) (state : Word w)
    (original : Memory w) (rhs : Fin N → Expr) (entry : LevelFields.Entry L first pub state original)
    (hw : 1 < 2^w) (fit : levelStart L (first+step)+offset+N ≤ 2^w)
    (pitch : Outside (levelStart L (first+step)+offset) N (pub 1-1).val)
    (stable : ∀ m, Agree (Outside (levelStart L (first+step)+offset) N) m original →
      ∀ j, (rhs j).eval pub state m = (rhs j).eval pub state original) :
    Published L pub state original (levelStart L (first+step)+offset)
      (fun j ↦ LevelFields.address step (offset+j.val)) rhs := by
  apply run _ _ _ _ _ _ _ hw _ fit
  · intro m frame j
    have e : LevelFields.Entry L first pub state m := ⟨entry.pointer,(frame _ pitch).trans entry.pitch⟩
    refine ⟨?_, stable m frame j⟩
    rw [LevelFields.eval_address e]
    simp only [Nat.add_assoc]
  · unfold levelStart; omega

theorem packet_cost : RAMBuckets.cost Report.probes (List.ofFn packet) = 2*N := by
  generalize h : List.ofFn packet = rs
  have lens : rs.length = N := h ▸ List.length_ofFn
  have cap (r : Report w) (hr : r ∈ rs) : r.probes = 1 :=  by
    rw [← h,List.mem_ofFn] at hr
    obtain ⟨i,rfl⟩ := hr; rfl
  rw [← lens]
  clear h lens
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change 1+r.probes+RAMBuckets.cost Report.probes rs = _
    rw [cap r (List.mem_cons_self ..),ih (fun z hz ↦ cap z (List.mem_cons_of_mem _ hz)),List.length_cons]
    omega

end CompressorRecords.PublishedHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadStability
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory read by the published term and DFS heads

The address formulas use four scalar words of the old level, its table
heads and the block pitch. The selected shrinking layout needs one more
read from the score table. Each of these cells is outside the fields
published at offsets 36 through 53.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockHeadStability

open BurstRAM BurstRAM.PrivateRAM DescriptorSpace PhaseRecipe LevelFields Compression SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {pub : Fin 5 → Word w} {state : Word w} {original mem : Memory w}
variable {L : Layout} {first : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

private theorem eval_add (p : Fin 5 → Word w) (s : Word w) (m : Memory w) (x y : Expr) :
    (x.add y).eval p s m = x.eval p s m + y.eval p s m := rfl

private theorem eval_mul (p : Fin 5 → Word w) (s : Word w) (m : Memory w) (x y : Expr) :
    (x.mul y).eval p s m = x.eval p s m * y.eval p s m := rfl

private theorem eval_lit (p : Fin 5 → Word w) (s : Word w) (m : Memory w) (n : ℕ) :
    (Expr.lit n).eval p s m = (n : Word w) := rfl

private theorem readInputs {step offset N : ℕ} (entry : Entry L first pub state original)
    (room : levelStart L (first+step)+66 ≤ 2^w) (pitch : (pub 1-1).val < levelStart L (first+step)+36)
    (lo : 36 ≤ offset) (hi : offset+N ≤ 54)
    (frame : Agree (PublishedHeads.Outside (levelStart L (first+step)+offset) N) mem original) :
    Inputs B step pub state mem original := by
  let base := levelStart L (first+step)
  have pitchKeep : mem (pub 1-1).val = original (pub 1-1).val :=
    frame _ (.inl (pitch.trans_le (Nat.add_le_add_left lo _)))
  have afterEntry : Entry L first pub state mem := ⟨entry.pointer,pitchKeep.trans entry.pitch⟩
  have scalarKeep (j : ℕ) (small : j < 66) (apart : j < 36 ∨ 54 ≤ j) :
      same pub state mem original (scalar step j) := by
    have fits : base+j < 2^w := (Nat.add_lt_add_left small _).trans_le room
    rw [same,eval_scalar afterEntry step j fits,eval_scalar entry step j fits]
    exact frame _ (apart.imp (fun h => Nat.add_lt_add_left (h.trans_le lo) _)
      (fun h => by change base+offset+N ≤ base+j; omega))
  refine ⟨scalarKeep 0 (by decide) (by decide),scalarKeep 1 (by decide) (by decide),
    scalarKeep 2 (by decide) (by decide),scalarKeep 3 (by decide) (by decide),fun j => ?_,?_⟩
  · change same pub state mem original (scalar step (54+6+j.val))
    exact scalarKeep _ (by have := j.isLt; omega) (.inr (by omega))
  · exact (eval_atLevel afterEntry (step+1)).trans (eval_atLevel entry (step+1)).symm

open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)

variable (i : Fin S.steps)

private theorem bundle_heads (h : Inputs B i.val pub state mem original) :
    let st := i.val
    let d := a i
    let o := origin B i
    same pub state mem original (ShrinkBundlePlan.owner st d o) ∧
    same pub state mem original (ShrinkBundlePlan.ranks st d o) ∧
    same pub state mem original (ShrinkBundlePlan.ids st d o) ∧
    same pub state mem original (ShrinkBundlePlan.sorted st d o) ∧
    same pub state mem original (ShrinkBundlePlan.prefixStart st d o) ∧
    same pub state mem original (ShrinkBundlePlan.abStart st d o) ∧
    same pub state mem original (ShrinkBundlePlan.absoluteCD st d o) ∧
    same pub state mem original (ShrinkBundlePlan.blockSize st d) := by
  simp only [same,ShrinkBundlePlan.absoluteCD,ShrinkBundlePlan.prefixStart,ShrinkBundlePlan.abStart,
    ShrinkBundlePlan.totalStart,ShrinkBundlePlan.sorted,ShrinkBundlePlan.ranks,ShrinkBundlePlan.gathered,
    ShrinkBundlePlan.ids,ShrinkBundlePlan.counts,ShrinkBundlePlan.owner,ShrinkBundlePlan.preliminary,
    ShrinkBundlePlan.rectangle,ShrinkBundlePlan.bucketCount,ShrinkBundlePlan.blockSize,ShrinkBundlePlan.bundles,
    GreedyLevelPlan.greedyStop,GreedyLevelPlan.zeroAddress,GreedyLevelPlan.shiftBase,GreedyLevelPlan.offsetBase,
    recordsEnd,firstRecord,sites,slots,origin,eval_add,eval_mul,eval_lit,h.arena,h.vertex,h.deg,h.lane,h.residual,
    and_self]

private theorem selected_heads (h : Inputs B i.val pub state mem original) :
    let c := chosen B i
    let terms := ShrinkBundlePlan.termInputs i.val (a i) (origin B i)
    same pub state mem original c.termBase ∧ same pub state mem original (ShrinkTermRecipe.dense (a i) terms) ∧
    same pub state mem original (SelectedPlan.roleBase c) ∧ same pub state mem original (SelectedPlan.layoutCell c) := by
  have hab := (bundle_heads B i h).2.2.2.2.2.1
  simp only [same,chosen,ShrinkBlockInputs.selectedInputs,SelectedPlan.roleBase,SelectedPlan.placementBase,
    SelectedPlan.layoutCell,SelectedPlan.scoreBase,ShrinkTermRecipe.term,ShrinkTermRecipe.dense,ShrinkTermRecipe.count,
    ShrinkTermRecipe.bundles,ShrinkBundlePlan.termInputs,sites,eval_add,eval_mul,eval_lit,
    h.vertex,h.deg,h.lane,h.residual,hab,and_self]

private theorem slot_heads (h : Inputs B i.val pub state mem original) :
    let ar := BlockProgram.arena B i.val 3
    let c := SlotLevel.Recipe.counts (ShrinkBlockInputs.slotTemplate i)
      (ShrinkBlockInputs.slotInputs B (F B) i (origin B i) ar)
    same pub state mem original c.rows ∧ same pub state mem original c.inverse := by
  simp only [same,SlotLevel.Recipe.counts,ShrinkBlockInputs.slotInputs,ShrinkBlockInputs.newSites,
    eval_add,eval_mul,eval_lit,h.arena,h.vertex,h.residual,and_self]

/-- The selected score bit lies after the publication window whenever the
term region starts beyond the header and the final score offset fits. -/
theorem layoutCell_after (base term rows : ℕ)
    (ht : (chosen B i).termBase.eval pub state original = (term : Word w))
    (hn : (chosen B i).motifs.eval pub state original = (rows : Word w)) (low : base+54 ≤ term)
    (fit : term+rows*(chosen B i).termStride+2 < 2^w) :
    base+54 ≤ ((SelectedPlan.layoutCell (chosen B i)).eval pub state original).val := by
  have hw : (SelectedPlan.layoutCell (chosen B i)).eval pub state original =
      ((term+rows*(chosen B i).termStride+2 : ℕ) : Word w) := by
    simp only [SelectedPlan.layoutCell,SelectedPlan.scoreBase,eval_add,eval_mul,eval_lit,ht,hn,Nat.cast_add,Nat.cast_mul]
  rw [hw,Fin.val_natCast,Nat.mod_eq_of_lt fit]
  omega

variable {offset N : ℕ}

/-- The address of the selected score bit survives all head publications. -/
theorem shrink_layoutCell_stable (entry : Entry L first pub state original)
    (room : levelStart L (first+i.val)+66 ≤ 2^w) (pitch : (pub 1-1).val < levelStart L (first+i.val)+36)
    (lo : 36 ≤ offset) (hi : offset+N ≤ 54)
    (frame : Agree (PublishedHeads.Outside (levelStart L (first+i.val)+offset) N) mem original) :
    (SelectedPlan.layoutCell (chosen B i)).eval pub state mem = (SelectedPlan.layoutCell (chosen B i)).eval pub state original :=
  (selected_heads B i (readInputs B entry room pitch lo hi frame)).2.2.2

set_option maxHeartbeats 1200000 in
theorem shrink_term_stable (entry : Entry L first pub state original)
    (room : levelStart L (first+i.val)+66 ≤ 2^w) (pitch : (pub 1-1).val < levelStart L (first+i.val)+36)
    (lo : 36 ≤ offset) (hi : offset+N ≤ 54)
    (score : levelStart L (first+i.val)+54 ≤ ((SelectedPlan.layoutCell (chosen B i)).eval pub state original).val)
    (frame : Agree (PublishedHeads.Outside (levelStart L (first+i.val)+offset) N) mem original)
    (j : Fin 4) : (shrinkTerms B i j).eval pub state mem = (shrinkTerms B i j).eval pub state original := by
  have h := readInputs B entry room pitch lo hi frame
  obtain ⟨ht,_,_,hc⟩ := selected_heads B i h
  have hs : same pub state mem original (SelectedPlan.layout (chosen B i)) := by
    change mem ((SelectedPlan.layoutCell _).eval _ _ mem).val = _
    rw [hc]
    exact frame _ (.inr (by omega))
  have hab := (bundle_heads B i h).2.2.2.2.2.2.1
  fin_cases j
  · exact ht
  · rfl
  · exact hs
  · exact hab

set_option maxHeartbeats 1200000 in
theorem shrink_data_stable (entry : Entry L first pub state original)
    (room : levelStart L (first+i.val)+66 ≤ 2^w) (pitch : (pub 1-1).val < levelStart L (first+i.val)+36)
    (lo : 36 ≤ offset) (hi : offset+N ≤ 54)
    (frame : Agree (PublishedHeads.Outside (levelStart L (first+i.val)+offset) N) mem original) (j : Fin 14) :
    let rhs := BlockDataHeads.values B (F B) i (origin B i) (BlockProgram.arena B i.val 1)
      (BlockProgram.arena B i.val 2) (BlockProgram.arena B i.val 3) j
    rhs.eval pub state mem = rhs.eval pub state original := by
  have h := readInputs B entry room pitch lo hi frame
  obtain ⟨owner,ranks,ids,sorted,pref,ab,_,size⟩ := bundle_heads B i h
  obtain ⟨_,dense,role,_⟩ := selected_heads B i h
  obtain ⟨rows,inverse⟩ := slot_heads B i h
  have inter : same pub state mem original (BlockSlices.intervals i (BlockProgram.arena B i.val 2)) := by
    simp only [same,BlockSlices.intervals,slots,sites,eval_add,eval_mul,eval_lit,h.arena,h.vertex,h.deg,h.lane]
  have abHead : same pub state mem original ((ShrinkBundlePlan.abParams i.val (a i) (origin B i)) 4) := by
    change same pub state mem original ((ShrinkBundlePlan.abStart i.val (a i) (origin B i)).add
      (ShrinkBundlePlan.blockSize i.val (a i)))
    simp only [same,eval_add,ab,size]
  fin_cases j
  · exact h.next
  · exact inverse
  · exact inter
  · exact h.arena 1
  · exact owner
  · exact ranks
  · exact ids
  · exact dense
  · exact sorted
  · exact pref
  · exact ab
  · exact abHead
  · exact role
  · exact rows

end CompressorRecords.BlockHeadStability

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorHeaderOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Planner reads for the initial and substep header visits

The first-header formula reads the row count. Level offsets read the pitch.
Only the cursor planner loads additional words, namely its six scalar inputs
in the permanent first-level frame. These facts apply to each reference
memory at which the corresponding visit is prepared.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.HeaderOperands

open BurstRAM PhaseRecipe BlockPlanner BlockHeaderRun DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ} (D : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)

private theorem first (rows : D (pub 3).val) : BlockHeaderPlan.firstHeader.ReadsFrom D pub s m :=
  ⟨trivial,⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial,rows⟩⟩

private theorem atLevel (pitch : D (pub 1-1).val) (i : ℕ) : (LevelFields.atLevel i).ReadsFrom D pub s m :=
  ⟨trivial,trivial,⟨trivial,trivial⟩,pitch⟩

end CompressorRecords.HeaderOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWindowPrepared
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing script-window packets from their source operands

During online planning the recipe sees the same persistent data and
level stride as the physical source computation. Its block-header state
is determined by the actual calendar ordinal. Structural read footprints
therefore suffice to replay each operand formula and to obtain the typed
worker launch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule BlockPlanner DescriptorSpace SourceTransport PhaseRecipe
open scoped Fin.CommRing

theorem PhaseRecipe.Expr.eval_eq_of_reads {w : ℕ} {data : ℕ → Prop} {pub : Fin 5 → Word w} {s : Word w}
    {m m' : Memory w} (e : Expr) (reads : e.ReadsFrom data pub s m) (h : Agree data m m') :
    e.eval pub s m = e.eval pub s m' := by
  induction e with
  | lit | publicWord | state => rfl
  | load a ih =>
    change m (a.eval pub s m).val = m' (a.eval pub s m').val
    exact (h _ reads.2).trans (congrArg (fun i : Word w ↦ m' i.val) (ih reads.1))
  | binary op a b ih₁ ih₂ => exact congrArg₂ op.eval (ih₁ reads.1) (ih₂ reads.2)

namespace BlockPlanner.Window

variable {w : ℕ} {A : Script} {visits : List BlockPlanner.Visit} (W : Window A visits)
variable (L : Layout) (base : Word w)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0
local notation "gap" => Fin.val (Schedule.Ports.directory pt - 1)

open _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineFootprint (port_bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

private theorem calendar_agree (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base)
    (fit : H < 2^w) (ref m : Memory w) (j : Fin A.size) (suffix : Agree (H ≤ ·) ref m)
    (rows : ref (pt).rows.val = m (pt).rows.val) (pitch : ref gap = m gap) :
    Agree (operandRegion A L base) ref (Online.calendarMemory (d := A.size) pt m j) := by
  obtain ⟨hdir,_,ht,_⟩ := port_bounds A L base hg hb fit
  have hd : directoryBase L ≤ H := by
    change directoryBase L ≤ levelsBase L + 0*levelWords L
    dsimp only [levelsBase]; omega
  have hf : base.val + (11 + arity A.catalog) < 2^w := by
    rw [hb,hg]; exact (by dsimp only [directoryBase,plannerTag,frameBase] at hd; omega)
  have hv := field_addresses (arity A.catalog) base hf
  have gapval : gap = directoryBase L - 1 := by
    rw [Fin.val_sub_one_of_ne_zero]
    · rw [hdir]
    · intro h
      have h₀ : directoryBase L = 0 := hdir.symm.trans (h ▸ rfl)
      simp [directoryBase,plannerTag,frameBase] at h₀
  intro x hx
  rcases hx with rfl | rfl | h
  · have hne : (pt).rows.val ≠ (pt).tag.val := by rw [hv.2.2.1,hv.1]; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using rows
  · have hne : gap ≠ (pt).tag.val := by rw [gapval,ht]; dsimp only [directoryBase,plannerTag,frameBase]; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using pitch
  · have hne : x ≠ (pt).tag.val := by
      rw [ht]; dsimp only [directoryBase,plannerTag,frameBase] at hd; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using suffix x h

/-- The same packet is launched in every scheduler memory satisfying the
actual ordinal, row count, pitch and persistent-data invariants. -/
theorem prepared (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (i : Fin visits.length) (t : ℕ) (p : SourceWalk.Packet (SourceOnline.Visit A w) w)
    (ref : Memory w) (raw : Agree (H ≤ ·) ref p.input)
    (total : ref (pt).rows.val = (directoryRows L : Word w)) (pitch : ref gap = (levelWords L : Word w))
    (live : A.initial.length+t*A.block.length+(W.position i).val < directoryRows L)
    (ev : Evaluated W L base i t ref p.stage) :
    SourceOnline.Prepared A L base (A.initial.length+t*A.block.length+(W.position i).val) (directoryRows L) p := by
  intro m suffix ord rows _ stride
  have active : m (pt).ordinal.val < m (pt).rows.val := Fin.lt_def.mpr (ord ▸ rows ▸ live)
  have room := ord ▸ live
  have count : m (pt).rows.val = (directoryRows L : Word w) := by
    apply Fin.ext; rw [Fin.val_natCast,← rows,Nat.mod_eq_of_lt (m _).isLt]
  have phase := A.block_phase t (W.position i)
  have pc : p.stage.phase = (W.position i).natAdd A.initial.length := ev.index
  refine ⟨phase.1.trans (congrArg Fin.val pc.symm),?_⟩
  have hdir := (port_bounds A L base hg hb fit).1
  have dir : (pt).data 1 = (directoryBase L : Word w) := by
    change (pt).directory = _; apply Fin.ext; rw [Fin.val_natCast,← hdir,Nat.mod_eq_of_lt (pt).directory.isLt]
  have entry := LevelFields.eval_calendar_entry (Online.calendar A.plan) (pt).data m L dir
    (show (Online.calendar A.plan).rowPitch = L.shape.arity+3 from congrArg (·+3) hg) count stride
  have state : A.recipeState base m = (levelStart L (A.levelsPerBlock*t) : Word w) := by
    change LevelCalendar.header (Online.calendar A.plan) (pt).data m = _
    have ptr := entry.pointer
    change LevelCalendar.header (Online.calendar A.plan) (pt).data m =
      (levelStart L (A.levelsPerBlock*(Online.calendar A.plan).level (m (pt).ordinal.val).val) : Word w) at ptr
    rwa [ord,phase.2] at ptr
  have ag := calendar_agree L base hg hb fit ref m p.stage.phase
    (fun x h ↦ (raw x h).trans (suffix x h)) (total.trans count.symm) (pitch.trans stride.symm)
  have same (e : Expr) (r : e.ReadsFrom (operandRegion A L base) (pt).data (levelStart L (A.levelsPerBlock*t)) ref) :
      A.operand base m p.stage.phase e = e.eval (pt).data (levelStart L (A.levelsPerBlock*t)) ref := by
    unfold Script.operand
    rw [state]; exact (e.eval_eq_of_reads r ag).symm
  apply SourceOnline.launch_of_evaluation A base L hg hb fit m p.stage room active
  · exact (same _ ev.startReads).trans ev.start
  · exact (same _ ev.stopReads).trans ev.stop
  · intro j; exact (same _ (ev.paramReads j)).trans (ev.params j)

end BlockPlanner.Window
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Read footprints of the shrinking and refresh head formulas

The online recipe can read its pitch and the graph data suffix. The four
level scalars and six table pointers lie in that suffix, as does the
selected shrinking layout bit. Arithmetic on these operands makes no
additional external reads.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockHeadReads

open BurstRAM BurstRAM.PrivateRAM DescriptorSpace PhaseRecipe Schedule BlockPlanner Compression LevelFields
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {A : Script} {L : Layout} {base state : Word w} {m : Memory w} {first : ℕ}

local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "pub" => Schedule.Ports.data pt
local notation "D" => Window.operandRegion A L base
local notation "read" => Expr.ReadsFrom D pub state m
local notation "H" => levelStart L 0

private theorem add_reads {w : ℕ} (d : ℕ → Prop) (p : Fin 5 → Word w) (s : Word w) (mem : Memory w)
    (x y : Expr) : (x.add y).ReadsFrom d p s mem ↔ x.ReadsFrom d p s mem ∧ y.ReadsFrom d p s mem := Iff.rfl

private theorem mul_reads {w : ℕ} (d : ℕ → Prop) (p : Fin 5 → Word w) (s : Word w) (mem : Memory w)
    (x y : Expr) : (x.mul y).ReadsFrom d p s mem ↔ x.ReadsFrom d p s mem ∧ y.ReadsFrom d p s mem := Iff.rfl

private theorem lit_reads {w : ℕ} (d : ℕ → Prop) (p : Fin 5 → Word w) (s : Word w) (mem : Memory w) (n : ℕ) :
    (Expr.lit n).ReadsFrom d p s mem := trivial

/-- Level arithmetic reads the physical pitch cell allowed by the calendar. -/
theorem level (step : ℕ) : read (atLevel step) :=
  ⟨trivial,trivial,⟨trivial,trivial⟩,Or.inr (Or.inl rfl)⟩

theorem address (step off : ℕ) : read (LevelFields.address step off) := ⟨level step,trivial⟩

private theorem field {step : ℕ} (entry : Entry L first pub state m) (room : levelStart L (first+step)+66 ≤ 2^w)
    (j : ℕ) (small : j < 66) : read (scalar step j) := by
  refine ⟨address step j,Or.inr (Or.inr ?_)⟩
  rw [eval_address entry,Fin.val_natCast,Nat.mod_eq_of_lt ((Nat.add_lt_add_left small _).trans_le room)]
  exact (levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..)

private theorem inputs {step : ℕ} (entry : Entry L first pub state m) (room : levelStart L (first+step)+66 ≤ 2^w) :
    Inputs B step D pub state m :=
  ⟨field entry room 0 (by decide),field entry room 1 (by decide),field entry room 2 (by decide),
    field entry room 3 (by decide),fun j => field entry room (54+6+j.val) (by have := j.isLt; omega)⟩

variable (i : Fin S.steps)

local notation "st" => i.val
local notation "a" => ShrinkBlockInputs.a i
local notation "F" => BlockProgram.geometry B
local notation "o" => BlockProgram.arena B st 0
local notation "c" => ShrinkBlockInputs.selectedInputs B F i o

section Core

variable {d : ℕ → Prop} {p : Fin 5 → Word w}
local notation "reads" => Expr.ReadsFrom d p state m

private theorem bundle_heads (h : Inputs B st d p state m) :
    reads (ShrinkBundlePlan.owner st a o) ∧ reads (ShrinkBundlePlan.ranks st a o) ∧
    reads (ShrinkBundlePlan.ids st a o) ∧ reads (ShrinkBundlePlan.sorted st a o) ∧
    reads (ShrinkBundlePlan.prefixStart st a o) ∧ reads (ShrinkBundlePlan.abStart st a o) ∧
    reads (ShrinkBundlePlan.absoluteCD st a o) ∧ reads (ShrinkBundlePlan.blockSize st a) := by
  simp only [ShrinkBundlePlan.absoluteCD,ShrinkBundlePlan.prefixStart,ShrinkBundlePlan.abStart,
    ShrinkBundlePlan.totalStart,ShrinkBundlePlan.sorted,ShrinkBundlePlan.ranks,ShrinkBundlePlan.gathered,
    ShrinkBundlePlan.ids,ShrinkBundlePlan.counts,ShrinkBundlePlan.owner,ShrinkBundlePlan.preliminary,
    ShrinkBundlePlan.rectangle,ShrinkBundlePlan.bucketCount,ShrinkBundlePlan.blockSize,ShrinkBundlePlan.bundles,
    GreedyLevelPlan.greedyStop,GreedyLevelPlan.zeroAddress,GreedyLevelPlan.shiftBase,GreedyLevelPlan.offsetBase,
    recordsEnd,firstRecord,LevelFields.sites,LevelFields.slots,add_reads,mul_reads,lit_reads,h.arena,h.vertex,h.deg,h.lane,h.residual,and_self]

private theorem selected_heads (h : Inputs B st d p state m) :
    reads (c).termBase ∧ reads (ShrinkTermRecipe.dense a (ShrinkBundlePlan.termInputs st a o)) ∧
    reads (SelectedPlan.roleBase c) ∧ reads (SelectedPlan.layoutCell c) ∧ reads (c).newSites ∧ reads (c).motifs := by
  have hab := (bundle_heads B i h).2.2.2.2.2.1
  simp only [ShrinkBlockInputs.selectedInputs,ShrinkBlockInputs.newSites,SelectedPlan.roleBase,SelectedPlan.placementBase,
    SelectedPlan.layoutCell,SelectedPlan.scoreBase,ShrinkTermRecipe.term,ShrinkTermRecipe.dense,ShrinkTermRecipe.count,
    ShrinkTermRecipe.bundles,ShrinkBundlePlan.termInputs,LevelFields.sites,add_reads,mul_reads,lit_reads,
    h.vertex,h.deg,h.lane,h.residual,hab,and_self]

private theorem slot_heads (h : Inputs B st d p state m) :
    let z := SlotLevel.Recipe.counts (ShrinkBlockInputs.slotTemplate i)
      (ShrinkBlockInputs.slotInputs B F i o (BlockProgram.arena B st 3))
    reads z.rows ∧ reads z.inverse := by
  simp only [SlotLevel.Recipe.counts,ShrinkBlockInputs.slotInputs,ShrinkBlockInputs.newSites,
    add_reads,mul_reads,lit_reads,h.arena,h.vertex,h.residual,and_self]

end Core

theorem shrink_terms (entry : Entry L first pub state m) (room : levelStart L (first+st)+66 ≤ 2^w)
    (score : H ≤ ((SelectedPlan.layoutCell c).eval pub state m).val) (j : Fin 4) :
    read (BlockHeadStability.shrinkTerms B i j) := by
  have h := inputs B entry room
  obtain ⟨term,_,_,cell,_,_⟩ := selected_heads B i h
  fin_cases j
  · exact term
  · trivial
  · exact ⟨cell,Or.inr (Or.inr score)⟩
  · exact (bundle_heads B i h).2.2.2.2.2.2.1

theorem shrink_data (entry : Entry L first pub state m) (room : levelStart L (first+st)+66 ≤ 2^w) (j : Fin 14) :
    read (BlockDataHeads.values B F i o (BlockProgram.arena B st 1) (BlockProgram.arena B st 2)
      (BlockProgram.arena B st 3) j) := by
  have h := inputs B entry room
  obtain ⟨owner,ranks,ids,sorted,pref,ab,_,size⟩ := bundle_heads B i h
  obtain ⟨_,dense,role,_,_,_⟩ := selected_heads B i h
  obtain ⟨rows,inverse⟩ := slot_heads B i h
  fin_cases j
  · exact level (st+1)
  · exact inverse
  · exact ⟨h.arena 2,⟨trivial,⟨⟨h.vertex,h.lane⟩,h.deg⟩⟩,trivial⟩
  · exact h.arena 1
  · exact owner
  · exact ranks
  · exact ids
  · exact dense
  · exact sorted
  · exact pref
  · exact ab
  · exact ⟨ab,size⟩
  · exact role
  · exact rows

end CompressorRecords.BlockHeadReads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceScanned
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Using ordinal scan certificates in online source packets

An ordinal trace gives the scheduler's strict cursor test until the exclusive
stop and its closed test at the stop. Each source scan's access intervals are
included in the persistent level region. A single instruction cap can account
for every finite recipe and the frame overhead of every worker in the script.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM SourceTransport BlockPlanner DescriptorSpace Schedule
open scoped Fin.CommRing

namespace SourceOnline

variable {w : ℕ} {A : Script} {L : Layout} {cap first N : ℕ}
variable {p : SourceWalk.Packet (SourceOnline.Visit A w) w}
local notation "dispatch" => Online.N A.size A.size

theorem scanCap_clocks (maxFuel : ℕ) (hp : p.stage.fuel ≤ maxFuel) (hc : scanCap A maxFuel ≤ cap) :
    (A.plan.recipes p.stage.phase).2.code.length+1+2*dispatch+5 ≤ cap ∧
    p.stage.fuel+3+4*((A.catalog p.stage.phase).params+1)+2*dispatch+5 ≤ cap := by
  have hr := Finset.le_sup (f := fun i ↦ (A.plan.recipes i).2.code.length+1+2*dispatch+5)
    (Finset.mem_univ p.stage.phase)
  have ar := params_le_arity A.catalog p.stage.phase
  exact ⟨hr.trans ((le_max_left _ _).trans hc),
    (show p.stage.fuel+3+4*((A.catalog p.stage.phase).params+1)+2*dispatch+5 ≤
      maxFuel+3+4*(Schedule.arity A.catalog+1)+2*dispatch+5 by omega).trans ((le_max_right _ _).trans hc)⟩

end SourceOnline
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWindowPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checked chronological packets of an installed block window

Each stage runs with its own actual input memory. Source writes lie above
the controller words, so the row count and pitch stay valid throughout the
window. The native online launcher reads the same operands at the stage's
actual repeated-block ordinal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner.Window

open BurstRAM Schedule DescriptorSpace PhaseRecipe SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {A : Script} {visits : List BlockPlanner.Visit} (W : Window A visits)
variable (L : Layout) (base : Word w) (t : ℕ)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "pub" => Schedule.Ports.data pt
local notation "st" => (levelStart L (A.levelsPerBlock*t) : Word w)
local notation "D" => operandRegion A L base
local notation "H" => levelStart L 0
local notation "gap" => Fin.val (Schedule.Ports.directory pt - 1)
local notation "Pkt" => SourceWalk.Packet (SourceOnline.Visit A w) w

theorem indices_map : (indices W).map A.visit = visits := by
  rw [indices,List.map_ofFn,show A.visit ∘ W.index = visits.get from funext W.visit]
  exact List.ofFn_get _

theorem ordinal_index (j : Fin visits.length) : ordinal (A:=A) t (W.index j) =
    A.initial.length+t*A.block.length+(W.position j).val := by
  simp only [ordinal,index,Fin.val_natAdd,Nat.add_sub_cancel_left]

private theorem attached (hg : arity A.catalog = L.shape.arity) (hb : base.val=L.base) (fit : H < 2^w)
    (j : Fin visits.length) (fuel : ℕ) (bits : List (List Bool)) (raw : Memory w) (rs : List (Report w))
    (rows : raw (pt).rows.val = (directoryRows L : Word w)) (stride : raw gap = (levelWords L : Word w))
    (live : ordinal (A:=A) t (W.index j) < directoryRows L)
    (supp : HeaderOperands.Supported D pub st raw (A.visit (W.index j))) :
    let p : Pkt := ⟨HeaderPacket.attach A (W.index j) pub st raw fuel bits,raw,rs⟩
    SourceOnline.Prepared A L base (ordinal (A:=A) t p.stage.phase) (directoryRows L) p := by
  intro p
  rw [show p.stage.phase = W.index j from rfl,W.ordinal_index]
  apply W.prepared L base hg hb fit j t p raw (fun _ _ => rfl) rows stride ((W.ordinal_index t j) ▸ live)
  exact ⟨rfl,rfl,rfl,fun _ => rfl,supp.initial,supp.stop,supp.params⟩

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

/-- Attach native reports to the global catalog, preserving their exact
chronology and proving the launch condition in every matching live memory. -/
theorem packets (hg : arity A.catalog = L.shape.arity) (hb : base.val=L.base) (fit : H < 2^w)
    (cap bound : ℕ) (m : Memory w) (rs : List (Report w))
    (walk : SourceWalk (Raw (A:=A) L base t bound) visits m rs)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (stride : m gap = (levelWords L : Word w))
    (live : ∀ j : Fin visits.length, ordinal (A:=A) t (W.index j) < directoryRows L)
    (rc : ∀ j ∈ W.indices, (A.plan.recipes j).2.code.length+1+2*Online.N A.size A.size+5 ≤ cap)
    (dc : ∀ j ∈ W.indices, bound+3+4*((A.catalog j).params+1)+2*Online.N A.size A.size+5 ≤ cap) :
    ∃ ps : List Pkt, SourceWalk.Chronological SourceOnline.Visit.Runs m ps ∧
      ps.map (fun p => p.stage.phase)=W.indices ∧ ps.flatMap SourceWalk.Packet.reports=rs ∧
      ∀ p ∈ ps, SourceOnline.Checked A L cap p ∧
        SourceOnline.Prepared A L base (ordinal (A:=A) t p.stage.phase) (directoryRows L) p := by
  have bounds := lowCells (A:=A) L base hg hb fit
  have loop (js : List (Fin A.size)) (inside : ∀ j ∈ js, j ∈ W.indices) (mem : Memory w) (logs : List (Report w))
      (raw : SourceWalk (Raw (A:=A) L base t bound) (js.map A.visit) mem logs)
      (nr : mem (pt).rows.val=(directoryRows L : Word w)) (np : mem gap=(levelWords L : Word w)) :
      ∃ ps : List Pkt, SourceWalk.Chronological SourceOnline.Visit.Runs mem ps ∧
        ps.map (fun p => p.stage.phase)=js ∧ ps.flatMap SourceWalk.Packet.reports=logs ∧
        ∀ p ∈ ps, SourceOnline.Checked A L cap p ∧
          SourceOnline.Prepared A L base (ordinal (A:=A) t p.stage.phase) (directoryRows L) p := by
    induction js generalizing mem logs with
    | nil => cases raw; exact ⟨[],trivial,rfl,rfl,by simp⟩
    | cons j js ih =>
      cases raw with
      | @next _ _ _ head tail current rest =>
        obtain ⟨fuel,bits,hfuel,run,supp⟩ := current
        have hj := inside j List.mem_cons_self
        obtain ⟨k,hk⟩ := List.mem_ofFn.mp hj
        let p : Pkt := ⟨HeaderPacket.attach A j pub st mem fuel bits,mem,head⟩
        have next (x : ℕ) (hx : x < H) : p.output x = mem x := after_outside _ run.write (Nat.not_le_of_lt hx)
        obtain ⟨ps,hchron,hphase,hreports,hall⟩ := ih (fun j h => inside j (List.mem_cons_of_mem _ h))
          p.output tail rest ((next _ bounds.1).trans nr) ((next _ bounds.2).trans np)
        refine ⟨p::ps,⟨rfl,HeaderPacket.attach_runs A j rfl run,hchron⟩,congrArg (j::·) hphase,
          congrArg (head++·) hreports,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · refine ⟨HeaderPacket.attach_checked A j rfl run cap (rc j hj) (by have := dc j hj; omega),?_⟩
          subst j
          exact attached W L base t hg hb fit k fuel bits mem head nr np (live k) supp
        · exact hall q hq
  exact loop W.indices (fun _ h => h) m rs ((W.indices_map).symm ▸ walk) rows stride

/-- Package the proved launches at consecutive ordinals for appending this
window to preceding and succeeding source groups. -/
theorem group (hg : arity A.catalog = L.shape.arity) (hb : base.val=L.base) (fit : H < 2^w)
    (cap bound : ℕ) (m : Memory w) (rs : List (Report w))
    (walk : SourceWalk (Raw (A:=A) L base t bound) visits m rs)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (stride : m gap = (levelWords L : Word w))
    (live : ∀ j : Fin visits.length, ordinal (A:=A) t (W.index j) < directoryRows L)
    (rc : ∀ j ∈ W.indices, (A.plan.recipes j).2.code.length+1+2*Online.N A.size A.size+5 ≤ cap)
    (dc : ∀ j ∈ W.indices, bound+3+4*((A.catalog j).params+1)+2*Online.N A.size A.size+5 ≤ cap) :
    ∃ ps : List Pkt, SourceOnline.Group A L base cap (A.initial.length+t*A.block.length+W.before.length)
      (directoryRows L) m ps ∧ ps.map (fun p => p.stage.phase)=W.indices ∧
      ps.flatMap SourceWalk.Packet.reports=rs := by
  obtain ⟨ps,chron,labels,reports,checked⟩ := W.packets L base t hg hb fit cap bound m rs walk rows stride live rc dc
  refine ⟨ps,⟨chron,fun p hp => (checked p hp).1,?_⟩,labels,reports⟩
  intro j
  have len : ps.length=visits.length := by simpa only [indices,List.length_map,List.length_ofFn] using congrArg List.length labels
  let i : Fin visits.length := j.cast len
  have phase : ps[j.val].stage.phase=W.index i := by
    have h := List.getElem_of_eq (i:=j.val) labels (by simpa only [List.length_map] using j.isLt)
    simp only [indices,List.getElem_map,List.getElem_ofFn] at h
    exact h.trans (congrArg W.index (Fin.ext rfl))
  have eqn : ordinal (A:=A) t ps[j.val].stage.phase = A.initial.length+t*A.block.length+W.before.length+j.val := by
    rw [phase,W.ordinal_index]
    simp only [Window.position,i,Fin.val_cast,Nat.add_assoc]
  exact eqn ▸ (checked _ (List.getElem_mem ..)).2

end CompressorRecords.BlockPlanner.Window

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPublishedHeadWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing consecutive header writes at their block ordinals

The emitted source reports determine both the frame at every intermediate
visit and the physical branch tapes. The global fixed catalog supplies a
uniform clock for the six-instruction publishers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe SourceTransport Schedule
open scoped Fin.CommRing


variable {w N : ℕ}

private theorem reports_write (base : ℕ) (pub : Fin 5 → Word w) (st : Word w) (m : Memory w)
    (rhs : Fin N → Expr) (fit : base+N ≤ 2^w) :
    Writes (fun a ↦ ¬ Outside base N a) (eventLog (fieldReports base pub st m rhs)) := by
  intro a v hav
  obtain ⟨r,hr,hev⟩ := List.mem_flatMap.mp hav
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  have address : ((base+j.val : ℕ) : Word w).val = base+j.val := Nat.mod_eq_of_lt (by have := j.isLt; omega)
  simp only [report,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,false_or,or_self] at hev
  rw [(Event.write.inj hev).1,address]
  unfold Outside
  have := j.isLt
  omega

/-- Strengthen each actual visit along a chronological walk. The common
frame is propagated using the write footprint of the complete report list. -/
private theorem framedWalk {J : Type*} {run more : J → Memory w → List (Report w) → Prop}
    {js : List J} {m original : Memory w} {rs : List (Report w)} {keep : ℕ → Prop}
    (walk : SourceWalk run js m rs) (write : Writes (fun a ↦ ¬ keep a) (eventLog rs))
    (frame : Agree keep m original)
    (lift : ∀ j ∈ js, ∀ mem log, Agree keep mem original → run j mem log → more j mem log) :
    SourceWalk more js m rs := by
  induction walk with
  | done => exact .done _
  | @next j js mem head tail step _ ih =>
    have wr (a v) (h : Event.write a v ∈ eventLog head ++ eventLog tail) : ¬ keep a.val :=
      write a v (by simpa only [eventLog,List.flatMap_append] using h)
    refine .next (lift j (List.mem_cons_self ..) mem head frame step) (ih ?_ ?_ ?_)
    · exact fun a v h ↦ wr a v (List.mem_append_right _ h)
    · intro a ha
      exact (after_outside (data := fun a ↦ ¬ keep a) mem (fun x y h ↦ wr x y (List.mem_append_left _ h)) (not_not_intro ha)).trans (frame a ha)
    · exact fun q h ↦ lift q (List.mem_cons_of_mem j h)

theorem chronological_tapes {A : Script} (m : Memory w)
    (ps : List (SourceWalk.Packet (SourceOnline.Visit A w) w)) (chron : SourceWalk.Chronological SourceOnline.Visit.Runs m ps) :
    ps.flatMap (fun p ↦ p.stage.choices) = branchPaths (ps.flatMap SourceWalk.Packet.reports) := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨rfl,run,tail⟩ := chron
    rw [List.flatMap_cons,List.flatMap_cons,branchPaths,List.map_append,ih _ tail]
    exact congrArg (· ++ _) ((runSegment_iff ..).mp run).2.2.symm

variable {k : Type*} [_root_.Field k] {S : Compression.BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t step offset : ℕ) (rhs : Fin N → Expr)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock prog * t
local notation "st" => (levelStart L (first) : Word w)
local notation "head" => levelStart L (first+step)
local notation "D" => Window.operandRegion prog L base
local notation "stages" => fieldVisits step offset rhs

theorem level_room (ltBlock : t < blocks) (substep : step ≤ S.steps) (fit : endAddress L < 2^w) :
    head+66 ≤ 2^w := by
  have idx : first+step < (L).levels := by
    have hb := Nat.mul_le_mul_left (S.steps+1) ltBlock
    change (S.steps+1)*t+step < 1+(S.steps+1)*blocks
    rw [Nat.mul_succ] at hb
    omega
  have h := DescriptorSpace.level_room L fit ⟨first+step,idx⟩
  change levelStart L (first+step+1) < 2^w at h
  have nh : levelHeaderWords L = 66 := rfl
  simp only [levelStart,Nat.succ_mul,levelWords,nh] at *
  omega

theorem windowLive {visits : List Visit} (W : Window prog visits) (ltBlock : t < blocks) (j : Fin visits.length) :
    Window.ordinal (A:=prog) t (W.index j) < directoryRows L := by
  rw [W.ordinal_index,BlockProgram.directory_rows,(prog).calendar_total]
  have hp := (W.position j).isLt
  have hb := Nat.mul_le_mul_right (prog).block.length ltBlock
  rw [Nat.succ_mul] at hb
  omega

/-- Install one of the actual publication groups. Each source load has a
specified read address, and preceding writes in the group preserve it. -/
theorem install (W : Window prog stages) (cap : ℕ) (m : Memory w) (ltBlock : t < blocks)
    (fit : endAddress L < 2^w) (substep : step ≤ S.steps) (high : offset+N ≤ 54)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (pitch : m (pub 1-1).val = (levelWords L : Word w))
    (clock : SourceOnline.scanCap prog 7 ≤ cap)
    (stable : ∀ mem, Agree (Outside (head+offset) N) mem m → ∀ j,
      (rhs j).eval pub st mem = (rhs j).eval pub st m)
    (support : ∀ mem, Agree (Outside (head+offset) N) mem m → ∀ j,
      (rhs j).ReadsFrom D pub st mem) : Installed B base positions blocks t step offset rhs W cap m := by
  have room := level_room B base positions blocks t step ltBlock substep fit
  have fits : levelStart L 0 < 2^w := (levelStart_mono L (Nat.zero_le _)).trans_lt fit
  have controls := Window.lowCells (A:=prog) L base rfl rfl fits
  have pp : Outside (head+offset) N (pub 1-1).val := .inl (controls.2.trans_le
    ((levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..)))
  have extent : head+offset+N ≤ 2^w := by omega
  have entry : LevelFields.Entry L (first) pub st m := ⟨rfl,pitch⟩
  have published := run_fields L (first) step offset pub st m rhs entry (by omega) extent pp stable
  refine ⟨published,?_⟩
  let reports := fieldReports (head+offset) pub st m rhs
  have raw : SourceWalk (Window.Raw (A:=prog) L base t 7) stages m reports := by
    apply framedWalk published.walk (reports_write _ pub st m rhs extent) (fun _ _ ↦ rfl)
    intro v hv mem log frame run
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    refine ⟨7,[[]],le_rfl,run,⟨trivial,trivial,?_⟩⟩
    intro l
    fin_cases l
    · exact ⟨⟨trivial,trivial,⟨trivial,trivial⟩,Or.inr (.inl rfl)⟩,trivial⟩
    · exact support mem frame j
  have bounds (j : Fin (prog).size) :
      ((prog).plan.recipes j).2.code.length+1+2*Online.N (prog).size (prog).size+5 ≤ cap ∧
      7+3+4*(((prog).catalog j).params+1)+2*Online.N (prog).size (prog).size+5 ≤ cap := by
    let p : SourceOnline.Visit prog w := HeaderPacket.attach prog j pub st m 7 [[]]
    exact SourceOnline.scanCap_clocks (p := ⟨p,m,[]⟩) 7 (by rfl) clock
  obtain ⟨ps,hp,ph,rs⟩ := W.group L base t rfl rfl fits cap 7 m reports raw rows pitch
    (windowLive B base positions blocks t W ltBlock) (fun j _ ↦ (bounds j).1) (fun j _ ↦ (bounds j).2)
  refine ⟨ps,hp,ph,rs,?_⟩
  rw [chronological_tapes m ps hp.chronological,rs]
  change branchPaths (List.ofFn _) = _
  rw [branchPaths,List.map_ofFn]
  change List.ofFn (fun _ : Fin N ↦ ([] : List Bool)) = _
  simp

end CompressorRecords.PublishedHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four DFS publication windows of a compression block

A shrinking block publishes four term operands and fourteen addresses.
The refresh publishes four term operands and the next level address.
Every group runs at its occurrence in the global online script.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace PhaseRecipe BlockPlanner Schedule SourceTransport Compression
open scoped Fin.CommRing

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t cap : ℕ) (m : Memory w)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock prog * t
local notation "st" => (levelStart L (first) : Word w)

variable {B base positions blocks t cap m}

private theorem Ready.pitch_before (h : Ready B base positions blocks t cap m) (step : ℕ) :
    (pub 1-1).val < levelStart L (first+step)+36 := by
  have fit := (levelStart_mono L (Nat.zero_le _)).trans_lt h.room
  have controls := Window.lowCells (A:=prog) L base rfl rfl fit
  exact controls.2.trans_le ((levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..))

private theorem Ready.entry (h : Ready B base positions blocks t cap m) :
    LevelFields.Entry L (first) pub st m := ⟨rfl,h.pitch⟩

private theorem Ready.framedEntry (h : Ready B base positions blocks t cap m) {mem : Memory w}
    {step offset n : ℕ} (lo : 36 ≤ offset)
    (frame : Agree (Outside (levelStart L (first+step)+offset) n) mem m) :
    LevelFields.Entry L (first) pub st mem :=
  ⟨rfl,(frame _ (.inl ((h.pitch_before step).trans_le (Nat.add_le_add_left lo _)))).trans h.pitch⟩

variable (B) (i : Fin S.steps)

/-- The term group uses the bit in the selected layout's score table. -/
theorem shrink_terms_window (h : Ready B base positions blocks t cap m)
    (score : levelStart L (first+i.val)+54 ≤ ((SelectedPlan.layoutCell (chosen B i)).eval pub st m).val) :
    Installed B base positions blocks t i.val 36 (BlockHeadStability.shrinkTerms B i) (BlockGroups.shrink B i 10) cap m := by
  have room := level_room B base positions blocks t i.val h.block i.isLt.le h.room
  have pitch := h.pitch_before i.val
  apply install _ _ _ _ _ _ _ _ _ _ _ h.block h.room i.isLt.le (by decide) h.rows h.pitch h.clock
  · exact fun _ frame j ↦ BlockHeadStability.shrink_term_stable B i h.entry room pitch le_rfl (by decide) score frame j
  · intro mem frame j
    apply BlockHeadReads.shrink_terms B i (h.framedEntry le_rfl frame) room _ j
    rw [BlockHeadStability.shrink_layoutCell_stable B i h.entry room pitch le_rfl (by decide) frame]
    exact ((levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..)).trans score

theorem shrink_data_window (h : Ready B base positions blocks t cap m) :
    Installed B base positions blocks t i.val 40 (dataValues B i) (BlockGroups.shrink B i 11) cap m := by
  have room := level_room B base positions blocks t i.val h.block i.isLt.le h.room
  apply install _ _ _ _ _ _ _ _ _ _ _ h.block h.room i.isLt.le (by decide) h.rows h.pitch h.clock
  · exact fun _ frame j ↦ BlockHeadStability.shrink_data_stable B i h.entry room (h.pitch_before i.val) (by decide) (by decide) frame j
  · exact fun _ frame j ↦ BlockHeadReads.shrink_data B i (h.framedEntry (by decide) frame) room j

variable {B}

theorem Ready.after_publication {N step offset : ℕ} {rhs : Fin N → Expr} {W : Window prog (fieldVisits step offset rhs)}
    (h : Ready B base positions blocks t cap m) (group : Installed B base positions blocks t step offset rhs W cap m) :
    Ready B base positions blocks t cap (image pub st m (levelStart L (first+step)+offset) rhs) := by
  have fit := (levelStart_mono L (Nat.zero_le _)).trans_lt h.room
  have controls := Window.lowCells (A:=prog) L base rfl rfl fit
  have bound : levelStart L 0 ≤ levelStart L (first+step)+offset :=
    (levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..)
  exact ⟨h.block,h.room,(group.source.outside _ (.inl (controls.1.trans_le bound))).trans h.rows,
    (group.source.outside _ (.inl (controls.2.trans_le bound))).trans h.pitch,h.clock⟩

end CompressorRecords.PublishedHeads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Score operands in the actual shrinking block header -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open BurstRAM Compression BlockPlanner ShrinkBlockInputs DescriptorSpace PhaseRecipe
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "term" => ShrinkInput.termHead (w := w) X start

theorem start_le_term (room : ShrinkInput.termEnd X start 10 < 2^w) : start ≤ (term).val := by
  let M := ShrinkTermRecipe.M X
  have earlier : start ≤ ShrinkInput.widthBase X start := by
    have greedy := GreedyArena.greedyStop_eq start (Fintype.card X.Base) (a i)
    change start ≤ (((((ShrinkInput.placementBase X start+_)+_)+_)+_)+_)+_
    change ShrinkInput.placementBase X start = start+_+_ at greedy
    omega
  change ShrinkInput.widthBase X start+_+_+2*M+M*10 < 2^w at room
  change start ≤ (ShrinkInput.widthBase X start+_+_+2*M)%(2^w)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPublishedScoreRoom
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The shrinking layout bit lies beyond the published heads

The term planner starts in the old level's first scratch table. The selected
layout bit follows the motif term rows in that table. Its numerical address
therefore lies above the scalar cells at offsets 36 through 53.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PublishedScoreRoom

open BurstRAM Compression DescriptorSpace ShrinkBlockInputs
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w)
variable {pub : Fin 5 → Word w} {st : Word w} {mem : Memory w} {first : ℕ}

local notation "chosen" => selectedInputs B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0)

/-- Reading the typed old header identifies the actual term base and row count. -/
theorem of_header (start : ℕ) {L : Layout}
    (header : ShrinkHeaderReads.Header i X T start L first mem)
    (entry : LevelFields.Entry L first pub st mem)
    (afterHeader : levelStart L (first+i.val)+54 ≤ start)
    (termRoom : ShrinkInput.termEnd X start 10 < 2^w)
    (selectedFit : SelectedArena.Fits X (ShrinkInput.termHead X start) (10 : Word w)) :
    levelStart L (first+i.val)+54 ≤ ((SelectedPlan.layoutCell chosen).eval pub st mem).val := by
  let term := ShrinkInput.termHead (w := w) X start
  obtain ⟨hn,ht⟩ := ScorePackets.term_values B i X T start pub st mem (header.reads B entry) termRoom
  have word : (term.val : Word w) = term := Fin.ext (Nat.mod_eq_of_lt term.isLt)
  have stride : (10 : Word w).val = 10 := by
    change (10 : ℕ) % 2^w = 10
    exact Nat.mod_eq_of_lt (by have := header.room; omega)
  have below : term.val+SelectedArena.motifs X*10+2 < 2^w := by
    change term.val+SelectedArena.motifs X*(10 : Word w).val+3+4*SelectedArena.positions X+
      4*DemandRAM.absoluteCount X < 2^w at selectedFit
    rw [stride] at selectedFit
    omega
  exact BlockHeadStability.layoutCell_after B i (levelStart L (first+i.val)) term.val (SelectedArena.motifs X)
    (ht.trans word.symm) hn (afterHeader.trans (ScorePackets.start_le_term i X start termRoom)) below

variable (base positions blocks : ℕ)

local notation "L" => BlockProgram.layout B base positions blocks
local notation "idx" => first+i.val
local notation "start" => tableBase L idx (0 : Fin 6)

/-- The compiled table allocation supplies all address bounds, including the
room needed for the ten-word motif rows and the selected-layout score. -/
theorem allocated (header : ShrinkHeaderReads.Header i X T start L first mem)
    (entry : LevelFields.Entry L first pub st mem) (levelValid : idx < (L).levels)
    (sites : X.positions ≤ positions) (totalRoom : endAddress L < 2^w) :
    levelStart L idx+54 ≤ ((SelectedPlan.layoutCell chosen).eval pub st mem).val := by
  let amount := X.positions*ShrinkLevelSpace.tableFactor S
  have degree : 2^S.degreeExponent i.castSucc ≤ slotDegree S :=
    (Finset.le_sup (f := fun j : Fin (S.steps+1) => 2^S.degreeExponent j) (Finset.mem_univ _)).trans
      (le_max_right ..)
  have factors : ShrinkLevelSpace.tableFactor S ≤ slotDegree S*BlockProgram.fieldCount B := by
    have h : ShrinkLevelSpace.tableFactor S ≤ BlockProgram.fieldCount B :=
      (le_max_left ..).trans (Nat.le_add_right ..)
    exact h.trans (Nat.le_mul_of_pos_left _ ((Nat.two_pow_pos _).trans_le degree))
  have capacity : amount ≤ tableWords L := by
    change _ ≤ positions*slotDegree S*BlockProgram.fieldCount B
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul sites factors
  have fits := tableStop_lt L ⟨idx,levelValid⟩ (0 : Fin 6) capacity totalRoom
  have ends := ShrinkLevelSpace.packed_ends S i X start 0 0 0 w
  have termRoom := ends.2.1.trans_lt fits
  have retained : SelectedFinish.stop X (ShrinkInput.termHead (w := w) X start) (10 : Word w) < 2^w :=
    ends.2.2.1.trans_lt fits
  have selectedFit : SelectedArena.Fits X (ShrinkInput.termHead X start) (10 : Word w) :=
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..) : SelectedArena.endAddr X _ _ ≤
      SelectedFinish.stop X (ShrinkInput.termHead X start) (10 : Word w)).trans_lt retained
  have afterHeader : levelStart L idx+54 ≤ start := by
    change levelStart L idx+54 ≤ levelStart L idx+66+6*slotCapacity L+0*tableWords L
    omega
  exact of_header B i X T start header entry afterHeader termRoom selectedFit

end CompressorRecords.PublishedScoreRoom

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadSequence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Chronological DFS head publications on the allocated graph levels

The second publication starts from the first group's actual output. The
joined source group records every global ordinal and every emitted report.
For shrinking levels the original graph header and table capacity locate
the selected-layout bit beyond the published scalar fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe Schedule Compression
open scoped Fin.CommRing

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t step cap : ℕ) (m : Memory w)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock prog * t
local notation "st" => (levelStart L (first) : Word w)
local notation "here" => levelStart L (first+step)

variable {N : ℕ} (terms : Fin 4 → Expr) (heads : Fin N → Expr)
    (W : Window (BlockProgram.script B) (fieldVisits step 36 terms))
    (V : Window (BlockProgram.script B) (fieldVisits step 40 heads))
local notation "mid" => image pub st m (here+36) terms

variable {B base positions blocks t step cap m terms heads W V}

theorem Pair.online (pair : Pair B base positions blocks t step cap m terms heads W V) :
    ∃ ps : List (SourceOnline.Packet prog w),
      SourceOnline.Group prog L base cap ((prog).initial.length+t*(prog).block.length+W.before.length)
        (directoryRows L) m ps ∧
      ps.map (fun p ↦ p.stage.phase) = W.indices++V.indices ∧
      ps.flatMap SourceWalk.Packet.reports = fieldReports (here+36) pub st m terms ++ fieldReports (here+40) pub st mid heads ∧
      ps.flatMap (fun p ↦ p.stage.choices) = List.replicate (4+N) [] := by
  obtain ⟨ps,p,pp,pr,pb⟩ := pair.termGroup.online
  obtain ⟨qs,q,qp,qr,qb⟩ := pair.dataGroup.online
  have len : ps.length = 4 := by
    simpa only [Window.indices,List.length_map,List.length_ofFn,fieldVisits] using congrArg List.length pp
  have same : SourceOnline.post m ps = mid := by rw [SourceOnline.post,pr]; rfl
  have next : (prog).initial.length+t*(prog).block.length+W.before.length+ps.length =
      (prog).initial.length+t*(prog).block.length+V.before.length := by rw [pair.consecutive,len,Nat.add_assoc]
  refine ⟨ps++qs,p.append (by rw [same,next]; exact q),?_,?_,?_⟩
  · simp only [List.map_append,pp,qp]
  · simp only [List.flatMap_append,pr,qr]
  · simp only [List.flatMap_append,pb,qb,List.replicate_add]

theorem pair_charge (ports : Fin 5 → Word w) (state : Word w) (m : Memory w) (start : ℕ)
    (terms : Fin 4 → Expr) (heads : Fin N → Expr) :
    let nextMem := image ports state m (start+36) terms
    RAMBuckets.cost Report.probes (fieldReports (start+36) ports state m terms ++ fieldReports (start+40) ports state nextMem heads) =
      2*(4+N) := by
  intro nextMem
  have charge {n : ℕ} (head : ℕ) (input : Memory w) (rhs : Fin n → Expr) :
      RAMBuckets.cost Report.probes (fieldReports head ports state input rhs) = 2*n := packet_cost ports state input head rhs
  rw [RAMBuckets.cost_append,charge,charge,Nat.mul_add]

private theorem offset_length {α : Type*} (ls : List (List α)) (j : ℕ) (hj : j < ls.length) :
    (ls.take (j+1)).flatten.length = (ls.take j).flatten.length + ls[j].length := by
  rw [List.take_succ_eq_append_getElem hj,List.flatten_append,List.length_append,List.flatten_cons,
    List.flatten_nil,List.append_nil]

variable (B) (i : Fin S.steps)

/-- All eighteen shrinking publications on the live table-zero allocation. -/
theorem shrink_pair (h : Ready B base positions blocks t cap m) {g : ℕ}
    (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g)) (T : IncidenceDirectory w)
    (header : ShrinkHeaderReads.Header i X T (tableBase L (first+i.val) (0 : Fin 6)) L (first) m)
    (sites : X.positions ≤ positions) :
    Pair B base positions blocks t i.val cap m (BlockHeadStability.shrinkTerms B i) (dataValues B i)
      (BlockGroups.shrink B i 10) (BlockGroups.shrink B i 11) := by
  have level : first+i.val < (L).levels := by
    have hb := Nat.mul_le_mul_left (S.steps+1) h.block
    change (S.steps+1)*t+i.val < 1+(S.steps+1)*blocks
    rw [Nat.mul_succ] at hb
    have := i.isLt
    omega
  have score := PublishedScoreRoom.allocated B i X T base.val positions blocks header
    (show LevelFields.Entry L (first) pub st m from ⟨rfl,h.pitch⟩) level sites h.room
  have term := shrink_terms_window B i h score
  refine ⟨term,shrink_data_window B i (h.after_publication term),?_⟩
  rw [BlockGroups.shrink_offset,BlockGroups.shrink_offset]
  have lens := offset_length (BlockGroups.parts B i) 10 (by rw [BlockGroups.parts_length]; decide)
  have four : ((BlockGroups.parts B i)[10]'(by rw [BlockGroups.parts_length]; decide)).length = 4 :=
    BlockProgram.termPointers_length ..
  change _+((BlockGroups.parts B i).take 11).flatten.length = _+((BlockGroups.parts B i).take 10).flatten.length+4
  rw [lens,four,Nat.add_assoc]

end CompressorRecords.PublishedHeads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadataOperandReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Planner reads for the three DFS metadata rows

The two successor-header writes use the runtime pitch. The current-header
publisher reads the input length at offset 29 of level zero and derives the
substep-specific placement and child-directory heads from the active header.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockMetadata

open BurstRAM Compression BlockPlanner DescriptorSpace PhaseRecipe LevelFields Schedule
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.HeaderOperands (first)
open _root_.OAI.Computability.VPVNP.CompressorRecords.HeaderOperands (atLevel)

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t : ℕ)
local notation "A" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog A)) base
local notation "pub" => Schedule.Ports.data pt
local notation "firstLevel" => Script.levelsPerBlock A * t
local notation "st" => (levelStart L firstLevel : Word w)
local notation "D" => Window.operandRegion A L base
local notation "F" => BlockProgram.geometry B

private theorem scalar_reads (step : ℕ) (m : Memory w) (ht : t < blocks) (hs : step ≤ S.steps)
    (fit : endAddress L < 2^w) (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (n : ℕ) (hn : n < 66) : (scalar step n).ReadsFrom D pub st m := by
  have room := PublishedHeads.level_room B base positions blocks t step ht hs fit
  have entry : Entry L firstLevel pub st m := ⟨rfl,pitch⟩
  have inside : levelStart L 0 ≤ levelStart L (firstLevel+step)+n :=
    (levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..)
  exact GreedyVisit.scalar_support D L firstLevel step n entry (.inr (.inl rfl))
    (.inr (.inr inside)) ((Nat.add_lt_add_left hn _).trans_le room)

private theorem length_reads (m : Memory w) (ht : t < blocks) (fit : endAddress L < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) : lengthWord.ReadsFrom D pub st m := by
  have hf : BlockHeaderPlan.firstHeader.eval pub st m = (levelStart L 0 : Word w) :=
    BlockHeaderPlan.firstHeader_eval L base m st (Fin.ofNat_val_eq_self base).symm rows
  have room := PublishedHeads.level_room B base positions blocks 0 0 (by omega) (Nat.zero_le _) fit
  simp only [Nat.mul_zero,Nat.add_zero] at room
  refine ⟨⟨first D pub st m (.inl rfl),trivial⟩,?_⟩
  change D (BlockHeaderPlan.firstHeader.eval pub st m + (29 : Word w)).val
  rw [hf,← show ((levelStart L 0 + 29 : ℕ) : Word w) = (levelStart L 0 : Word w)+29 by simp,
    Fin.val_natCast,Nat.mod_eq_of_lt (by omega : levelStart L 0+29 < 2^w)]
  exact .inr (.inr (Nat.le_add_right ..))

private theorem visits_supported (step : ℕ) (m : Memory w) (v : Fields) (role : Role)
    (field : ∀ n < 66, (scalar step n).ReadsFrom D pub st m)
    (length : lengthWord.ReadsFrom D pub st m)
    (newSites : v.newSites.ReadsFrom D pub st m) (owner : v.owner.ReadsFrom D pub st m)
    (count : v.count.ReadsFrom D pub st m) (row : v.row.ReadsFrom D pub st m)
    (cap : v.cap.ReadsFrom D pub st m) (j : Visit)
    (hj : j ∈ visits F step B.recordLimit (slotDegree S) role v) :
    HeaderOperands.Supported D pub st m j := by
  have addr (k n : ℕ) : (address k n).ReadsFrom D pub st m :=
    ⟨atLevel D pub st m (.inr (.inl rfl)) k,trivial⟩
  have sites : (LevelFields.sites step).ReadsFrom D pub st m := ⟨field 0 (by decide),field 2 (by decide)⟩
  rcases List.mem_cons.mp hj with rfl | h
  · refine ⟨trivial,trivial,?_⟩
    intro p
    change Fin 13 at p
    cases p using Fin.cases with
    | zero => exact addr step 15
    | succ p =>
      change (fieldExprs F step B.recordLimit (slotDegree S) v p).ReadsFrom D pub st m
      fin_cases p
      exacts [trivial,field 1 (by decide),length,⟨⟨trivial,length⟩,trivial⟩,field 58 (by decide),
        field 59 (by decide),sites,newSites,owner,count,row,cap]
  rcases List.mem_cons.mp h with rfl | h
  · refine ⟨trivial,trivial,?_⟩
    intro p; change Fin 2 at p; fin_cases p
    · exact addr _ _
    · exact ⟨field 14 (by decide),trivial,sites⟩
  obtain rfl := List.mem_singleton.mp h
  refine ⟨trivial,trivial,?_⟩
  intro p; change Fin 2 at p; fin_cases p
  · exact addr _ _
  · trivial

/-- The shrink metadata visits in their installed substep window. -/
theorem shrink_operand_reads (i : Fin S.steps) (m : Memory w) (ht : t < blocks) (fit : endAddress L < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (v : Visit) (hv : v ∈ (BlockGroups.parts B i)[9]'(by rw [BlockGroups.parts_length]; decide)) : HeaderOperands.Supported D pub st m v := by
  let origin := BlockProgram.arena B i.val 0
  let I := ShrinkBlockInputs.selectedInputs B F i origin
  let fields := Fields.shrink (ShrinkBlockInputs.a i) I
  let reads := Expr.ReadsFrom D pub st m
  have field := scalar_reads B base positions blocks t i.val m ht i.isLt.le fit pitch
  have src : reads origin := field 60 (by decide)
  have ab := BlockSlices.ab_supported i D pub st m origin origin
    (fun j => field j.val (by have := j.isLt; omega)) src src
  have num : reads I.motifs := ⟨ab.rows,trivial⟩
  have term : reads I.termBase := ⟨⟨ab.newWidths,trivial,num⟩,trivial,num⟩
  have sites : reads I.oldSites := ⟨field 0 (by decide),field 2 (by decide)⟩
  have slots : reads I.oldSlots := ⟨sites,field 1 (by decide)⟩
  have newSites : reads I.newSites := ⟨field 0 (by decide),trivial,field 3 (by decide)⟩
  have place : reads (SelectedPlan.placementBase I) := ⟨⟨term,num,trivial⟩,trivial⟩
  have count : reads (SelectedPlan.roleEnd I) := ⟨⟨place,trivial,sites⟩,trivial,slots⟩
  exact visits_supported B base positions blocks t i.val m fields .shrink field
    (length_reads B base positions blocks t m ht fit rows)
    newSites ⟨place,trivial,sites⟩ count ⟨count,newSites⟩ trivial v hv

end CompressorRecords.BlockMetadata

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadataPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native online packets for the three DFS metadata publications -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockMetadata

open BurstRAM DescriptorSpace PhaseRecipe BlockPlanner Schedule SourceTransport SourceOnline
open scoped Fin.CommRing

variable {w : ℕ}

/-- Each source segment inherits the event footprint of its chronological
walk. The same footprint preserves the lower control words at every join. -/
private theorem data_walk {J : Type*} {src dest : J → Memory w → List (Report w) → Prop}
    {js : List J} {m : Memory w} {rs : List (Report w)}
    (h : SourceWalk src js m rs) (head : ℕ) (original : Memory w)
    (agree : ∀ x < head, m x = original x)
    (rd : Reads (head ≤ ·) (eventLog rs)) (wr : Writes (head ≤ ·) (eventLog rs))
    (lift : ∀ j ∈ js, ∀ mem logs, src j mem logs → (∀ x < head, mem x = original x) →
      Reads (head ≤ ·) (eventLog logs) → Writes (head ≤ ·) (eventLog logs) → dest j mem logs) :
    SourceWalk dest js m rs := by
  induction h with
  | done => exact .done _
  | @next j js m xs ys srcHead _ ih =>
    rw [eventLog,List.flatMap_append] at rd wr
    have rd₁ : Reads (head ≤ ·) (eventLog xs) := fun a v hv => rd a v (List.mem_append_left _ hv)
    have wr₁ : Writes (head ≤ ·) (eventLog xs) := fun a v hv => wr a v (List.mem_append_left _ hv)
    have middle (x) (hx : x<head) : after m (eventLog xs) x = original x :=
      (after_outside m wr₁ (Nat.not_le_of_lt hx)).trans (agree x hx)
    exact .next (lift j List.mem_cons_self m xs srcHead agree rd₁ wr₁)
      (ih middle (fun a v hv => rd a v (List.mem_append_right _ hv))
        (fun a v hv => wr a v (List.mem_append_right _ hv))
        (fun k hk => lift k (List.mem_cons_of_mem _ hk)))

private theorem limits (F : Shape) (step limit deg : ℕ) (role : Role) (v : Fields)
    (pub : Fin 5 → Word w) (st : Word w) (m : Memory w) :
    ∀ j ∈ visits F step limit deg role v, j.initial.eval pub st m = 0 ∧ j.stop.eval pub st m = 1 := by
  intro j hj
  simp only [visits,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl <;> exact ⟨Nat.cast_zero,Nat.cast_one⟩

variable {k : Type*} [_root_.Field k] {S : Compression.BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t step : ℕ) (role : Role) (fields : Fields)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock scr*t
local notation "st" => (levelStart L (first) : Word w)
local notation "vis" => visits (Layout.shape L) step B.recordLimit (slotDegree S) role fields
local notation "D" => Window.operandRegion scr L base
local notation "Pkt" => SourceOnline.Packet scr w



theorem install (W : Window scr vis) (cap : ℕ) (m : Memory w) (ltBlock : t < blocks)
    (substep : step ≤ S.steps) (fit : endAddress L < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (pitch : m (pub 1-1).val = (levelWords L : Word w))
    (clock : scanCap scr 42 ≤ cap) (oldSites : ℕ) (old : (LevelFields.sites step).eval pub st m = (oldSites : Word w))
    (supported : ∀ mem : Memory w, mem (pt).rows.val = (directoryRows L : Word w) →
      mem (pub 1-1).val = (levelWords L : Word w) → ∀ j ∈ vis, HeaderOperands.Supported D pub st mem j) :
    ∃ ps : List Pkt,
      Group scr L base cap ((scr).initial.length+t*(scr).block.length+W.before.length) (directoryRows L) m ps ∧
      ps.map (fun p => p.stage.phase) = W.indices ∧
      Published B base positions blocks t step role fields m oldSites (ps.flatMap SourceWalk.Packet.reports) := by
  have Hfit : levelStart L 0 < 2^w := (levelStart_mono L (Nat.zero_le _)).trans_lt fit
  have low := Window.lowCells (A := scr) L base rfl rfl Hfit
  have hOld := levelStart_mono L (show 0 ≤ first+step from Nat.zero_le _)
  have hNext := levelStart_mono L (show 0 ≤ first+(step+1) from Nat.zero_le _)
  have hLevel : first+(step+1) < (L).levels := by
    have h := Nat.mul_le_mul_left (S.steps+1) ltBlock
    change (S.steps+1)*t+(step+1)<1+(S.steps+1)*blocks
    rw [Nat.mul_succ] at h
    omega
  let entry : LevelFields.Entry L (first) pub st m := ⟨rfl,pitch⟩
  obtain ⟨rs,walk,cells,successor,tag,other,reads,writes,len,cost⟩ :=
    publish_metadata m entry B.recordLimit (slotDegree S) role fields oldSites old (by change 30 ≤ 54; decide)
      hLevel fit (low.2.trans_le hOld)
  have wr : Writes (levelStart L 0 ≤ ·) (eventLog rs) := by
    intro a v hv
    rcases writes a v hv with h | h | h <;> omega
  have raw : SourceWalk (Window.Raw (A := scr) L base t 42) vis m rs := by
    apply data_walk walk (levelStart L 0) m (fun _ _ => rfl) (fun a v hv => (reads a v hv).elim) wr
    intro j hj mem logs source ag rd wt
    obtain ⟨fuel,r,rfl,positive,bounded,ret,call⟩ := source
    obtain ⟨start,stop⟩ := limits (L).shape step B.recordLimit (slotDegree S) role fields pub st mem j hj
    have one : 1 < 2^w := by
      change (L).base+_+_+_+_+_ < 2^w at Hfit
      omega
    refine ⟨fuel,[[]],bounded,HeaderPacket.singleton positive call ?_ ?_ ?_ ?_,?_⟩
    · rw [start,stop]; apply Fin.lt_def.mpr; change 0 < 1 % (2^w); rw [Nat.mod_eq_of_lt one]; decide
    · exact ret.trans (congrArg some stop.symm)
    · simpa only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using rd
    · simpa only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using wt
    · exact supported mem ((ag _ low.1).trans rows) ((ag _ low.2).trans pitch) j hj
  have bounds (j : Fin (scr).size) := SourceOnline.scanCap_clocks
    (p := ⟨HeaderPacket.attach scr j pub st m 42 [[]],m,[]⟩) 42 (by rfl) clock
  have live (j : Fin (vis).length) : Window.ordinal (A := scr) t (W.index j) < directoryRows L := by
    rw [W.ordinal_index,BlockProgram.directory_rows,(scr).calendar_total]
    have pos := (W.position j).isLt
    have mul := Nat.mul_le_mul_right (scr).block.length ltBlock
    rw [Nat.succ_mul] at mul
    omega
  obtain ⟨ps,group,ph,hr⟩ := W.group L base t rfl rfl Hfit cap 42 m rs raw rows pitch
    live (fun j _ => (bounds j).1)
    (fun j _ => (bounds j).2)
  refine ⟨ps,group,ph,?_⟩
  rw [hr]
  exact ⟨cells,successor,tag,other,reads,writes,len,cost,walk⟩

end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadataWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing the DFS metadata in shrinking and refresh substeps -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockMetadata

open BurstRAM Compression DescriptorSpace BlockPlanner Schedule SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w : ℕ} (base : Word w) (positions blocks t cap : ℕ) (m : Memory w)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Ports.data pt
local notation "st" => (levelStart L (Script.levelsPerBlock scr*t) : Word w)

/-- The metadata batch occupies group nine of the actual shrink. Its
report image fills the selected old and successor headers. -/
theorem shrink_group (i : Fin S.steps) (ht : t < blocks) (fit : endAddress L < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory-1).val = (levelWords L : Word w)) (clock : scanCap scr 42 ≤ cap)
    (oldSites : ℕ) (old : (LevelFields.sites i.val).eval pub st m = (oldSites : Word w)) :
    ∃ ps : List (Packet scr w), Group scr L base cap
      (ShrinkForward.first B i t + ShrinkForward.visitsBefore B i 9) (directoryRows L) m ps ∧
      ps.map (fun p => p.stage.phase) = (BlockGroups.shrink B i 9).indices ∧
      Published B base positions blocks t i.val .shrink (shrinkFields B i) m oldSites
        (ps.flatMap SourceWalk.Packet.reports) := by
  let W := BlockGroups.shrink B i 9
  have offset : (scr).initial.length+t*(scr).block.length+W.before.length =
      ShrinkForward.first B i t+ShrinkForward.visitsBefore B i 9 := by
    rw [show W.before.length = _ from BlockGroups.shrink_offset B i 9]
    unfold ShrinkForward.first ShrinkForward.visitsBefore
    rw [show (9 : Fin 12).val = 9 by decide]
    omega
  rw [← offset]
  exact install B base positions blocks t i.val .shrink (shrinkFields B i) W cap m ht i.isLt.le fit
    rows pitch clock oldSites old (fun mem hr hs v hv => shrink_operand_reads B base positions blocks t i mem ht fit hr hs v hv)

end CompressorRecords.BlockMetadata

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledTail
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three terminal DFS publication windows of a shrink

Starting at the actual memory after the slot construction, the metadata
writer emits its twelve old-header operands and two successor words. The
term and data writers then fill eighteen old-header words. Each report is
from the installed phase at its chronological ordinal.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledTail

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe Schedule Compression SourceOnline SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t cap : ℕ) (i : Fin S.steps)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Ports.data pt
local notation "first" => Script.levelsPerBlock prog * t
local notation "st" => (levelStart L (first) : Word w)
local notation "oldHead" => levelStart L (first+i.val)
local notation "newHead" => levelStart L (first+(i.val+1))
local notation "origin" => tableBase L (first+i.val) (0 : Fin 6)
local notation "startOrdinal" => ShrinkForward.first B i t + ShrinkForward.visitsBefore B i 9
local notation "Packet₀" => SourceOnline.Packet prog w
local notation "termW" => BlockGroups.shrink B i 10

variable {g : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g)) (m : Memory w)

private theorem header_gap : oldHead+66 ≤ newHead := by
  have size : levelHeaderWords L = 66 := rfl
  rw [show first+(i.val+1)=(first+i.val)+1 by omega]
  simp only [levelStart,Nat.succ_mul,levelWords,size]
  omega

variable {B base positions blocks t cap i X m}

private theorem metaTapes {p : Fin 5 → Word w} {s : Word w} {ls : List BlockPlanner.Visit} {raw : Memory w}
    {rs : List (Report w)} (walk : SourceWalk (BlockMetadata.Source p s) ls raw rs) :
    branchPaths rs = List.replicate rs.length [] := by
  induction walk with
  | done => rfl
  | @next v vs before xs ys call _ ih =>
    obtain ⟨f,r,rfl,_,_,_,hr⟩ := call
    have bits := (execute_iff.mp hr).2.2
    change choiceBits r.events :: branchPaths ys = _
    simp only [List.singleton_append,List.length_cons,List.replicate_succ,bits,ih]

variable (B base positions blocks t cap i X m)

/-- Run Parts 9, 10 and 11 at their fixed program ordinals from the
post-slot memory. All capacity bounds use the real table-zero allocation. -/
theorem run_oai (T : IncidenceDirectory w)
    (header : ShrinkHeaderReads.Header i X T origin L (first) m) (sites : X.positions ≤ positions)
    (ht : t < blocks) (fit : endAddress L < 2^w) (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m (pub 1-1).val = (levelWords L : Word w)) (clock : scanCap prog 42 ≤ cap) :
    ∃ ms ps : List Packet₀, Result B base positions blocks t cap i X m ms ps := by
  have entry : LevelFields.Entry L (first) pub st m := ⟨rfl,pitch⟩
  have old : (LevelFields.sites i.val).eval pub st m = (ShrinkPreimages.oldCount X : Word w) := by
    have hv := header.reads B entry
    change (LevelFields.vertices i.val).eval pub st m * (LevelFields.lanes i.val).eval pub st m = _
    rw [hv.vertices,hv.lanes,← Nat.cast_mul]
  obtain ⟨ms,mGroup,mPh,hMeta⟩ := BlockMetadata.shrink_group B base positions blocks t cap m i ht fit rows pitch clock _ old
  let afterMeta := post m ms
  have sep := header_gap B base positions blocks t i
  have below (x : ℕ) (hx : x < levelStart L 0) : afterMeta x = m x := by
    have := levelStart_mono L (show 0 ≤ first+i.val from Nat.zero_le _)
    exact hMeta.outside x (Or.inl (by omega)) (by omega) (by omega)
  have hold (j : ℕ) (hj : j ≤ 60) (free : j < 15 ∨ 27 ≤ j) : afterMeta (oldHead+j) = m (oldHead+j) :=
    hMeta.outside _ (by omega) (by omega) (by omega)
  have hdr : ShrinkHeaderReads.Header i X T origin L (first) afterMeta :=
    ⟨header.room,(hold 0 (by decide) (by decide)).trans header.vertices,
      (hold 1 (by decide) (by decide)).trans header.degree,(hold 2 (by decide) (by decide)).trans header.lanes,
      (hold 3 (by decide) (by decide)).trans header.residual,fun c ↦
        (hold (54+c.val) (by have := c.isLt; omega) (.inr (by omega))).trans (header.incidence c),
      (hold 60 (by decide) (by decide)).trans header.scratch⟩
  have low := Window.lowCells (A:=prog) L base rfl rfl ((levelStart_mono L (Nat.zero_le _)).trans_lt fit)
  have small : scanCap prog 7 ≤ scanCap prog 42 := by unfold scanCap; omega
  have ready : PublishedHeads.Ready B base positions blocks t cap afterMeta :=
    ⟨ht,fit,(below _ low.1).trans rows,(below _ low.2).trans pitch,small.trans clock⟩
  have pair := PublishedHeads.shrink_pair B i ready X T hdr sites
  obtain ⟨ps,pGroup,ph,logs,bits⟩ := pair.online
  have num : ms.length = 3 := by
    have e := congrArg List.length mPh
    simp only [Window.indices,List.length_map,List.length_ofFn] at e
    exact e.trans (by rfl)
  have ord : startOrdinal+ms.length = (prog).initial.length+t*(prog).block.length+(termW).before.length := by
    rw [num,BlockGroups.shrink_offset]
    unfold ShrinkForward.first ShrinkForward.visitsBefore
    have h : ((BlockGroups.parts B i).take 10).flatten.length = ((BlockGroups.parts B i).take 9).flatten.length+3 := by
      rw [List.take_succ_eq_append_getElem (show 9 < (BlockGroups.parts B i).length by rw [BlockGroups.parts_length]; decide)]
      rw [List.flatten_append,List.length_append,List.flatten_cons,List.flatten_nil,List.append_nil]
      rfl
    change _+3 = _+(_+((BlockGroups.parts B i).take 10).flatten.length)
    rw [h]
    omega
  have group := mGroup.append (ord ▸ pGroup)
  refine ⟨ms,ms++ps,group,?_,hMeta,pair,?_,?_,?_⟩
  · rw [List.map_append,mPh,ph]
    exact (List.append_assoc ..).symm
  · rw [post_append,post,logs,SourceWalk.after_append]
    rfl
  · have mbits := metaTapes hMeta.source
    rw [hMeta.length] at mbits
    rw [List.flatMap_append,PublishedHeads.chronological_tapes m ms mGroup.chronological,mbits,bits]
    rfl
  · rw [List.flatMap_append,RAMBuckets.cost_append,hMeta.charge,logs,PublishedHeads.pair_charge]

end CompressorRecords.ShrinkScheduledTail

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledTail.run_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledTail.run_oai.{u_1}
