-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement.install_metadata
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:40.431453+00:00
-- url     : https://prove2.me/submissions/1c82185a-efd0-4c48-84b4-9ff95f4cebb7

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
import Mathlib.Data.List.Count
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
import Mathlib.Data.Nat.ModEq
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
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem eval_incidence (e : Entry L first pub state m) (step : ℕ) (c : Fin 6)
    (room : (incidenceHead L) (first + step) c < 2 ^ w) :
    (incidence L.shape step c).eval pub state m = m ((incidenceHead L) (first+step) c) := by
  simpa only [incidence,incidenceHead,Nat.add_assoc] using eval_scalar e step
    (L.shape.scalarFields+c.val)
    (by simpa only [incidenceHead,Nat.add_assoc] using room)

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

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

theorem eval_dimensions {step dH : ℕ} {v : SelectedLevel B f hf} (e : Entry L first pub state m)
    (h : Published L (first + step) v dH m) :
    (sites step).eval pub state m = (v.input.positions : Word w) ∧
      (slots step).eval pub state m = (v.oldSlots : Word w) ∧
      (residualLanes step).eval pub state m = ((2^v.outputLanes : ℕ) : Word w) ∧
      (nextDegree step).eval pub state m = ((2^v.outputExponent : ℕ) : Word w) ∧
      (expanderDegree step).eval pub state m = (dH : Word w) := by
  have room := h.room
  have hv := (eval_scalar e step 0 (by omega)).trans h.vertices
  have hd := (eval_scalar e step 1 (by omega)).trans h.degree
  have hl := (eval_scalar e step 2 (by omega)).trans h.lanes
  have hs : (sites step).eval pub state m = (v.input.positions : Word w) := by
    change (scalar step 0).eval pub state m * (scalar step 2).eval pub state m = _
    have hc := (Fintype.card_congr (bitWordFinEquiv v.inputLanes)).trans (Fintype.card_fin _)
    rw [hv,hl,State.positions,Fintype.card_prod,hc,Nat.cast_mul]
  refine ⟨hs,?_, (eval_scalar e step 3 (by omega)).trans h.residual,
    (eval_scalar e step 4 (by omega)).trans h.nextDegree,
    (eval_scalar e step 5 room).trans h.expander⟩
  change (sites step).eval pub state m * (scalar step 1).eval pub state m = _
  rw [hs, hd, SelectedLevel.oldSlots, Nat.cast_mul]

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
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical immediate-preimage rows of a degree refresh

The promoted port keeps its old site ordinal. One reset call per site
writes its owner, the singleton list length and the old identifier in
the corresponding child row. The resulting tables feed the same traversal
reader as the shrinking placement tables. The scan initializes each live
cell explicitly, irrespective of its initial contents.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPlacement

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem native (p : Fin 6 → Word w) (m : Memory w) (i : Word w) :
    let M := worker.table.instantiate w (bank p)
    execute M.program 13 (M.program.start i) m [] = some (report p i) := by
  let M := (template code 0).instantiate w (bank p)
  change execute M.program (1+code.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template,run_eq_trace]
  simp (config := {decide := true}) [code,trace,Op.effect,BinaryOp.eval,report,events,cell,bank,Function.update]

theorem run (p : Fin 6 → Word w) (k n : ℕ) (m : Memory w) :
    runSegment (worker.table.instantiate w (bank p)).program 13 (some (Fin.ofNat _ k)) m
      (List.replicate n []) = some (log p k n) := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,runSegment,native]
    change (runSegment _ _ (some ((Fin.ofNat (2^w) k)+1)) _ _).map _ = _
    rw [show ((Fin.ofNat (2^w) k)+1) = Fin.ofNat _ (k+1) from by apply Fin.ext; simp [Fin.val_add]]
    rw [ih]; rfl

theorem cost (p : Fin 6 → Word w) (k n : ℕ) :
    (log p k n).length = n ∧ RAMBuckets.cost Report.probes (log p k n) = 4*n ∧
      ∀ r ∈ log p k n, r.events.length+1 = 13 ∧ r.probes = 3 := by
  induction n generalizing k with
  | zero => simp [log,RAMBuckets.cost]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih (k+1)
    refine ⟨by rw [log,List.length_cons,h₁],?_,?_⟩
    · change 1+3+RAMBuckets.cost Report.probes (log p (k+1) n) = _
      rw [h₂,Nat.mul_succ]; omega
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact ⟨rfl,rfl⟩
      · exact h₃ _ h

end CompressorRecords.RefreshPlacement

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

theorem refresh_offset (j : Fin 7) :
    (refresh B j).before.length = ((List.finRange S.steps).flatMap (BlockProgram.shrink B)).length+
      ((refreshParts B).take j.val).flatten.length := List.length_append ..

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

/-- Level arithmetic reads the physical pitch cell allowed by the calendar. -/
theorem level (step : ℕ) : read (atLevel step) :=
  ⟨trivial,trivial,⟨trivial,trivial⟩,Or.inr (Or.inl rfl)⟩

theorem address (step off : ℕ) : read (LevelFields.address step off) := ⟨level step,trivial⟩

private theorem field {step : ℕ} (entry : Entry L first pub state m) (room : levelStart L (first+step)+66 ≤ 2^w)
    (j : ℕ) (small : j < 66) : read (scalar step j) := by
  refine ⟨address step j,Or.inr (Or.inr ?_)⟩
  rw [eval_address entry,Fin.val_natCast,Nat.mod_eq_of_lt ((Nat.add_lt_add_left small _).trans_le room)]
  exact (levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..)

end CompressorRecords.BlockHeadReads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScanProgress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheduler guard progress of a finite ordinal scan

When the exclusive stop fits in a word, every natural strict inequality
in the source trace is the same inequality tested by the scheduler.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM
open scoped Fin.CommRing

theorem StageFrame.Scanned.toProgress {w first N : ℕ} {rs : List (Report w)}
    (shape : StageFrame.Scanned first N rs) (fit : N < 2^w) :
    SourceOnline.Progress (N : Word w) (first : Word w) rs := by
  induction shape with
  | done => exact .done le_rfl
  | @next j N rep tail live returned scanned ih =>
    have active : (j : Word w) < (N : Word w) := by
      change j % 2^w < N % 2^w
      rwa [Nat.mod_eq_of_lt (live.trans fit), Nat.mod_eq_of_lt fit]
    exact .next active returned (ih fit)

end CompressorRecords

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
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "first" => Script.levelsPerBlock prog * t
local notation "head" => levelStart L (first+step)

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

end CompressorRecords.PublishedHeads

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

variable {N : ℕ} (terms : Fin 4 → Expr) (heads : Fin N → Expr)
    (W : Window (BlockProgram.script B) (fieldVisits step 36 terms))
    (V : Window (BlockProgram.script B) (fieldVisits step 40 heads))

variable {B base positions blocks t step cap m terms heads W V}

private theorem offset_length {α : Type*} (ls : List (List α)) (j : ℕ) (hj : j < ls.length) :
    (ls.take (j+1)).flatten.length = (ls.take j).flatten.length + ls[j].length := by
  rw [List.take_succ_eq_append_getElem hj,List.flatten_append,List.length_append,List.flatten_cons,
    List.flatten_nil,List.append_nil]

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

/-- The refresh metadata visits in their installed substep window. -/
theorem refresh_operand_reads (m : Memory w) (ht : t < blocks) (fit : endAddress L < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (v : Visit) (hv : v ∈ (BlockGroups.refreshParts B)[4]'(by rw [BlockGroups.refreshParts_length]; decide)) : HeaderOperands.Supported D pub st m v := by
  have field := scalar_reads B base positions blocks t S.steps m ht le_rfl fit pitch
  let head := BlockProgram.arena B S.steps 4
  have owner : head.ReadsFrom D pub st m := field 64 (by decide)
  have sites : (LevelFields.sites S.steps).ReadsFrom D pub st m := ⟨field 0 (by decide),field 2 (by decide)⟩
  exact visits_supported B base positions blocks t S.steps m (.refresh S.steps head) .refresh field
    (length_reads B base positions blocks t m ht fit rows)
    sites owner ⟨owner,sites⟩ ⟨⟨owner,sites⟩,sites⟩ trivial v hv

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
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Group four of the refresh carries the DFS row cursor across the
singleton-child placement and records the refresh role in the new header. -/
theorem refresh_group (ht : t < blocks) (fit : endAddress L < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory-1).val = (levelWords L : Word w)) (clock : scanCap scr 42 ≤ cap)
    (oldSites : ℕ) (old : (LevelFields.sites S.steps).eval pub st m = (oldSites : Word w)) :
    let W := BlockGroups.refresh B 4
    ∃ ps : List (Packet scr w), Group scr L base cap
      ((scr).initial.length+t*(scr).block.length+W.before.length) (directoryRows L) m ps ∧
      ps.map (fun p => p.stage.phase) = W.indices ∧
      Published B base positions blocks t S.steps .refresh (refreshFields B) m oldSites
        (ps.flatMap SourceWalk.Packet.reports) := by
  intro W
  exact install B base positions blocks t S.steps .refresh (refreshFields B) W cap m ht le_rfl fit
    rows pitch clock oldSites old (fun mem hr hs v hv => refresh_operand_reads B base positions blocks t mem ht fit hr hs v hv)

end CompressorRecords.BlockMetadata

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshTraversalHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Refresh operands at a completed DFS node

The persistent state names the input level header. Public operands zero, one and two
name the owner site, popped parent node, and current level header. The sole child is
read through the parent row pointer. The parent node uses the canonical inverse-slot
and width columns named by the current header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TraversalHeaders

open BurstRAM PhaseRecipe Compression Compression.Refresh Compression.DegreeRefresh NewSlots
open OperandInputs RefreshMapOperands PairSimulation PairSimulation.NodeArguments DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

private theorem addr_val {x : W w} {base offset : ℕ} (h : x.val = base)
    (room : base + offset < 2 ^ w) :
    (x + word offset).val = base + offset := by
  rw [Fin.val_add, h, Fin.val_ofNat, Nat.mod_eq_of_lt (show offset < 2 ^ w by omega),
    Nat.mod_eq_of_lt room]

variable (s : LevelRecipe.Shape) {g : ℕ} (X : State s.a (s.a + g))
  (p : (X.Base × BitWord g) × Fin (2 ^ s.a)) (P : SlotGraph (Fin (2 ^ s.a)) s.dH)
  (hD : 1 < 2 ^ s.a) (hd : s.dH + 1 ≤ 2 ^ s.a₀)
  (internal : X.Base × BitWord g → Fin (2 ^ s.a) × Fin s.dH → ℕ)
  (A : Arena) (T U : IncidenceDirectory w) (C : LevelRecipe.Context w)

private theorem header_before {L : Layout} {i j : ℕ} (order : i < j) :
    levelStart L i + levelHeaderWords L ≤ levelStart L j := by
  refine le_trans ?_ (levelStart_mono L order)
  unfold levelStart; rw [Nat.succ_mul]; unfold levelWords; omega

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f} {v : SelectedLevel B f hf}

/-- The actual scalar publisher, old and current incidence head banks, table zero,
and the published metadata packet provide the traversal geometry. -/
theorem Geometry.ofPublished {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
    {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f} {v : SelectedLevel B f hf}
    {dH : ℕ}
    {L : Layout} {i j : Fin L.levels} {oldRows newRows : ℕ} {m : Memory w}
    (oldScalars : LevelFields.Published L i v dH m) (old : HeadBank L i oldRows m)
    (new : HeadBank L j newRows m)
    (scalarCount : L.shape.scalarFields = 54) (hasTables : 0 < L.shape.tables)
    (room : endAddress L < 2 ^ w)
    (A : Arena) (arena : m (levelStart L i + 17) = word A.start)
    (stride : m (levelStart L i + 18) = word A.stride) :
    Geometry (Fintype.card v.input.Base) v.outputLanes (levelStart L i) (levelStart L j)
      (arrayBase L i)
      A (packedIncidence L w i oldRows) (packedIncidence L w j newRows) m := by
  have span (l : Fin L.levels) : levelStart L l + 61 ≤ levelStart L (l.val + 1) := by
    have hw : 61 ≤ levelWords L := by unfold levelWords levelHeaderWords; omega
    unfold levelStart; rw [Nat.succ_mul]; omega
  have bank (l : Fin L.levels) (rows : ℕ) (h : HeadBank L l rows m) (c : Fin 6) :
      m (levelStart L l + 54 + c.val) = (packedIncidence L w l rows).column c := by
    rw [packed_column]
    simpa only [incidenceHead, scalarCount] using h.incidence c
  refine ⟨(Nat.add_le_add_left (by decide : 60 ≤ 61) _).trans_lt
      ((span i).trans_lt (level_room L room i)),
    (Nat.add_le_add_left (by decide : 59 ≤ 61) _).trans_lt
      ((span j).trans_lt (level_room L room j)),
    oldScalars.vertices, oldScalars.residual, arena, stride, bank i oldRows old,
    bank j newRows new, ?_⟩
  let c : Fin L.shape.tables := ⟨0, hasTables⟩
  simpa [tableHead, tableBase, c, scalarCount, Nat.add_assoc] using old.tables c

/-- Run the native metadata visits over the emitted scalar and pointer banks.
Only the input-length cell of the initial header is needed to calculate the
private argument frame. The result supplies its actual readback at the old header. -/
theorem run_metadata {L : Layout} {first step : ℕ} {pub : Fin 5 → W w} {state : W w} (m : Memory w)
    (entry : LevelFields.Entry L first pub state m) (limit slots : ℕ)
    (placement : BlockMetadata.Fields)
    {oldSites n oldRows newRows dH : ℕ}
    (sitesEq : (LevelFields.sites step).eval pub state m = word oldSites)
    (firstHeader : BlockHeaderPlan.firstHeader.eval pub state m = word (levelStart L 0))
    (nCell : m (levelStart L 0 + 29) = word n)
    (oldScalars : LevelFields.Published L (first + step) v dH m)
    (old : HeadBank L (first + step) oldRows m) (new : HeadBank L (first + (step + 1)) newRows m)
    (scalarCount : L.shape.scalarFields = 54) (hasTables : 0 < L.shape.tables)
    (nextLevel : first + (step + 1) < L.levels) (room : endAddress L < 2 ^ w)
    (pitchBefore : (pub 1 - 1).val < levelStart L (first + step)) :
    ∃ rs, SourceWalk (BlockMetadata.Source pub state)
      (BlockMetadata.visits L.shape step limit slots .refresh placement) m rs ∧
      Geometry (Fintype.card v.input.Base) v.outputLanes (levelStart L (first + step))
        (levelStart L (first + (step + 1))) (arrayBase L (first + step)) ⟨n, frameStride slots n⟩
        (packedIncidence L w (first + step) oldRows)
        (packedIncidence L w (first + (step + 1)) newRows)
        (after m (eventLog rs)) := by
  obtain ⟨rs, walk, packet, _, _, keep, _⟩ := BlockMetadata.publish_metadata m entry limit slots
    .refresh placement oldSites sitesEq (by omega) nextLevel room pitchBefore
  let i : Fin L.levels := ⟨first + step, by omega⟩
  let j : Fin L.levels := ⟨first + (step + 1), nextLevel⟩
  have span := header_before (L := L) (show first + step < first + (step + 1) by omega)
  have headerLen : 60 ≤ levelHeaderWords L := by unfold levelHeaderWords; omega
  let out := after m (eventLog rs)
  have low (a : ℕ) (ha : a < 15) : out (levelStart L i + a) = m (levelStart L i + a) := by
    change out (levelStart L (first + step) + a) = _
    apply keep <;> omega
  have prev : LevelFields.Published L i v dH out :=
    ⟨oldScalars.room, (low 0 (by decide)).trans oldScalars.vertices,
     (low 1 (by decide)).trans oldScalars.degree,
     (low 2 (by decide)).trans oldScalars.lanes, (low 3 (by decide)).trans oldScalars.residual,
     (low 4 (by decide)).trans oldScalars.nextDegree, (low 5 (by decide)).trans oldScalars.expander⟩
  have oldBank : HeadBank L i oldRows out := old.keep_pointers (by
    intro a lower upper; apply keep <;> omega)
  have newBank : HeadBank L j newRows out := new.keep_pointers (by
    intro a lower upper; apply keep <;> omega)
  have firstSpan := header_before (L := L) (show 0 < L.levels by omega)
  change levelStart L 0 + levelHeaderWords L ≤ endAddress L at firstSpan
  have len : BlockMetadata.lengthWord.eval pub state m = word n := by
    change m (BlockHeaderPlan.firstHeader.eval pub state m + word 29).val = _
    rw [firstHeader, addr_val (base := levelStart L 0) (Nat.mod_eq_of_lt (by omega)) (by omega),
      nCell]
  refine ⟨rs, walk, Geometry.ofPublished prev oldBank newBank scalarCount hasTables room _ ?_ ?_⟩
  · have h := packet 2
    change out (levelStart L i + 15 + 2) = BlockMetadata.lengthWord.eval pub state m at h
    rw [Nat.add_assoc, len] at h
    exact h
  · have h := packet 3
    change out (levelStart L i + 15 + 3) =
      (word (2 * slots)) * BlockMetadata.lengthWord.eval pub state m + 1 at h
    rw [Nat.add_assoc, len] at h
    change out (levelStart L i + 18) = ((2 * slots * n + 1 : ℕ) : W w)
    change out (levelStart L i + 18) = ((2 * slots : ℕ) : W w) * (n : W w) + 1 at h
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using h

end CompressorRecords.PortRefresh.TraversalHeaders

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadataRefreshReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Refresh DFS geometry on the installed metadata packet's actual memory -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockMetadata

open BurstRAM BlockPlanner DescriptorSpace Schedule Compression PortRefresh.TraversalHeaders
open scoped Fin.CommRing

variable {w : ℕ}

private theorem unique_source {pub : Fin 5 → Word w} {s : Word w} {v : BlockPlanner.Visit} {m : Memory w}
    {rs ss : List (Report w)} (a : Source pub s v m rs) (b : Source pub s v m ss) : rs=ss := by
  obtain ⟨f,r,rfl,_,_,_,run⟩ := a
  obtain ⟨g,q,rfl,_,_,_,run'⟩ := b
  unfold BlockHeaderRun.rawCall at run run'
  have rf := BurstRAM.execute_extend run g
  have rg := BurstRAM.execute_extend run' f
  rw [Nat.add_comm g f] at rg
  rw [rf] at rg
  rw [Option.some.inj rg]

private theorem unique_walk {pub : Fin 5 → Word w} {s : Word w} {vs : List BlockPlanner.Visit} {m : Memory w}
    {rs ss : List (Report w)} (walk : SourceWalk (Source pub s) vs m rs)
    (other : SourceWalk (Source pub s) vs m ss) : rs = ss := by
  induction walk generalizing ss with
  | done => cases other; rfl
  | next h _ ih =>
    cases other with
    | next h' tail =>
      obtain rfl := unique_source h h'
      exact congrArg (_ ++ ·) (ih tail)

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable {f : B.Entry → R} {hf : B.IsSolution f} (v : SelectedLevel B f hf)
variable (base : Word w) (positions blocks t : ℕ)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Ports.data pt
local notation "first" => Script.levelsPerBlock scr*t
local notation "st" => (levelStart L first : Word w)
local notation "prev" => first+S.steps
local notation "lastHead" => first+(S.steps+1)

/-- The private refresh evaluator recovers its input/output incidence and
argument-stack pointers after these very three native reports. -/
theorem Published.refresh_geometry {oldSites n oldRows newRows dH : ℕ} {m : Memory w} {rs : List (Report w)}
    (P : Published B base positions blocks t S.steps .refresh (refreshFields B) m oldSites rs)
    (ht : t<blocks) (fit : endAddress L < 2^w) (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (sites : (LevelFields.sites S.steps).eval pub st m = (oldSites : Word w))
    (nCell : m (levelStart L 0+29) = (n : Word w))
    (oldScalars : LevelFields.Published L prev v dH m)
    (old : PortRefresh.TraversalHeaders.HeadBank L prev oldRows m)
    (new : PortRefresh.TraversalHeaders.HeadBank L lastHead newRows m) :
    PortRefresh.TraversalHeaders.Geometry (Fintype.card v.input.Base) v.outputLanes
      (levelStart L prev) (levelStart L lastHead) (arrayBase L prev)
      ⟨n,PairSimulation.NodeArguments.frameStride (slotDegree S) n⟩
      (packedIncidence L w prev oldRows) (packedIncidence L w lastHead newRows) (after m (eventLog rs)) := by
  have hl : lastHead < (L).levels := by
    have mul := Nat.mul_le_mul_left (S.steps+1) ht
    change (S.steps+1)*t+(S.steps+1) < 1+(S.steps+1)*blocks
    rw [Nat.mul_succ] at mul; omega
  let entry : LevelFields.Entry L first pub st m := ⟨rfl,pitch⟩
  have head := BlockHeaderPlan.firstHeader_eval L base m st (Fin.cast_val_eq_self _).symm rows
  have lo := Window.lowCells (A := scr) L base rfl rfl ((levelStart_mono L (Nat.zero_le _)).trans_lt fit)
  obtain ⟨ss,walk,geom⟩ := PortRefresh.TraversalHeaders.run_metadata (v := v) m entry B.recordLimit (slotDegree S)
    (refreshFields B) sites head nCell oldScalars old new rfl (by change 0<6; decide) hl fit
    (lo.2.trans_le (levelStart_mono L (Nat.zero_le _)))
  exact (unique_walk P.source walk).symm ▸ geom

end CompressorRecords.BlockMetadata

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementTrace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed placement arrays and the native degree - refresh trace

The owner, count and singleton preimage columns occupy three consecutive arrays.
Each source report writes the three cells of its ordinal and returns the next
ordinal. Thus a complete scan writes every address in the placement arena.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPlacement

open BurstRAM SourceTransport
open scoped Fin.CommRing

private theorem packed_fields {w start N : ℕ} (fit : start + 3 * N < 2 ^ w) :
    (packed w start N 0).val = N ∧ (packed w start N 1).val = start ∧
    (packed w start N 2).val = N ∧ (packed w start N 3).val = start + N ∧
    (packed w start N 4).val = 1 % (2 ^ w) ∧ (packed w start N 5).val = start + 2 * N := by
  have a : start < 2 ^ w := by omega
  have b : N < 2 ^ w := by omega
  have c : start + N < 2 ^ w := by omega
  have d : start + 2 * N < 2 ^ w := by omega
  exact ⟨Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,
    rfl,Nat.mod_eq_of_lt d⟩

theorem packed_values {w start N : ℕ} (fit : start + 3 * N < 2 ^ w) (one : 1 < 2 ^ w) :
    (packed w start N 0).val = N ∧ (packed w start N 1).val = start ∧
    (packed w start N 2).val = N ∧ (packed w start N 3).val = start + N ∧
    (packed w start N 4).val = 1 ∧ (packed w start N 5).val = start + 2 * N := by
  simpa only [Nat.mod_eq_of_lt one] using packed_fields fit

theorem packed_regions {w start N : ℕ} (fit : start + 3 * N < 2 ^ w) :
    RowRegions (packed w start N) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := packed_fields fit
  constructor
  · rw [h₀,h₁,h₃]
  · rw [h₂,h₃,h₅]; omega
  · rw [h₂,h₄,h₅]
    have h := Nat.mul_le_mul_left N (Nat.mod_le 1 (2 ^ w))
    omega

theorem packed_cell_val {w start N : ℕ} (fit : start + 3 * N < 2 ^ w)
    (c : Fin 3) {i : ℕ} (hi : i < N) :
    (cell (packed w start N) c (Fin.ofNat _ i)).val = start + c.val * N + i := by
  obtain ⟨_,h₁,_,h₃,_,h₅⟩ := packed_fields fit
  have base : (bank (packed w start N) c).val = start + c.val * N := by
    fin_cases c <;> simp [bank,h₁,h₃,h₅]
  have room : start + c.val * N + i < 2 ^ w := by
    have h := Nat.mul_le_mul_right N (show c.val ≤ 2 from by omega)
    omega
  rw [cell,Fin.val_add,base,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : i < 2 ^ w),
    Nat.mod_eq_of_lt room]

theorem log_scanned {w : ℕ} (p : Fin 6 → Word w) (k n : ℕ) :
    StageFrame.Scanned k (k + n) (log p k n) := by
  induction n generalizing k with
  | zero => exact .done k
  | succ n ih =>
    apply StageFrame.Scanned.next (by omega)
    · change some ((k : Word w) + 1) = some ((k + 1 : ℕ) : Word w)
      rw [Nat.cast_add_one]
    · rw [show k + (n + 1) = k + 1 + n by omega]
      exact ih (k + 1)

theorem log_progress {w : ℕ} (p : Fin 6 → Word w) (k n : ℕ) (fit : k + n < 2 ^ w) :
    SourceOnline.Progress ((k + n : ℕ) : Word w) (k : Word w) (log p k n) :=
  (log_scanned p k n).toProgress fit

theorem log_reads {w : ℕ} (p : Fin 6 → Word w) (k n : ℕ) :
    Reads (fun _ ↦ False) (eventLog (log p k n)) := by
  induction n generalizing k with
  | zero => intro a v h; exact List.not_mem_nil h
  | succ n ih =>
    intro a v h
    rcases List.mem_append.mp h with head | tail
    · simp [report,events] at head
    · exact ih (k + 1) a v tail

private theorem write_events_iff {w : ℕ} (p : Fin 6 → Word w) (i a v : Word w) :
    Event.write a v ∈ events p i ↔ ∃ c : Fin 3, a = cell p c i ∧ v = value c i := by
  constructor
  · intro h
    simp only [events, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Event.write.injEq] at h
    rcases h with h | h | h
    · exact ⟨0,h.1,h.2.trans (by simp [value])⟩
    · exact ⟨1,h.1,h.2.trans (by simp [value])⟩
    · exact ⟨2,h.1,h.2.trans (by simp [value])⟩
  · rintro ⟨c,rfl,rfl⟩
    fin_cases c <;> simp [events,value]

/-- An address - value pair is written precisely when it is the cell and payload of
one of the three columns at a visited ordinal. -/
theorem log_write_iff {w : ℕ} (p : Fin 6 → Word w) (k n : ℕ) (a v : Word w) :
    Event.write a v ∈ eventLog (log p k n) ↔
      ∃ i, k ≤ i ∧ i < k + n ∧ ∃ c : Fin 3,
        a = cell p c (Fin.ofNat _ i) ∧ v = value c (Fin.ofNat _ i) := by
  induction n generalizing k with
  | zero =>
    simp only [log,eventLog,List.flatMap_nil,List.not_mem_nil,Nat.add_zero,false_iff]
    rintro ⟨i,hi,hj,_⟩
    omega
  | succ n ih =>
    change Event.write a v ∈ events p (Fin.ofNat _ k) ++ eventLog (log p (k + 1) n) ↔ _
    rw [List.mem_append,write_events_iff,ih]
    constructor
    · rintro (h | ⟨i,h₁,h₂,h⟩)
      · exact ⟨k,le_rfl,by omega,h⟩
      · exact ⟨i,by omega,by omega,h⟩
    · rintro ⟨i,h₁,h₂,h⟩
      rcases eq_or_lt_of_le h₁ with rfl | hlt
      · exact Or.inl h
      · exact Or.inr ⟨i,hlt,by omega,h⟩

theorem packed_log_access {w start N k n : ℕ} (fit : start + 3 * N < 2 ^ w) (range : k + n ≤ N) :
    LogAccess (fun _ ↦ False) (fun x ↦ start ≤ x ∧ x < start + 3 * N)
      (log (packed w start N) k n) := by
  refine ⟨log_reads _ _ _,?_⟩
  intro a v h
  obtain ⟨i,_,hi,c,rfl,_⟩ := (log_write_iff _ _ _ _ _).mp h
  rw [packed_cell_val fit c (hi.trans_le range)]
  have hc := Nat.mul_le_mul_right N (show c.val ≤ 2 from by omega)
  omega

end CompressorRecords.RefreshPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected refresh placement packet

The fourth refresh window fills three consecutive arrays in table four.
The old scalar header gives the number of sites and its native table-head
bank gives the base. The output identifies the singleton preimages of the
selected term and retains the headers and controller words.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshPlacement

open BurstRAM BlockPlanner Compression Compression.DegreeRefresh
open DescriptorSpace PhaseRecipe Schedule SourceTransport SourceOnline
open PairSimulation.TraversalRows
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t : ℕ)

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => (first) + S.steps
local notation "st" => (levelStart L (first) : Word w)
local notation "H" => levelStart L 0
local notation "D" => Window.operandRegion scr L base
local notation "start" => tableBase L (cur) (4 : Fin 6)
local notation "V" => stage B
local notation "W" => window B

private theorem space {N : ℕ} (hN : N ≤ positions) (live : t < blocks)
    (fit : endAddress L < 2 ^ w) :
    start + 3 * N ≤ levelStart L (cur + 1) ∧ levelStart L (cur + 1) < 2 ^ w := by
  have size : 3 * N ≤ tableWords L := by
    rw [Nat.mul_comm]
    change N * 3 ≤ positions * (L).shape.slots * (L).shape.fields
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hN (BlockProgram.field_rates B base.val positions blocks).2.2.2
  have active : cur + 1 ≤ (L).levels := by
    have bound := Nat.mul_le_mul_left (S.steps + 1) live
    change (S.steps + 1) * t + S.steps + 1 ≤ 1 + (S.steps + 1) * blocks
    rw [Nat.mul_succ] at bound; omega
  exact ⟨(Nat.add_le_add_left size _).trans (tableEnd_le_nextLevel L (cur) (4 : Fin 6)),
    (levelStart_mono L active).trans_lt fit⟩

/-- The packed owner column is beyond the metadata publishers' header cells
and the row array ends before the successor header. -/
theorem packed_geometry (N : ℕ) (size : N ≤ positions) (live : t < blocks)
    (fit : endAddress L < 2 ^ w) (one : 1 < 2 ^ w) :
    let p := packed w start N
    levelStart L (cur) + 28 ≤ (p 1).val ∧ (p 5).val + (p 2).val ≤ levelStart L (cur + 1) := by
  intro p
  obtain ⟨span, next⟩ := space B base positions blocks t size live fit
  obtain ⟨_, owner, count, _, _, row⟩ := packed_values (span.trans_lt next) one
  rw [show p = packed w start N from rfl, owner, count, row]
  have header : levelHeaderWords L = 66 := rfl
  constructor
  · unfold tableBase arrayBase incidenceStart; omega
  · omega

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeadReads (field)

/-- The native singleton-row run together with the reads of its physical planner. -/
theorem raw (N : ℕ) (m : Memory w) (entry : LevelFields.Entry L (first) pub st m)
    (room : levelStart L (cur) + 66 ≤ 2 ^ w) (fit : start + 3 * N < 2 ^ w)
    (count : (LevelFields.sites S.steps).eval pub st m = (N : Word w))
    (arena : (BlockProgram.arena B S.steps 4).eval pub st m = (start : Word w)) :
    Window.Raw (A := scr) L base t 13 V m (log (packed w start N) 0 N) := by
  let p := packed w start N
  have args : (fun j => ((V).params j).eval pub st m) = bank p := by
    funext j
    fin_cases j
    · exact arena
    · change (BlockProgram.arena B S.steps 4).eval pub st m +
        (LevelFields.sites S.steps).eval pub st m = ((start + N : ℕ) : Word w)
      rw [arena, count, Nat.cast_add]
    · change (BlockProgram.arena B S.steps 4).eval pub st m +
        (2 : Word w) * (LevelFields.sites S.steps).eval pub st m =
        ((start + 2 * N : ℕ) : Word w)
      rw [arena, count, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have ss : (V).stop.eval pub st m = (N : Word w) := count
  have rs := packed_log_access fit (Nat.zero_add N).le
  have low : H ≤ start := (levelStart_mono L (Nat.zero_le (cur))).trans (by
    unfold tableBase arrayBase incidenceStart; omega)
  have fuel : HeaderPacket.Run L pub st V m (log p 0 N) 13 (List.replicate N []) := by
    refine ⟨by decide, ?_, ?_, fun a v hv => (rs.1 a v hv).elim,
      fun a v hv => low.trans (rs.2 a v hv).1⟩
    · dsimp only
      rw [args]
      exact run p 0 N m
    · rw [ss]
      change Progress (N : Word w) ((0 : ℕ) : Word w) _
      simpa only [Nat.zero_add] using log_progress p 0 N (by omega)
  have sites : (LevelFields.sites S.steps).ReadsFrom D pub st m :=
    ⟨field entry room 0 (by decide),
      field entry room 2 (by decide)⟩
  have table : (BlockProgram.arena B S.steps 4).ReadsFrom D pub st m :=
    field entry room 64 (by decide)
  refine ⟨13, List.replicate N [], le_rfl, fuel, ⟨trivial, sites, ?_⟩⟩
  intro j
  fin_cases j
  · exact table
  · exact ⟨table, sites⟩
  · exact ⟨table, trivial, sites⟩

variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable (X : State S.portExponent (S.portExponent + g))
variable (c : Compression.Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "level" => selectedLevel B f hf X c sel
local notation "heads" => PortRefresh.TraversalHeaders.HeadBank
local notation "data" => packed w start X.positions
local notation "trace" => log data 0 X.positions

/-- Metadata offsets six through eleven name the six words of the
physical preimage directory, in the order used by the DFS handler. -/
theorem metadata_values (m : Memory w) (dH : ℕ)
    (entry : LevelFields.Entry L (first) pub st m)
    (header : LevelFields.Published L (cur) level dH m)
    (pointers : heads L (cur) (level).oldSlots m)
    (room : levelStart L (cur) + 66 ≤ 2 ^ w) :
    let vals := BlockMetadata.fieldExprs (L).shape S.steps B.recordLimit (slotDegree S)
      (.refresh S.steps (BlockProgram.arena B S.steps 4))
    let ev := fun j : Fin 12 => (vals j).eval pub st m
    ev 6 = data 0 ∧ ev 7 = data 2 ∧ ev 8 = data 1 ∧ ev 9 = data 3 ∧ ev 10 = data 5 ∧
      ev 11 = data 4 := by
  intro vals ev
  have n := (LevelFields.eval_dimensions entry header).1
  have a : (BlockProgram.arena B S.steps 4).eval pub st m = (start : Word w) :=
    (LevelFields.eval_scalar entry S.steps 64 (by omega)).trans (pointers.tables (4 : Fin 6))
  refine ⟨n, n, a, ?_, ?_, rfl⟩
  · change (BlockProgram.arena B S.steps 4).eval pub st m +
      (LevelFields.sites S.steps).eval pub st m = ((start + X.positions : ℕ) : Word w)
    rw [a, n, Nat.cast_add]
  · change (BlockProgram.arena B S.steps 4).eval pub st m +
      (LevelFields.sites S.steps).eval pub st m + (LevelFields.sites S.steps).eval pub st m =
      ((start + 2 * X.positions : ℕ) : Word w)
    rw [a, n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- The online group uses the complete native scan. In its output memory the
traversal can read the chosen term's directory with the exact packed bases.
The frame states which cells are available to every subsequent group. -/
theorem install (cap : ℕ) (m : Memory w) (live : t < blocks) (size : X.positions ≤ positions)
    (fit : endAddress L < 2 ^ w) (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m (pub 1 - 1).val = (levelWords L : Word w)) (clock : scanCap scr 13 ≤ cap)
    (dH : ℕ) (header : LevelFields.Published L (cur) level dH m)
    (pointers : heads L (cur) (level).oldSlots m) :
    ∃ ps : List (SourceOnline.Packet scr w),
      Group scr L base cap ((scr).initial.length + t * (scr).block.length + (W).before.length)
        (directoryRows L) m ps ∧
      ps.map (fun p => p.stage.phase) = (W).indices ∧
      ps.flatMap SourceWalk.Packet.reports = trace ∧
      (∃ dir : LevelDirectory level (post m ps) (levelStart L (cur + 1)),
        dir.pub = data) ∧
      LevelFields.Published L (cur) level dH (post m ps) ∧
      heads L (cur) (level).oldSlots (post m ps) ∧
      (∀ x, x < start ∨ start + 3 * X.positions ≤ x → post m ps x = m x) := by
  obtain ⟨endBound, nextFit⟩ := space B base positions blocks t size live fit
  have fit₃ := endBound.trans_lt nextFit
  have hdrFit := PublishedHeads.level_room B base positions blocks t S.steps live le_rfl fit
  have entry : LevelFields.Entry L (first) pub st m := ⟨rfl, pitch⟩
  have sites := (LevelFields.eval_dimensions entry header).1
  have arena : (BlockProgram.arena B S.steps 4).eval pub st m = (start : Word w) :=
    (LevelFields.eval_scalar entry S.steps 64 (by omega)).trans (pointers.tables (4 : Fin 6))
  have rawRun := raw B base positions blocks t X.positions m entry hdrFit fit₃ sites arena
  have rawWalk : SourceWalk (Window.Raw (A := scr) L base t 13) [V] m trace := by
    simpa only [List.append_nil] using SourceWalk.next rawRun (SourceWalk.done _)
  have budgets (j : Fin (scr).size) :
      ((scr).plan.recipes j).2.code.length + 1 + 2 * Online.N (scr).size (scr).size + 5 ≤ cap ∧
      13 + 3 + 4 * (((scr).catalog j).params + 1) + 2 * Online.N (scr).size (scr).size + 5 ≤
        cap := by
    let p := HeaderPacket.attach scr j pub st m 13 (List.replicate X.positions [])
    exact SourceOnline.scanCap_clocks (p := ⟨p, m, []⟩) 13 le_rfl clock
  obtain ⟨ps, group, phases, logs⟩ := (W).group L base t rfl rfl
    ((levelStart_mono L (Nat.zero_le (L).levels)).trans_lt fit) cap 13 m trace rawWalk rows pitch
    (PublishedHeads.windowLive B base positions blocks t W live)
    (fun j _ => (budgets j).1) (fun j _ => (budgets j).2)
  have same : post m ps = after m (eventLog trace) := by rw [post, logs]
  have access := packed_log_access fit₃ (Nat.zero_add X.positions).le
  have frame (x : ℕ) (outside : x < start ∨ start + 3 * X.positions ≤ x) :
      post m ps x = m x := by
    rw [same]
    exact after_outside _ access.2 (by omega)
  have old (n : ℕ) (hn : n < levelHeaderWords L) :
      post m ps (levelStart L (cur) + n) = m (levelStart L (cur) + n) := by
    apply frame _ (.inl ?_)
    unfold tableBase arrayBase incidenceStart; omega
  have len : levelHeaderWords L = 66 := rfl
  have kept : LevelFields.Published L (cur) level dH (post m ps) :=
    ⟨header.room, (old 0 (by omega)).trans header.vertices, (old 1 (by omega)).trans header.degree,
      (old 2 (by omega)).trans header.lanes, (old 3 (by omega)).trans header.residual,
      (old 4 (by omega)).trans header.nextDegree, (old 5 (by omega)).trans header.expander⟩
  refine ⟨ps, group, phases, logs, ?_, kept, pointers.keep old, frame⟩
  rw [same]
  have one : 1 < 2 ^ w := by omega
  obtain ⟨h₀, _, h₂, _, h₄, h₅⟩ := packed_values fit₃ one
  exact ⟨directory f hf X c sel data m (levelStart L (cur + 1)) (packed_regions fit₃) h₀ h₂ h₄
    (by rw [h₅, h₂]; omega), rfl⟩

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Traversal geometry after the final refresh publications

The placement scan fills table four before the metadata workers publish the
argument arena and stride. The final term and successor pointer publications
write offsets 36 through 40, disjoint from every traversal geometry field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPlacement

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule PortRefresh.TraversalHeaders
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t : ℕ)
variable (f : B.Entry → R) (hf : B.IsSolution f) (X : State S.portExponent (S.portExponent+g))
variable (c : Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => (first) + S.steps
local notation "head" => levelStart L (cur)
local notation "start" => tableBase L (cur) (4 : Fin 6)
local notation "level" => selectedLevel B f hf X c sel

open _root_.OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement (space)

/-- Read back the actual metadata burst after its singleton placement scan.
The scan preserves the startup length word and the successor header bank. -/
theorem metadata_geometry {m mid : Memory w} {rs : List (Report w)} {n newRows dH : ℕ}
    (published : BlockMetadata.Published B base positions blocks t S.steps .refresh
      (BlockMetadata.refreshFields B) mid X.positions rs)
    (live : t < blocks) (size : X.positions ≤ positions) (fit : endAddress L < 2^w)
    (rows : mid (pt).rows.val = (directoryRows L : Word w))
    (pitch : mid ((pt).directory-1).val = (levelWords L : Word w))
    (old : LevelFields.Published L (cur) level dH mid)
    (oldBank : HeadBank L (cur) (level).oldSlots mid)
    (frame : ∀ x, x < start ∨ start+3*X.positions ≤ x → mid x = m x)
    (length : m (levelStart L 0+29) = (n : Word w))
    (new : HeadBank L (cur+1) newRows m) :
    Geometry (Fintype.card X.Base) g head (levelStart L (cur+1)) (arrayBase L (cur))
      ⟨n, PairSimulation.NodeArguments.frameStride (slotDegree S) n⟩
      (packedIncidence L w (cur) (level).oldSlots) (packedIncidence L w (cur+1) newRows)
      (after mid (eventLog rs)) := by
  have upto := (space B base positions blocks t size live fit).1
  have lower := levelStart_mono L (Nat.zero_le (cur))
  have headerLen : levelHeaderWords L = 66 := rfl
  have before : head + 66 ≤ start := by unfold tableBase arrayBase incidenceStart; omega
  have saved := (frame _ (.inl (by omega : levelStart L 0+29 < start))).trans length
  have bank := new.keep (m' := mid) (fun i _ => frame _ (.inr (upto.trans (Nat.le_add_right ..))))
  let entry : LevelFields.Entry L (first) (pt).data (levelStart L (first) : Word w) mid := ⟨rfl,pitch⟩
  have native := BlockMetadata.Published.refresh_geometry B level base positions blocks t published
    live fit rows pitch (LevelFields.eval_dimensions entry old).1 saved old oldBank
    (by simpa only [← Nat.add_assoc] using bank)
  simpa only [← Nat.add_assoc] using native

end CompressorRecords.RefreshPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledTail
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {g : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g)) (m : Memory w)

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

end CompressorRecords.ShrinkScheduledTail

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildPublishedDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The child decoder's directory in the published DFS level

The retained row base occupies scalar 14. The metadata writer publishes the
row stride, old degree, argument arena and stride, inverse-incidence pointer
and width pointer in scalars 15 through 20. These seven consecutive words
are the operand bank read by the native child header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildScan

open BurstRAM CompressorRecords BlockMetadata
open scoped Fin.CommRing

variable {w : ℕ}

/-- The first six metadata operands after the retained row pointer are the
six remaining words consumed by the child decoder. -/
theorem directory_of_payload (m : Memory w) (a older cap slots n oldSites head : ℕ)
    (T : IncidenceDirectory w) (placement : Placement) (fit : head + 20 < 2 ^ w)
    (start : m (head + 14) = (older : Word w))
    (published : ∀ j : Fin 12, m (head + 15 + j.val) =
      (payload cap slots (2 ^ a) n T.actualIn.val T.width.val oldSites placement j : Word w)) :
    (directory a older cap ⟨n, frameStride slots n⟩ T).Stored m ((head : Word w) + 14) := by
  intro j
  rw [field_address head fit j]
  cases j using Fin.cases with
  | zero => exact start
  | succ j =>
    have h := published (j.castAdd 6)
    change m (head + 15 + j.val) = _ at h
    rw [show head + 14 + j.succ.val = head + 15 + j.val by simp only [Fin.val_succ]; omega, h]
    fin_cases j <;> simp [payload, directory, ChildHeader.Fields.words]

open DescriptorSpace TraversalRoles

end PairSimulation.NodeArguments.ChildScan

namespace CompressorRecords.BlockMetadata

open BurstRAM Compression DescriptorSpace BlockPlanner Schedule ShrinkBlockInputs
open PairSimulation.NodeArguments PairSimulation.NodeArguments.ChildScan
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
  (base : Word w) (positions blocks t : ℕ)

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Ports.data pt
local notation "first" => Script.levelsPerBlock scr * t
local notation "st" => (levelStart L first : Word w)

private theorem Published.keeps_row_base {step oldSites : ℕ} {role : Role} {fields : Fields}
    {m : Memory w} {rs : List (Report w)}
    (P : Published B base positions blocks t step role fields m oldSites rs) :
    after m (eventLog rs) (levelStart L (first + step) + 14) =
      m (levelStart L (first + step) + 14) := by
  have next : levelStart L (first + (step + 1)) = levelStart L (first + step) + levelWords L := by
    unfold levelStart
    ring
  have wide : 66 ≤ levelWords L := by
    have h : levelHeaderWords L = 66 := rfl
    simp only [levelWords, h]
    omega
  exact P.outside _ (Or.inl (by omega)) (by rw [next]; omega) (by rw [next]; omega)

section Refresh

variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
  (Y : State S.portExponent (S.portExponent + g))
  (c : Compression.Refresh.DyadicRefreshChoice Y S.graph (Nat.two_pow_pos _)
    (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "lev" => RefreshPlacement.selectedLevel B f hf Y c sel
local notation "cur" => first + S.steps
local notation "here" => levelStart L cur
local notation "U" => packedIncidence L w cur (SelectedLevel.oldSlots lev)

/-- At a refresh the same seven words describe the unique older child. The
degree comes from the selected refresh scalar, and the two incidence bases
come from its packed old-level head bank. -/
theorem Published.refresh_child_directory {m : Memory w} {rs : List (Report w)} {dH : ℕ}
    (P : Published B base positions blocks t S.steps .refresh (refreshFields B) m Y.positions rs)
    (entry : LevelFields.Entry L first pub st m)
    (scalars : LevelFields.Published L cur lev dH m)
    (pointers : PortRefresh.TraversalHeaders.HeadBank L cur (lev).oldSlots m)
    (room : here + 66 ≤ 2 ^ w) (rows : m (pt).rows.val = (directoryRows L : Word w))
    (n older : ℕ) (nCell : m (levelStart L 0 + 29) = (n : Word w))
    (rowBase : m (here + 14) = (older : Word w)) :
    (directory S.portExponent older B.recordLimit ⟨n, frameStride (slotDegree S) n⟩ U).Stored
      (after m (eventLog rs)) ((here : Word w) + 14) := by
  let table := tableBase L cur (4 : Fin 6)
  let place : Placement := ⟨Y.positions, table, table + Y.positions, table + 2 * Y.positions, 1⟩
  obtain ⟨_, count, owner, counts, ids, cap⟩ :=
    RefreshPlacement.metadata_values B base positions blocks t f hf Y c sel m dH
      entry scalars pointers room
  have placed : place.reads (refreshFields B) pub st m := ⟨count, owner, counts, ids, cap⟩
  have firstHead := BlockHeaderPlan.firstHeader_eval L base m st (Fin.cast_val_eq_self _).symm rows
  have early := levelStart_mono L (Nat.zero_le (cur))
  have degree := (LevelFields.eval_scalar entry S.steps 1 (by omega)).trans scalars.degree
  have col (q : Fin 6) : (LevelFields.incidence (L).shape S.steps q).eval pub st m =
      ((U).column q).val := by
    rw [LevelFields.eval_incidence entry, packed_column]
    · exact (pointers.incidence q).trans (Fin.cast_val_eq_self _).symm
    · change here + 54 + q.val < 2 ^ w
      have := q.isLt
      omega
  apply directory_of_payload _ _ _ _ _ _ Y.positions _ _ place (by omega)
  · exact (P.keeps_row_base B base positions blocks t).trans rowBase
  · intro j
    exact (P.payload j).trans (field_values B.recordLimit (slotDegree S) (refreshFields B)
      place firstHead (by omega) nCell degree (LevelFields.eval_dimensions entry scalars).1
      (col 4) (col 5) placed j)

end Refresh

end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedChildDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The seven child-scan operands at a selected level

The child decoder reads its old-level directory in one contiguous block
at scalar 14. The following six scalar words come from the pass metadata
packet. Its first word is the carried DFS base, supplied at traversal by
the chronological directory history.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedChildDirectory

open BurstRAM Compression DescriptorSpace PairSimulation.NodeArguments PairSimulation.NodeArguments.ChildScan
open BlockPlanner Schedule
open scoped Fin.CommRing

variable {w a g : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (L : Layout) (i n : ℕ) (X : State a g) (m : Memory w)

variable {B L i n X m} {out : Memory w}

open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments.ChildScan (field_address)

variable {workspace : Word w} {positions blocks t : ℕ}
local notation "prog" => BlockProgram.script B
local notation "layout" => BlockProgram.layout B workspace.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) workspace
local notation "pub" => Ports.data pt
local notation "first" => Script.levelsPerBlock prog*t
local notation "st" => (levelStart layout first : Word w)

private theorem layout_width : 20 < levelWords layout := by
  change 20 < 66+_+_
  omega

open _root_.OAI.Computability.VPVNP.CompressorRecords (BlockMetadata.Published.keeps_row_base)

section Refresh

variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable {r : ℕ} (Y : State S.portExponent (S.portExponent+r))
variable (c : Refresh.DyadicRefreshChoice Y S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (bits : List Bool)
local notation "lev" => RefreshPlacement.selectedLevel B f hf Y c bits
local notation "cur" => first+S.steps

/-- The selected refresh metadata writer publishes the same child operand
bank for its singleton placement. -/
theorem Stored.of_refresh {rs : List (Report w)} {dH : ℕ}
    (p : BlockMetadata.Published B workspace positions blocks t S.steps .refresh (BlockMetadata.refreshFields B)
      m Y.positions rs)
    (entry : LevelFields.Entry layout first pub st m)
    (header : LevelFields.Published layout cur lev dH m)
    (pointers : PortRefresh.TraversalHeaders.HeadBank layout cur (lev).oldSlots m)
    (room : levelStart layout cur+66 ≤ 2^w) (rows : m (pt).rows.val = (directoryRows layout : Word w))
    (nCell : m (levelStart layout 0+29) = (n : Word w)) :
    Stored B layout cur n Y (after m (eventLog rs)) := by
  refine ⟨by omega,layout_width,fun older rowBase => ?_⟩
  apply p.refresh_child_directory B workspace positions blocks t f hf Y c bits entry header pointers room rows n older nCell
  exact (BlockMetadata.Published.keeps_row_base B workspace positions blocks t p).symm.trans rowBase

end Refresh
end CompressorRecords.SelectedChildDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedDirectoryEmission
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native metadata publications for selected directory histories

The preimage worker supplies the arrays in the incoming memory. The
metadata worker leaves these arrays intact and installs the five directory
operands and the next state's DFS header. Later term-head publishers can
extend the emission by preserving precisely those cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedDirectoryHistory

open BurstRAM Compression DescriptorSpace PairSimulation.TraversalRows
open BlockPlanner PhaseRecipe Schedule
open scoped Fin.CommRing

variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable {B : S.Templates} {f : B.Entry → A} {hf : B.IsSolution f} {v : SelectedLevel B f hf}
variable {L : Layout} {i : ℕ} {m m₀ out out' : Memory w}

variable {workspace : Word w} {positions blocks t step : ℕ} {fields : BlockMetadata.Fields}
variable {rs : List (Report w)}
local notation "plan" => BlockProgram.script B
local notation "layout" => BlockProgram.layout B workspace.val positions blocks
local notation "first" => Script.levelsPerBlock plan*t
local notation "cur" => first+step
local notation "head" => levelStart layout cur
local notation "pub" => Ports.data (Workspace.ports (arity (Script.catalog plan)) workspace)
local notation "state" => (levelStart layout first : Word w)

/-- The native writer evaluates the field bank in the metadata input memory
and publishes all five traversal operands with their exact word values. -/
theorem placement_words {bank : Fin 6 → Word w} {oldSites : ℕ} {role : BlockMetadata.Role}
    (p : BlockMetadata.Published B workspace positions blocks t step role fields m oldSites rs)
    (values : PlacementWords (fun j =>
      (BlockMetadata.fieldExprs (layout).shape step B.recordLimit (slotDegree S) fields j).eval pub state m) bank) :
    PlacementWords (fun j => after m (eventLog rs) (head+15+j.val)) bank := by
  obtain ⟨a,b,c,d,e⟩ := values
  exact ⟨(p.payload 6).trans a,(p.payload 7).trans b,(p.payload 9).trans c,
    (p.payload 10).trans d,(p.payload 11).trans e⟩

end CompressorRecords.SelectedDirectoryHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementEmission
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The directory and pointers emitted by the refresh

The placement, DFS metadata and two pointer publications run consecutively.
The ordered singleton rows, their five traversal fields and the native term
table are all read from the final packet memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshPlacement

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule PhaseRecipe SourceOnline
open SelectedDirectoryHistory PairSimulation.TraversalRows SourceTransport
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t cap : ℕ)
variable (f : B.Entry → R) (hf : B.IsSolution f) (X : State S.portExponent (S.portExponent + g))
variable (c : Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => (first) + S.steps
local notation "head" => levelStart L (cur)
local notation "nextHead" => levelStart L (cur + 1)
local notation "st" => (levelStart L (first) : Word w)
local notation "start" => tableBase L (cur) (4 : Fin 6)
local notation "level" => selectedLevel B f hf X c sel
local notation "data" => packed w start X.positions
local notation "W₃" => BlockGroups.refresh B 3
local notation "W₄" => BlockGroups.refresh B 4
local notation "W₅" => BlockGroups.refresh B 5
local notation "off" => List.length (Script.initial scr) + t * List.length (Script.block scr)

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledTail (metaTapes)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement (space)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PublishedHeads (offset_length)

private theorem offsets :
    (W₄).before.length = (W₃).before.length + 1 ∧
      (W₅).before.length = (W₄).before.length + 3 := by
  have len := BlockGroups.refreshParts_length B
  have h := offset_length (BlockGroups.refreshParts B) 3 (by rw [len]; decide)
  have k := offset_length (BlockGroups.refreshParts B) 4 (by rw [len]; decide)
  have one : ((BlockGroups.refreshParts B)[3]'(by rw [len]; decide)).length = 1 := rfl
  have three : ((BlockGroups.refreshParts B)[4]'(by rw [len]; decide)).length = 3 := rfl
  rw [one] at h
  rw [three] at k
  constructor
  · rw [BlockGroups.refresh_offset, BlockGroups.refresh_offset, Nat.add_assoc]
    exact congrArg (Nat.add _) h
  · rw [BlockGroups.refresh_offset, BlockGroups.refresh_offset, Nat.add_assoc]
    exact congrArg (Nat.add _) k

private theorem head_span : head + 66 ≤ start ∧ head + 66 ≤ nextHead := by
  have len : levelHeaderWords L = 66 := rfl
  have lo : head + 66 ≤ start := by unfold tableBase arrayBase incidenceStart; omega
  exact ⟨lo, lo.trans ((Nat.le_add_right ..).trans (tableEnd_le_nextLevel L (cur) (4 : Fin 6)))⟩

private theorem placement_tapes (p : Fin 6 → Word w) (k n : ℕ) :
    branchPaths (log p k n) = List.replicate n [] := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change [] :: branchPaths (log p (k + 1) n) = _
    rw [ih, List.replicate_succ]

set_option maxHeartbeats 850000 in
-- Matching the actual calendar windows compares the full compiled packet types.
/-- Run the selected singleton-directory scan immediately followed by the
three metadata publications, and identify the directory at their common output. -/
theorem install_metadata_oai (m : Memory w) (live : t < blocks) (size : X.positions ≤ positions)
    (fit : endAddress L < 2 ^ w) (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m (pub 1 - 1).val = (levelWords L : Word w)) (clock : scanCap scr 42 ≤ cap)
    (dH : ℕ) (header : LevelFields.Published L (cur) level dH m)
    (pointers : PortRefresh.TraversalHeaders.HeadBank L (cur) (level).oldSlots m) :
    ∃ ps, MetadataResult B base positions blocks t cap f hf X c sel m ps := by
  have cap13 : scanCap scr 13 ≤ cap := by unfold scanCap at clock ⊢; omega
  obtain ⟨ps, group₃, phase₃, log₃, ⟨dir, bank⟩, old, cols, frame₃⟩ :=
    install B base positions blocks t f hf X c sel cap m live size fit rows pitch cap13
      dH header pointers
  let mid := post m ps
  have span := head_span B base positions blocks t
  have low := (levelStart_mono L (Nat.zero_le (cur)))
  have ctl := Window.lowCells (A := scr) L base rfl rfl
    ((levelStart_mono L (Nat.zero_le (L).levels)).trans_lt fit)
  have nr := (frame₃ _ (.inl (ctl.1.trans_le (by omega)))).trans rows
  have stride := (frame₃ _ (.inl (ctl.2.trans_le (by omega)))).trans pitch
  have entry : LevelFields.Entry L (first) pub st mid := ⟨rfl, stride⟩
  obtain ⟨qs, group₄, phase₄, published⟩ :=
    BlockMetadata.refresh_group B base positions blocks t cap mid live fit nr stride clock
      X.positions (LevelFields.eval_dimensions entry old).1
  have room := PublishedHeads.level_room B base positions blocks t S.steps live le_rfl fit
  obtain ⟨h₀, h₂, _, h₃, h₅, h₄⟩ :=
    metadata_values B base positions blocks t f hf X c sel mid dH entry old cols room
  have vals := SelectedDirectoryHistory.placement_words published
    (bank ▸ ⟨h₀, h₂, h₃, h₅, h₄⟩ :
      PlacementWords (fun j => (BlockMetadata.fieldExprs (L).shape S.steps B.recordLimit
        (slotDegree S) (BlockMetadata.refreshFields B) j).eval pub st mid) dir.pub)
  have lower := (packed_geometry B base positions blocks t X.positions size live fit
    (by omega)).1
  let e := Emission.ofPublished (v := level) published dir (bank ▸ lower) vals
  let e₀ := e.prepend (frame₃ _ (.inl (by omega))) (frame₃ _ (.inl (by omega)))
  have pubEq : e₀.dir.pub = data :=
    (Emission.prepend_pub e (frame₃ _ (.inl (by omega))) (frame₃ _ (.inl (by omega)))).trans
      ((Emission.ofPublished_pub (v := level) published dir (bank ▸ lower) vals).trans bank)
  have emits : ∃ e : Emission L (cur) level m
      (after mid (eventLog (qs.flatMap SourceWalk.Packet.reports))),
      e.dir.pub = data := ⟨e₀, pubEq⟩
  have len : ps.length = 1 := by
    have h := congrArg List.length phase₃
    simp only [List.length_map, Window.indices, List.length_ofFn] at h
    exact h.trans (by rfl)
  have index : off + (W₃).before.length + ps.length = off + (W₄).before.length := by
    rw [(offsets B).1, len, Nat.add_assoc]
  have afterEq : post m (ps ++ qs) = after mid (eventLog (qs.flatMap SourceWalk.Packet.reports)) :=
    post_append m ps qs
  refine ⟨ps ++ qs, ?_⟩
  constructor
  · apply group₃.append
    change SourceOnline.Group scr L base cap (off + (W₃).before.length + ps.length)
      (directoryRows L) mid qs
    rw [index]; exact group₄
  · rw [List.map_append, phase₃, phase₄]; rfl
  · rw [List.flatMap_append, RAMBuckets.cost_append, log₃, published.charge,
      (cost data 0 X.positions).2.1]
  · rw [afterEq]; exact emits
  · rw [afterEq]; exact published.payload 0
  · intro n newRows hlen bankNext
    rw [afterEq]
    exact metadata_geometry B base positions blocks t f hf X c sel published live size fit
      nr stride old cols frame₃ hlen bankNext
  · intro n hlen
    rw [afterEq]
    exact SelectedChildDirectory.Stored.of_refresh f hf X c sel published entry old cols room nr
      ((frame₃ _ (.inl (by omega))).trans hlen)
  · have mb := metaTapes published.source
    rw [published.length] at mb
    rw [List.flatMap_append, PublishedHeads.chronological_tapes _ _ group₃.chronological,
      PublishedHeads.chronological_tapes _ _ group₄.chronological, log₃, placement_tapes, mb,
      List.replicate_add]
  · rintro x ⟨hs, hh, hn, hr⟩
    rw [afterEq]
    have hx := published.outside x hh (by rwa [← Nat.add_assoc]) (by rwa [← Nat.add_assoc])
    exact hx.trans (frame₃ x hs)

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement.install_metadata_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement.install_metadata_oai.{u_1, u_2}
