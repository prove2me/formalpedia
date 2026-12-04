-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.SelectedTailPackets.selected_group
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:52:26.014166+00:00
-- url     : https://prove2.me/submissions/0635e3f9-1132-4804-b9b0-3e4cdb49a31d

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
import Definitions.hex_a5.hex_ee.Def_OAIQ684E018
import Definitions.hex_e2.hex_fa.Def_OAIQ684E037
import Theorems.hex_b0.hex_65.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockProgram_directory_rows
import Theorems.hex_00.hex_11.Thm_OAI_Computability_VPVNP_CompressorRecords_SourceOnline_Group_append

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the placement array into local preimage lists

In the third scan of Appendix E, the selected layout has assigned each old site to one
new owner. Visit the old sites in index order. One fixed RAM call reads the selected
owner, appends the old site's index to that owner's bounded list, and returns the next
old index in the persistent state. The call rejects a malformed owner or an exhausted
row. The local traversal of §13 then has all immediate preimages in directly addressed
order, even when the same old vertex supplied several distinct motif roles.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem collectPreimage_trace (pub : Fin 6 → Word w) (i : Word w) (regs : Regs w 7)
    (mem : Memory w) (hi : i < pub 0) (ho : ownerAt pub mem i < pub 2)
    (hcap : mem (countAt pub (ownerAt pub mem i)).val < pub 4) :
    ∃ rs, trace pub i collectPreimage regs mem =
      some (collectEvents pub mem i, rs, collectUpdate pub mem i) ∧ rs 3 = i + 1 := by
  unfold ownerAt countAt at *
  simp (config := { decide := true }) [collectPreimage, prepareRow, appendRecord, trace,
    Op.effect, BinaryOp.eval, Function.update, hi, ho, hcap, collectEvents, collectUpdate,
    ownerAt, countAt, rowAt]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem collectPreimage_invalid (pub : Fin 6 → Word w) (i : Word w) (regs : Regs w 7)
    (mem : Memory w) (h : ¬(i < pub 0 ∧ ownerAt pub mem i < pub 2 ∧
      mem (countAt pub (ownerAt pub mem i)).val < pub 4)) :
    trace pub i collectPreimage regs mem = none := by
  unfold ownerAt countAt at h
  by_cases hi : i < pub 0 <;>
    by_cases ho : mem (pub 1 + i).val < pub 2 <;>
    simp (config := { decide := true }) [collectPreimage, prepareRow, appendRecord, trace,
      Op.effect, BinaryOp.eval, Function.update, hi, ho] at h ⊢
  simp [not_lt_of_ge h]

/-- A scan visit through the fixed native table, starting with zeroed private state. -/
theorem collectPreimage_native (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w)
    (hi : i < pub 0) (ho : ownerAt pub mem i < pub 2)
    (hcap : mem (countAt pub (ownerAt pub mem i)).val < pub 4) :
    let M := (template collectPreimage 3).instantiate w pub
    execute M.program 23 (M.program.start i) mem [] =
      some ⟨collectEvents pub mem i, some (i + 1)⟩ := by
  obtain ⟨rs, ht, hrs⟩ := collectPreimage_trace pub i (fun _ => 0) mem hi ho hcap
  let M := (template collectPreimage 3).instantiate w pub
  change execute M.program (1 + collectPreimage.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hrs]

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numeric addresses in the shrinking placement pass

An old position is scanned in base, color-mask, slot-label, tag, residual-lane order.
The four directory reads are the base color, base offset, base slot mate, and its
displacement. The low tag and lane fields are kept together when the offset and the
base displacement are applied. This computes both possible layout owners even when
the two endpoints are thin.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Shrink

open Compression

private theorem join_div (g x : ℕ) {y : ℕ} (hy : y < 2 ^ g) : join g x y / 2 ^ g = x := by
  rw [join, Nat.mul_comm x, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hy, Nat.add_zero]

private theorem join_mod (g x : ℕ) {y : ℕ} (hy : y < 2 ^ g) : join g x y % 2 ^ g = y :=
  Nat.mul_add_mod_of_lt hy

private theorem join_lt {g j x y : ℕ} (hx : x < 2^j) (hy : y < 2^g) :
    join g x y < 2 ^ (j+g) := by
  rw [join, pow_add]
  calc
    x * 2^g + y < x * 2^g + 2^g := by omega
    _ = (x+1)*2^g := by ring
    _ ≤ 2^j*2^g := Nat.mul_le_mul_right _ hx

theorem decode_join (a c l b u h low : ℕ) (hu : u < 2^c) (hh : h < 2^a) (hl : low < 2^l) :
    decode a c l (join l (join a (join c b u) h) low) = ⟨b,u,h,low⟩ := by
  simp [decode, join_div _ _ hu, join_div _ _ hh, join_div _ _ hl,
    join_mod _ _ hu, join_mod _ _ hh, join_mod _ _ hl]

variable {V : Type} {n a g : ℕ}

theorem decode_oldNumber (order : V ≃ Fin n) (x : Old V a g) :
    decode a (colors a) (J a+g) (oldNumber order x) =
      ⟨(order x.1.1).val, (bitWordFinEquiv (colors a) x.2.1).val,
       (bitWordFinEquiv a x.2.2).val, lowNumber x.1.2⟩ :=
  decode_join _ _ _ _ _ _ _ (Fin.isLt _) (Fin.isLt _) (join_lt (Fin.isLt _) (Fin.isLt _))

end CompressorRecords.Shrink

end VPVNP
end Computability
end OAI
end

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native computation of shrinking placement rows

Scan old positions in their original order. Four reads recover the greedy color and
offset and the selected outgoing base slot's mate and shift. The resulting four
columns give the layout owner, the thickness bit, the assigned bundle's outgoing
index, and its target site. The bundle's source site is the quotient of its index by
the degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private theorem visit_trace (p : Fin 14 → Word w) (m : Memory w) (i : Word w) (rs : Regs w 24) :
    ∃ rs', trace p i visit rs m = some (events p m i, rs', store p m i (outputs p m i)) ∧
      rs' 0 = i+1 := by
  simp (config := {decide := true}) [visit, trace, Op.effect, Function.update, BinaryOp.eval,
    events, outputs, readColumns, decode, baseArc, select, div, mod, xor, store]
  repeat' apply And.intro
  all_goals rfl

/-- One deterministic burst builds all four output columns and advances the old-site cursor. -/
theorem visit_native (p : Fin 14 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 65 (M.program.start i) m [] = some ⟨events p m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hr⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate w p
  change execute M.program (1 + visit.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hr]

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePreparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the interval-scan workspace

The workspace consists, in order, of two totals, two incidence-count arrays
and two field-start arrays. A single clearing sweep initializes both totals
and both count arrays. Two prefix sweeps then produce the starts from the
original external width arrays. The pair records begin immediately after this
workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem clearVisit_native (base i : Word w) (mem : Memory w) :
    let M := (template clearOps 0).instantiate w (fun _ => base)
    execute M.program 8 (M.program.start i) mem [] = some (clearReport base i) := by
  let M := (template clearOps 0).instantiate w (fun _ => base)
  change execute M.program (1 + clearOps.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace]
  simp (config := { decide := true }) [clearOps, trace, Op.effect, BinaryOp.eval,
    Function.update, clearReport]
  rfl

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The persistent cursor and memory frame of the preimage pass

Every successful call checks the owner and the current row length before its two
writes. Thus a scan in one descriptor level preserves other levels' tables, even
when the initial contents of the latter are arbitrary. The persistent cursor
advances once per call, including in a partial scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem collectPreimage_reject (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w)
    (bad : ¬ (i < pub 0 ∧ ownerAt pub mem i < pub 2 ∧ mem (countAt pub (ownerAt pub mem i)).val < pub 4)) :
    let M := (template collectPreimage 3).instantiate w pub
    execute M.program 23 (M.program.start i) mem [] = none := by
  change execute ((template collectPreimage 3).instantiate w pub).program (1 + collectPreimage.length)
    ⟨_, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace, collectPreimage_invalid pub i _ mem bad]
  rfl

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact bundle keys from the native classifier

An old physical site ends in a tag and a residual lane. Successive word
quotients separate those digits without multiplying their radices in a word.
The old outgoing port is a further least-significant digit. The resulting
keys agree with the thick-fiber and motif numbering of the compressor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM Compression
open ShrinkRAM (div mod select)
open scoped Fin.CommRing

variable {w : ℕ}

private theorem of_val {x : Word w} {n : ℕ} (h : x.val = n) : x = (n : Word w) := by
  subst n
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt).symm

private theorem div_val (x y : Word w) : (div x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)

private theorem mod_val (x y : Word w) : (mod x y).val = x.val % y.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)

theorem decode_exact {p : Fin 11 → Word w} {a c j g B : ℕ}
    (hp : Params p a c j g B) (i : Word w) :
    let f := Shrink.decode a c (j+g) (i.val / 2^a)
    decode p i = ⟨(f.base : Word w), (f.low / 2^g : ℕ), (i.val % 2^a : ℕ),
      (f.mask : Word w), (f.slot : Word w)⟩ := by
  have q (x : ℕ) : x / 2^g / 2^j = x / 2^(j+g) := by
    rw [Nat.div_div_eq_div_mul, pow_add, Nat.mul_comm (2^j)]
  have t (x : ℕ) : x / 2^g % 2^j = x % 2^(j+g) / 2^g := by
    rw [pow_add, Nat.mod_mul_left_div_self]
  dsimp only [decode, Shrink.decode]
  congr 1 <;> apply of_val <;>
    simp only [div_val, mod_val, hp.degree, hp.residual, hp.tag, hp.mask, q, t]

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word correctness of the shrinking owner computation

The native directory arithmetic is carried out modulo the machine word size. Only
the low-field XOR and the color-bit test need a nonwrapping intermediate. Addresses
of the four inputs are taken in the actual external memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM Compression

variable {w : ℕ}

private theorem chunk_val {p : Fin 14 → Word w} {a c j g : ℕ} {layout : Bool}
    (h : Params p a c j g layout) : (p 1*p 0).val = 2^(j+g) := by
  rw [Fin.val_mul, h.tag, h.lane, ← pow_add, Nat.mod_eq_of_lt h.low_fit]

/-- Decode the fixed-width old position into its base, mask, slot and low lane. -/
theorem decode_exact {p : Fin 14 → Word w} {a c j g : ℕ} {layout : Bool}
    (h : Params p a c j g layout) (i : Word w) :
    let f := Shrink.decode a c (j+g) i.val
    decode p i = ⟨word w f.base,word w f.mask,word w f.slot,word w f.low⟩ := by
  unfold decode Shrink.decode
  simp only [div, mod, BinaryOp.eval, Fin.val_ofNat, h.degree, h.mask, chunk_val h]
  have h₁ := (Nat.div_le_self i.val (2^(j+g))).trans_lt i.isLt
  have h₂ := (Nat.div_le_self (i.val / 2^(j+g)) (2^a)).trans_lt h₁
  rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the classifier inputs from the two preceding directories

The first probe follows the actual outgoing column of the old state. The
quotient of its value is the site index of the destination in the completed
shrinking scan. The source quotient is the corresponding source site index.
Thus the five placement lookups address the rows of the two typed endpoints.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM Compression
open scoped Fin.CommRing

variable {w a g : ℕ}

/-- Reassembling the typed arc preserves its actual destination and incoming slot. -/
theorem input_target (X : State a (packingLaneBits a g)) (e : BundleKeys.OldArc X.Base a g) :
    packingInputEdges X.Base a g (X.packingData.actual e) =
      X.slots.actualGraph.target (packingInputEdges X.Base a g e) := by
  let A := packingArcEquiv X.Base a g
  obtain ⟨z, rfl⟩ := A.surjective e
  have pack (v : (X.Base × Fin (2^a)) × BitWord (packingLaneBits a g)) :
      packingInputEdges X.Base a g (A v) = ((v.1.1,v.2),v.1.2) :=
    (packingInputEdges X.Base a g).apply_symm_apply ((v.1.1,v.2),v.1.2)
  rw [orderedDyadicPacking_actual X.slots X.baseIndex z, pack, pack]
  rfl

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkPlacement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Four consecutive placement columns for a shrinking pass

The two short greedy columns are indexed by old base vertex. The mate and
shift columns are indexed by old base port. The output rectangles are
indexed by all old sites. These separate extents allow the four rectangles
to begin immediately after the old directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkPlacement

open BurstRAM Compression PrimedStackRAM ShrinkRAM

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w)
local notation "N" => Fintype.card X.Base
local notation "S" => N*2^(packingLaneBits a g)
local notation "C" => Shrink.colors a
local notation "J" => Shrink.J a

variable (color offset : Word w) (base : ℕ) (layout : Bool)
local notation "p" => bank X T color offset base layout

theorem params (room : stop X base < 2^w) : Params p a C J g layout := by
  have hsite : S < 2^w := by change base+4*S < _ at room; omega
  have hp : 2^(packingLaneBits a g) < 2^w := (Nat.le_mul_of_pos_left _ (Fintype.card_pos : 0 < N)).trans_lt hsite
  have fit (j : ℕ) (hj : j ≤ packingLaneBits a g) : 2^j < 2^w :=
    (Nat.pow_le_pow_right Nat.zero_lt_two hj).trans_lt hp
  have hg := fit g (by simp only [packingLaneBits]; omega)
  have hj := fit J (by simp only [packingLaneBits,Shrink.J]; omega)
  have hd := fit a (by simp only [packingLaneBits]; omega)
  have hc := fit C (by simp only [packingLaneBits,Shrink.colors]; omega)
  have hlow := fit (J+g) (by simp only [packingLaneBits,Shrink.J]; omega)
  have hc' := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hc
  have he : C-1 < 2^w := (Nat.sub_le ..).trans_lt (hc'.trans Nat.lt_two_pow_self)
  have h2 : 2 < 2^w := (Nat.pow_le_pow_right Nat.zero_lt_two (show 1 ≤ C by unfold Shrink.colors; omega)).trans_lt hc
  exact ⟨Nat.mod_eq_of_lt hg,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt he,
    rfl,hlow,by omega,h2⟩

end CompressorRecords.ShrinkPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical input to term selection at a shrinking level

Starting from the old incidence directory, run the two greedy assignments, a
preliminary layout, arc classification and ranking, width sorting, and both
prefix constructions. The preliminary layout places thin sites at their bundle
source. The thick-wire and CD assignments computed before term selection
depend only on the two thickness flags, the old slot, and the assigned bundle.

The report lists in the execution begin with the memory produced by their
predecessors. All counters needed by the list pass are explicitly cleared.
The original directory, the greedy colors and offsets, and the preliminary
placement records remain readable alongside the sorted AB and CD inputs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression PrimedStackRAM BundleKeys ShrinkRankSpace

variable {w a g : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "sh" => placementBank X T start

namespace Run

variable {X T start} {m : Memory w} (r : Run X T start m)

/-- Public parameters of the deterministic preliminary placement scan. -/
theorem bankParams (_r : Run X T start m) (room : stop X start < 2^w) :
    ShrinkRAM.Params sh a (Shrink.colors a) (Shrink.J a) g false := by
  have h := range_bounds X start
  exact ShrinkPlacement.params X T _ _ _ false (h.2.2.1.trans_lt (h.2.2.2.trans_lt room))

end Run

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleRoleIndex
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Converting the old source-port order to the role-record order

The shrink role table keeps the residual lane as its last digit. Its preceding
digits are the same normalized source-port key used to sort CD records.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleKeys

open Compression

variable {V : Type} {n a g : ℕ}
variable (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin n)

/-- Reindex every old actual wire, including thick wires and parallel padding. -/
theorem oldArcIndex_eq_key_lane (e : OldArc V a g) :
    (Slots.oldArcIndex (orderedDyadicPacking G order) order (bitWordFinEquiv (Shrink.J a))
      (bitWordFinEquiv g) e).val =
      keyAt order false e * 2^g + (bitWordFinEquiv g e.1.1.2.2).val := by
  rw [keyAt, Shrink.decode_oldNumber, numericKey]
  dsimp only
  have ht : Shrink.lowNumber (sourcePosition e).1.2 / 2^g =
      (bitWordFinEquiv (Shrink.J a) e.1.1.2.1).val := by
    unfold Shrink.lowNumber Shrink.join
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero]
    rfl
  rw [ht]
  let x := (order e.1.1.1).val
  let t := (bitWordFinEquiv (Shrink.J a) e.1.1.2.1).val
  let s := e.1.2.val
  let u := (bitWordFinEquiv (Shrink.colors a) e.2.1).val
  let h := (bitWordFinEquiv a e.2.2).val
  let v := (bitWordFinEquiv g e.1.1.2.2).val
  let d := 2^a
  let C := 2^(Shrink.colors a)
  let J := 2^(Shrink.J a)
  change v + 2^g * ((h+d*u)+C*d*s+d*(C*d)*t+J*(d*(C*d))*x) =
    ((((x*J+t)*d+s)*C+u)*d+h)*2^g+v
  ring

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing the selected roles of each old shrinking arc

The scan cursor uses the old physical outgoing-port order. The output record address
uses the old arc's absolute ID in the surviving-slot directory, which moves the tag
and port ahead of the mask and keeps the residual lane least significant. Read both
thickness bits, follow the thin C endpoint for A and B, and read the opposite
endpoint's chosen owner for D. All arcs have a CD indicator, including thick–thick
arcs that occupy unused addresses of the genuine slot range.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod select)
open scoped Fin.CommRing

variable {w : ℕ}

theorem visit_after (p : Fin 11 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) = store p m i := rfl

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private theorem visit_trace (p : Fin 11 → Word w) (m : Memory w) (i : Word w) (rs : Regs w 24) :
    ∃ rs', trace p i visit rs m = some (events p m i, rs', store p m i) ∧ rs' 0 = i+1 := by
  simp (config := {decide := true}) [visit, trace, Op.effect, Function.update, BinaryOp.eval,
    events, roles, address, endpoints, BundleRAM.decode, BundleRAM.sourceSite, BundleRAM.targetSite,
    div, mod, store]
  repeat' apply And.intro
  all_goals first | rfl | (norm_num1; rfl)

theorem visit_native (p : Fin 11 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 65 (M.program.start i) m [] = some ⟨events p m i,some (i+1)⟩ := by
  obtain ⟨rs, ht, hr⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate w p
  change execute M.program (1+visit.length) ⟨M.entry,i,fun _=>0,fun _=>0⟩ m [] = _
  rw [execute_template,run_eq_trace,ht]; simp [hr]

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandRoles
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute shrinking arc records and the selected role sites

The native demand pass reads a site-major old arc and writes in the
lane-minor old arc order of the surviving-slot compiler. The two orders are
permutations of all directed old slots, including parallel and zero-width slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandRAM

open Compression BurstRAM VPVNP.CompressorRecords.Shrink
open scoped Fin.CommRing

variable {w a g : ℕ}

private theorem of_val {x : Word w} {n : ℕ} (h : x.val = n) : x = (n : Word w) := by
  subst n
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt).symm

private theorem div_val (x y : Word w) : (ShrinkRAM.div x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)

private theorem old_low {V : Type} {N : ℕ} (order : V ≃ Fin N) (s : Old V a g) :
    oldNumber order s % 2^g = (bitWordFinEquiv g s.1.2.2).val := by
  let b := join a (join (colors a) (order s.1.1).val (bitWordFinEquiv (colors a) s.2.1).val)
    (bitWordFinEquiv a s.2.2).val
  have h : oldNumber order s = (b*2^(J a)+(bitWordFinEquiv (J a) s.1.2.1).val)*2^g +
      (bitWordFinEquiv g s.1.2.2).val := by
    change b*2^(J a+g)+((bitWordFinEquiv (J a) s.1.2.1).val*2^g+(bitWordFinEquiv g s.1.2.2).val) = _
    rw [pow_add]; ring
  rw [h, Nat.mul_add_mod_of_lt (Fin.isLt _)]

theorem address_exact {V : Type} {n : ℕ} (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g)))
    (order : V ≃ Fin n) {p : Fin 11 → Word w} {B : ℕ}
    (hp : BundleRAM.Params p a (colors a) (J a) g B) (e : BundleKeys.OldArc V a g)
    {i : Word w} (hi : i.val = (BundleKeys.oldArcOrder order e).val) :
    address p i = p 10 + 4 * ((Slots.oldArcIndex (orderedDyadicPacking G order) order
      (bitWordFinEquiv (J a)) (bitWordFinEquiv g) e).val : Word w) := by
  have ho := BundleKeys.oldArcOrder_val order e
  have hq : i.val/2^a = oldNumber order (sourcePosition e) := by
    rw [hi,ho, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt e.1.2.isLt, Nat.add_zero]
  have hs : i.val%2^a = e.1.2.val := by rw [hi,ho, Nat.mul_add_mod_of_lt e.1.2.isLt]
  have hl : ShrinkRAM.mod (BundleRAM.sourceSite p i) (p 1) = ((bitWordFinEquiv g e.1.1.2.2).val : Word w) := by
    change (((ShrinkRAM.div i (p 0)).val % (p 1).val : ℕ) : Word w) = _
    rw [div_val, hp.degree,hp.residual,hq,old_low]
    rfl
  unfold address
  rw [BundleRAM.decode_exact hp, hq, hs, hl, BundleKeys.oldArcIndex_eq_key_lane G order]
  simp only [BundleKeys.keyAt, BundleKeys.numericKey, Bool.false_eq_true, ite_false, if_false,
    of_val hp.degree, of_val hp.mask, of_val hp.tag, of_val hp.residual, Nat.cast_add, Nat.cast_mul]

/-- Physical source and destination site numbers in the preceding placement directory. -/
theorem site_inputs (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w)
    {p : Fin 11 → Word w} {m : Memory w} (inc : T.ActualColumns X m) (hd : (p 0).val = 2^a)
    (hOut : p 5 = T.actualOut) (fit : Fintype.card X.Base*2^(packingLaneBits a g)*2^a ≤ 2^w)
    (e : BundleKeys.OldArc X.Base a g) {i : Word w} (hi : i.val = (BundleKeys.oldArcOrder X.baseIndex e).val) :
    BundleRAM.sourceSite p i = ShrinkRAM.word w (oldNumber X.baseIndex (sourcePosition e)) ∧
    BundleRAM.targetSite p m i = ShrinkRAM.word w (oldNumber X.baseIndex (sourcePosition (X.packingData.actual e))) := by
  have num (u : BundleKeys.OldArc X.Base a g) :
      IncidenceDirectory.actualPort (w := w) X (packingInputEdges X.Base a g u) =
        ShrinkRAM.word w (BundleKeys.oldArcOrder X.baseIndex u).val := by
    rw [BundleKeys.oldArcOrder_val, Shrink.oldNumber_original]; rfl
  have src : i = IncidenceDirectory.actualPort X (packingInputEdges X.Base a g e) := by
    rw [num]; exact of_val hi
  constructor
  · exact BundleRAM.site_quotient X _ hd e _ hi
  · apply BundleRAM.site_quotient X _ hd (X.packingData.actual e)
    rw [hOut, src, inc.actualOut, ← BundleRAM.input_target, num]
    exact Nat.mod_eq_of_lt ((BundleKeys.oldArcOrder X.baseIndex (X.packingData.actual e)).isLt.trans_le fit)

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Full scan of selected A, B, D and CD records

The scan follows each old outgoing slot. The first probe finds its opposite site,
and later probes follow its selected C and D positions. Old directory cells remain
readable throughout. Each row is written at its own permuted absolute arc ID.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

private theorem roles_same (p : Fin 11 → Word w) (old m : Memory w) (i : Word w)
    (hr : ∀ c : Fin 6, m (inputAddr p old i c) = old (inputAddr p old i c)) :
    roles p m i = roles p old i := by
  have hd : BundleRAM.targetSite p m i = BundleRAM.targetSite p old i :=
    congrArg (fun v => ShrinkRAM.div v (p 0)) (hr 0)
  have hs : m (p 6+BundleRAM.sourceSite p i).val = old (p 6+BundleRAM.sourceSite p i).val := hr 1
  have he : endpoints p m i = endpoints p old i := by simp only [endpoints,hd,hs]
  unfold roles
  dsimp only
  rw [he,hd,hs]
  rw [show m (p 8+(endpoints p old i).1).val = _ from hr 3,
    show m (p 9+(endpoints p old i).1).val = _ from hr 4,
    show m (p 7+(endpoints p old i).2).val = _ from hr 5,
    show m (p 6+BundleRAM.targetSite p old i).val = _ from hr 2]
  rfl

private theorem store_outside (p : Fin 11 → Word w) (m : Memory w) (i : Word w) (x : ℕ)
    (h : ∀ t, x ≠ fieldAddr p i t) : store p m i x = m x := by
  change (if x = fieldAddr p i 3 then _ else if x = fieldAddr p i 2 then _ else
    if x = fieldAddr p i 1 then _ else if x = fieldAddr p i 0 then _ else m x) = _
  simp [h]

private theorem store_field {p : Fin 11 → Word w} {old m : Memory w} {N : ℕ}
    (reg : Regions p old N) (i : Word w) (hi : i.val<N) (t : Fin 4) :
    store p m i (fieldAddr p i t) = (roles p m i).field t := by
  have eqv (u : Fin 4) : fieldAddr p i t = fieldAddr p i u ↔ t=u := by
    simp [reg.unique i i t u hi hi]
  change (if fieldAddr p i t = fieldAddr p i 3 then _ else
    if fieldAddr p i t = fieldAddr p i 2 then _ else
    if fieldAddr p i t = fieldAddr p i 1 then _ else
    if fieldAddr p i t = fieldAddr p i 0 then _ else _) = _
  simp only [eqv]
  fin_cases t <;> rfl

theorem Written.start (p : Fin 11 → Word w) (m : Memory w) : Written p m m 0 :=
  ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl⟩

private theorem Written.step {p : Fin 11 → Word w} {old m : Memory w} {N : ℕ} {i : Word w}
    (reg : Regions p old N) (hi : i.val<N) (h : Written p old m i.val) :
    Written p old (store p m i) (i.val+1) := by
  have hr : roles p m i = roles p old i := roles_same p old m i fun c =>
    h.frame _ fun j t hj => reg.input i j c t hi (hj.trans hi)
  constructor
  · intro j t hj
    by_cases he : j=i
    · subst j; rw [store_field reg i hi,hr]
    · rw [store_outside]
      · exact h.row j t (by have := Fin.val_ne_of_ne he; omega)
      · intro u hu; exact he ((reg.unique j i t u (by omega) hi).mp hu).1
  · intro x hx
    rw [store_outside p m i x (fun t => hx i t (by omega))]
    exact h.frame x (fun j t hj => hx j t (by omega))

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the genuine old-arc inputs of the slot compiler

Starting with the previous level's incidence and the selected layout's placement
columns, scan every directed old port once. The output occupies four consecutive
words per absolute old-arc ID. The CD flag and selected role cells then have exactly
the types and indexing read by the genuine-slot worker.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandRAM

open Compression Compression.SurvivingSlots BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w a g : ℕ} (X : State a (packingLaneBits a g))

private theorem fieldAddr_word (p : Fin 11 → Word w) (i : Word w) (t : Fin 4) :
    fieldAddr p i t = (address p i + (t.val : Word w)).val := by
  fin_cases t <;> simp [fieldAddr] <;> congr 1 <;> ring

theorem fieldAddr_exact {p : Fin 11 → Word w} {B : ℕ} (hp : BundleRAM.Params p a (Shrink.colors a) (Shrink.J a) g B)
    (room : (p 10).val + 4*absoluteCount X ≤ 2^w) (e : BundleKeys.OldArc X.Base a g) {i : Word w}
    (hi : i.val = (BundleKeys.oldArcOrder X.baseIndex e).val) (t : Fin 4) :
    fieldAddr p i t = (p 10).val+4*(absoluteIndex X e).val+t.val := by
  rw [fieldAddr_word, address_exact X.slots X.baseIndex hp e hi]
  have fit : (p 10).val+4*(absoluteIndex X e).val+t.val < 2^w := by
    have h : (absoluteIndex X e).val < absoluteCount X := (absoluteIndex X e).isLt
    have ht := t.isLt
    omega
  have eqw : p 10 + 4 * ((absoluteIndex X e).val : Word w) + (t.val : Word w) =
      (((p 10).val + 4*(absoluteIndex X e).val + t.val : ℕ) : Word w) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    have h : ((p 10).val : Word w) = p 10 := Fin.ext (Nat.mod_eq_of_lt (p 10).isLt)
    simp [h]
  rw [eqw]
  exact Nat.mod_eq_of_lt fit

/-- The old-site port order and absolute arc order are two bijections of the same
finite space. Consequently the four-word output rows are disjoint in memory. -/
theorem regions {p : Fin 11 → Word w} {B : ℕ} (hp : BundleRAM.Params p a (Shrink.colors a) (Shrink.J a) g B)
    (old : Memory w) (room : (p 10).val + 4*absoluteCount X ≤ 2^w)
    (outside : ∀ (i : Word w) (c : Fin 6), i.val < oldCount X →
      inputAddr p old i c < (p 10).val ∨ (p 10).val+4*absoluteCount X ≤ inputAddr p old i c) :
    Regions p old (oldCount X) := by
  let E := BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
  let src (i : Word w) (h : i.val<oldCount X) := E.symm ⟨i.val,h⟩
  have idx (i : Word w) (h : i.val<oldCount X) : i.val = (E (src i h)).val := by simp [src]
  have bound (i : Word w) (h : i.val<oldCount X) (t : Fin 4) :
      fieldAddr p i t < (p 10).val + 4*absoluteCount X := by
    rw [fieldAddr_exact X hp room _ (idx i h)]
    have h₀ : (absoluteIndex X (src i h)).val < absoluteCount X := (absoluteIndex X (src i h)).isLt
    have := t.isLt
    omega
  constructor
  · rw [count_eq X]; omega
  · intro i j t u hi hj
    rw [fieldAddr_exact X hp room _ (idx i hi), fieldAddr_exact X hp room _ (idx j hj)]
    constructor
    · intro eq
      have ht := t.isLt
      have hu := u.isLt
      have same : (absoluteIndex X (src i hi)).val = (absoluteIndex X (src j hj)).val := by omega
      have es := (absoluteIndex X).injective (Fin.ext same)
      exact ⟨Fin.ext ((idx i hi).trans ((congrArg (fun e => (E e).val) es).trans (idx j hj).symm)),
        Fin.ext (by omega)⟩
    · rintro ⟨rfl,rfl⟩; rfl
  · intro i j c t hi hj
    have h₀ := outside i c hi
    have h₁ := bound j hj t
    rw [fieldAddr_exact X hp room _ (idx j hj)] at *
    omega

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTermScores
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two layout counters on the stored motif terms

The dense term row has its repetition count at offset one and its vector of payload
coordinates starting at offset two. One pass visits all motif rows for a fixed role
and layout. Its native worker computes the supply width, including the selector bits.
Eight such passes are preceded by a two-cell clear and followed by one comparison
that writes the common layout into its level's cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermScores

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem execute_worker (L : Tables w) (A : Axis w) (m : Memory w) (i : Word w) :
    let M := workerMachine L A
    execute M.program 27 (M.program.start i) m [] = some (workerReport L A m i) := by
  rfl

theorem rowBase_val (L : Tables w) {i : ℕ} (h : L.termBase.val+i*L.termStride.val < 2^w) :
    (rowBase L (word i)).val = L.termBase.val+i*L.termStride.val := by
  simp only [rowBase, Fin.val_add, Fin.val_mul, Fin.val_ofNat, Nat.mod_mul_mod,
    Nat.add_mod_mod, Nat.mod_eq_of_lt h]

theorem repetitions_val (L : Tables w) {i : ℕ} (h : L.termBase.val+i*L.termStride.val+1 < 2^w) :
    (repetitions L (word i)).val = L.termBase.val+i*L.termStride.val+1 := by
  have hb := rowBase_val L (i := i) (by omega)
  rw [repetitions, Fin.val_add, hb, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt h]

theorem payload_val (L : Tables w) (A : Axis w) {i : ℕ}
    (h : L.termBase.val+i*L.termStride.val+2+A.coordinate.val < 2^w) :
    (payload L A (word i)).val = L.termBase.val+i*L.termStride.val+2+A.coordinate.val := by
  have hb := rowBase_val L (i := i) (by omega)
  have h₂ : (2 : Word w).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < 2^w)
  rw [payload, Fin.val_add, Fin.val_add, hb, h₂, Nat.mod_add_mod, Nat.mod_eq_of_lt h]

private theorem word_succ (k : ℕ) : word (w := w) k + 1 = word (k+1) := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_one', Fin.val_ofNat, Nat.mod_add_mod, Nat.add_mod_mod]

theorem counter_false (L : Tables w) : counter L false = L.scoreBase := by
  change L.scoreBase + 0 = _
  rw [add_zero]

theorem execute_clear (L : Tables w) (m : Memory w) :
    let M := clearMachine L
    execute M.program 7 (M.program.start 0) m [] = some (clearReport L) := rfl

theorem execute_compare (L : Tables w) (m : Memory w) :
    let M := compareMachine L
    execute M.program 10 (M.program.start 0) m [] = some (compareReport L m) := by
  let M := compareMachine L
  let c := (((M.program.start 0).put 1 0 L.scoreBase).put 2 1 (m L.scoreBase.val)).put 3 2 1
  let d := (c.put 4 0 (L.scoreBase+1)).put 5 3 (m (L.scoreBase+1).val)
  let pc := if m (L.scoreBase+1).val < m L.scoreBase.val then (6 : Fin 11) else 7
  change (execute M.program 4 { d with pc := pc } m []
    |>.map (Report.prepend .tick) |>.map (Report.prepend (.read (L.scoreBase+1) (m (L.scoreBase+1).val)))
    |>.map (Report.prepend .tick) |>.map (Report.prepend .tick)
    |>.map (Report.prepend (.read L.scoreBase (m L.scoreBase.val))) |>.map (Report.prepend .tick)) = _
  by_cases h : m (L.scoreBase+1).val < m L.scoreBase.val <;>
    simp only [pc, h, ↓reduceIte, compareReport, bit] <;> rfl

end CompressorRecords.TermScores

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Consecutive score, placement and role arrays for a selected shrinking term

The two scores and the chosen layout follow the actual motif term rows.
Four old-position columns then contain the selected placement, and four
words per absolute old arc contain its demand-role record.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedArena

open Compression BurstRAM
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

variable (termBase stride : Word w)

theorem demand_params (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w) {b₀ : Bool}
    (hp : ShrinkRAM.Params p₀ a (Shrink.colors a) (Shrink.J a) g b₀) :
    BundleRAM.Params (demandWords X termBase stride p₀ T) a (Shrink.colors a) (Shrink.J a) g 0 :=
  ⟨hp.degree,hp.lane,hp.tag,hp.mask,rfl⟩

theorem inputs (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w) (layout : Word w) :
    DemandRAM.Inputs (demandWords X termBase stride p₀ T) (shrinkWords X termBase stride p₀ layout) T :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The old color/offset entries are indexed by base vertices, while the
mate/displacement entries are indexed by directed base slots. -/
private theorem decoded_offsets (p : Fin 14 → Word w) {l : Bool}
    (hp : ShrinkRAM.Params p a (Shrink.colors a) (Shrink.J a) g l)
    (i : Word w) (hi : i.val < positions X) :
    (ShrinkRAM.decode p i).base.val < Fintype.card X.Base ∧
      (ShrinkRAM.baseArc p (ShrinkRAM.decode p i)).val < Fintype.card X.Base * 2^a := by
  let x := (Shrink.oldIndex (a := a) (g := g) X.baseIndex).symm ⟨i.val,hi⟩
  have hx : i.val = Shrink.oldNumber X.baseIndex x := by rw [← Shrink.oldIndex_val]; simp [x]
  have dec := ShrinkRAM.decode_exact hp i
  rw [hx,Shrink.decode_oldNumber] at dec
  have hb : (ShrinkRAM.decode p i).base.val < Fintype.card X.Base := by
    rw [dec]
    exact (Nat.mod_le ..).trans_lt (X.baseIndex x.1.1).isLt
  have hs : (ShrinkRAM.decode p i).slot.val < 2^a := by
    rw [dec]
    exact (Nat.mod_le ..).trans_lt (bitWordFinEquiv a x.2.2).isLt
  refine ⟨hb,?_⟩
  have h := Nat.mul_le_mul_right (2^a) hb
  rw [Nat.succ_mul] at h
  rw [ShrinkRAM.baseArc,Fin.val_add,Fin.val_mul,hp.degree]
  exact (Nat.mod_le ..).trans_lt (by have := Nat.mod_le ((ShrinkRAM.decode p i).base.val * 2^a) (2^w); omega)

end CompressorRecords.SelectedArena

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedArenaDemand
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Data-dependent reads and the absolute demand-role arena -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedArena

open Compression BurstRAM VPVNP.CompressorRecords.Shrink
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (termBase stride : Word w)

private theorem demand_offsets (p : Fin 11 → Word w) (shr : Fin 14 → Word w) (T : IncidenceDirectory w)
    (mem : Memory w) (layout : Bool) (ins : DemandRAM.Inputs p shr T) (degree : (p 0).val=2^a)
    (inc : T.ActualColumns X mem) (place : ShrinkRAM.PlacementColumns X.slots X.baseIndex shr layout mem)
    (room : DemandRAM.oldCount X ≤ 2^w) (i : Word w) (hi : i.val<DemandRAM.oldCount X) :
    (BundleRAM.sourceSite p i).val < positions X ∧ (BundleRAM.targetSite p mem i).val < positions X ∧
      (DemandRAM.endpoints p mem i).1.val < positions X ∧ (DemandRAM.endpoints p mem i).2.val < positions X := by
  let E := BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
  let e := E.symm ⟨i.val,hi⟩
  have he : i.val = (E e).val := by simp [e]
  let src := sourcePosition e
  let dst := sourcePosition (X.packingData.actual e)
  let code (x : Old X.Base a g) := ShrinkRAM.word w (oldNumber X.baseIndex x)
  obtain ⟨hs,ht⟩ := DemandRAM.site_inputs X T inc degree ins.incidence room e he
  have small (x : Old X.Base a g) : (code x).val < positions X :=
    (Nat.mod_le ..).trans_lt ((oldIndex_val X.baseIndex x) ▸ (oldIndex X.baseIndex x).isLt)
  have th : (mem (p 6+code src).val).val = (decide (X.packingData.thick src)).toNat := by
    have ⟨_,h,_,_⟩ := (Prod.mk.inj (place.atSite src)).imp_right Prod.mk.inj |>.imp_right (And.imp_right Prod.mk.inj)
    rw [ins.thick]
    exact h
  have bit : mem (p 6+code src).val = ((decide (X.packingData.thick src)).toNat : Word w) :=
    Fin.ext (th.trans (Nat.mod_eq_of_lt (th ▸ (mem (p 6+code src).val).isLt)).symm)
  refine ⟨hs ▸ small src, ht ▸ small dst, ?_⟩
  unfold DemandRAM.endpoints
  rw [hs,ht]
  change (code src + mem (p 6+code src).val*(code dst-code src)).val < _ ∧
    (code dst-mem (p 6+code src).val*(code dst-code src)).val < _
  rw [bit]
  by_cases h : X.packingData.thick src
  · simpa only [h,decide_true,Bool.toNat_true,Nat.cast_one,one_mul,add_sub_cancel,sub_sub_cancel] using
      And.intro (small dst) (small src)
  · simpa only [h,decide_false,Bool.toNat_false,Nat.cast_zero,zero_mul,add_zero,sub_zero] using
      And.intro (small src) (small dst)

theorem demand_outside (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w) (layoutWord : Word w)
    (mem : Memory w) (layout : Bool) (degree : (p₀ 2).val=2^a) (inc : T.ActualColumns X mem)
    (place : ShrinkRAM.PlacementColumns X.slots X.baseIndex (shrinkWords X termBase stride p₀ layoutWord) layout mem)
    (old : OldInputs X termBase stride p₀ T) (fit : Fits X termBase stride)
    (i : Word w) (c : Fin 6) (hi : i.val<DemandRAM.oldCount X) :
    DemandRAM.inputAddr (demandWords X termBase stride p₀ T) mem i c < roleBase X termBase stride := by
  let p := demandWords X termBase stride p₀ T
  let shr := shrinkWords X termBase stride p₀ layoutWord
  have endFit : roleBase X termBase stride + 4*DemandRAM.absoluteCount X < 2^w := fit
  have oldFit : DemandRAM.oldCount X ≤ 2^w := by rw [DemandRAM.count_eq X]; omega
  obtain ⟨src,dst,cPos,dPos⟩ := demand_offsets X p shr T mem layout (inputs X termBase stride p₀ T layoutWord)
    degree inc place oldFit i hi
  have col (t : Fin 4) (off : Word w) (small : off.val < positions X) :
      (placementWord X termBase stride t+off).val < roleBase X termBase stride := by
    have ht := Nat.mul_le_mul_right (positions X) t.isLt
    rw [Nat.succ_mul] at ht
    have eq := column_value X termBase stride fit t
    change _ < placementBase X termBase stride+4*positions X
    exact (Nat.mod_le ..).trans_lt (show (placementWord X termBase stride t).val+off.val < placementBase X termBase stride+4*positions X by rw [eq]; omega)
  fin_cases c
  · change (T.actualOut+i).val < _
    have bound : origin X termBase stride ≤ roleBase X termBase stride := by unfold roleBase placementBase; omega
    have ho := old.actualOut
    exact (Nat.mod_le ..).trans_lt (show T.actualOut.val+i.val < roleBase X termBase stride by omega)
  · exact col 1 _ src
  · exact col 1 _ dst
  · exact col 2 _ cPos
  · exact col 3 _ cPos
  · exact col 0 _ dPos

theorem role_base_val (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w) (fit : Fits X termBase stride) :
    (demandWords X termBase stride p₀ T 10).val = roleBase X termBase stride := by
  have room : roleBase X termBase stride + 4*DemandRAM.absoluteCount X < 2^w := fit
  exact Nat.mod_eq_of_lt (show roleBase X termBase stride < 2^w by omega)

theorem demand_regions (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w) (layoutWord : Word w)
    (mem : Memory w) (layout : Bool) {l₀ : Bool}
    (hp : ShrinkRAM.Params p₀ a (Shrink.colors a) (Shrink.J a) g l₀) (inc : T.ActualColumns X mem)
    (place : ShrinkRAM.PlacementColumns X.slots X.baseIndex (shrinkWords X termBase stride p₀ layoutWord) layout mem)
    (old : OldInputs X termBase stride p₀ T) (fit : Fits X termBase stride) :
    DemandRAM.Regions (demandWords X termBase stride p₀ T) mem (DemandRAM.oldCount X) := by
  apply DemandRAM.regions X (demand_params X termBase stride p₀ T hp)
  · rw [role_base_val X termBase stride p₀ T fit]; exact fit.le
  · intro i c hi
    left
    rw [role_base_val X termBase stride p₀ T fit]
    exact demand_outside X termBase stride p₀ T layoutWord mem layout hp.degree inc place old fit i c hi

end CompressorRecords.SelectedArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected layout, placement, role and child-directory visits

The two scores and chosen layout bit follow the strided term array.
Four placement columns and the absolute arc role rows follow. The
preimage collector appends old sites in their numeric order after clearing
a counter for each new site. The one-shot score stages return cursor one
after writing their result to its designated cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPlan

open BurstRAM BurstRAM.PrivateRAM Compression BlockPlanner PhaseRecipe PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

variable (I : Inputs)

theorem clear_native (L : TermScores.Tables w) (m : Memory w) :
    let P := ((clear I).worker.table.instantiate w (fun _ ↦ L.scoreBase)).program
    execute P 7 (P.start 0) m [] = some ⟨(TermScores.clearReport L).events,some 1⟩ := rfl

theorem compare_native (L : TermScores.Tables w) (m : Memory w) :
    let M := compareTable.instantiate w ![L.scoreBase,L.levelCell]
    execute M.program 10 (M.program.start 0) m [] = some ⟨(TermScores.compareReport L
      m).events,some 1⟩ := by
  let M := compareTable.instantiate w ![L.scoreBase,L.levelCell]
  let c := (((M.program.start 0).put 1 0 L.scoreBase).put 2 1 (m L.scoreBase.val)).put 3 2 1
  let d := (c.put 4 0 (L.scoreBase+1)).put 5 3 (m (L.scoreBase+1).val)
  let pc := if m (L.scoreBase+1).val < m L.scoreBase.val then (6 : Fin 11) else 7
  change (execute M.program 4 {d with pc := pc} m [] |>.map (Report.prepend .tick)
    |>.map (Report.prepend (.read (L.scoreBase+1) (m (L.scoreBase+1).val)))
    |>.map (Report.prepend .tick) |>.map (Report.prepend .tick)
    |>.map (Report.prepend (.read L.scoreBase (m L.scoreBase.val))) |>.map (Report.prepend .tick))
      = _
  by_cases h : m (L.scoreBase+1).val < m L.scoreBase.val <;>
    simp only [pc,h,↓reduceIte,TermScores.compareReport,TermScores.bit] <;> rfl

section Values

variable {a g : ℕ} (X : State a (packingLaneBits a g)) (p₀ : Fin 14 → Word w)
  (T : IncidenceDirectory w) (term : Word w) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w)

local notation "ev" => Expr.eval pub state m

variable (read : Reads I X p₀ T term pub state m)

include read in
theorem placement_bank (fit : SelectedArena.Fits X term (I.termStride : Word w)) :
    (fun i ↦ ev (placementBank I i)) = SelectedArena.selectedWords X term (I.termStride : Word w)
      p₀ m := by
  have head := score_head I X p₀ T term pub state m read
  have col := placement_column I X p₀ T term pub state m read
  have loc : SelectedArena.origin X term (I.termStride : Word w)+2 < 2^w := by
    change _ + 3 + 4 * _ + 4 * _ < 2^w at fit; omega
  have bit : ev (layout I) = m (SelectedArena.origin X term (I.termStride : Word w)+2) := by
    change m (ev (scoreBase I)+2).val = _
    rw [head,← (Nat.cast_ofNat (R := Word w) (n :=
      2)),← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt loc]
  funext i
  fin_cases i <;> first | exact read.prior _ | exact bit | exact col _

include read in
theorem roles_bank :
    (fun i ↦ ev (rolesBank I i)) = SelectedArena.demandWords X term (I.termStride : Word w)
      p₀ T := by
  have col := placement_column I X p₀ T term pub state m read
  funext i
  fin_cases i <;> first | exact read.prior _ | exact read.oldOut | exact col _ |
    exact roles_head I X p₀ T term pub state m read | rfl

include read in
theorem child_bank (selected : Fin 14 → Word w)
    (owner : selected 10 = SelectedArena.placementWord X term (I.termStride : Word w) 0) :
    (fun i ↦ ev (childBank I a i)) = ShrinkPreimages.params X selected (ev (roleEnd I)) (ev
      (childRows I)) := by
  funext i
  fin_cases i <;> first | exact read.sites | exact read.nextSites |
    exact (placement_column I X p₀ T term pub state m read 0).trans owner.symm | rfl

end Values
end CompressorRecords.SelectedPlan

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

theorem SourceWalk.append {w : ℕ} {J : Type*} {source : J → Memory w → List (Report w) → Prop}
    {is js : List J} {m : Memory w} {rs ts : List (Report w)}
    (h : SourceWalk source is m rs) (h' : SourceWalk source js (after m (eventLog rs)) ts) :
    SourceWalk source (is++js) m (rs++ts) := by
  induction h with
  | done => exact h'
  | @next j is m xs ys hx _ ih =>
    rw [after_append] at h'
    simpa only [List.cons_append,List.append_assoc] using SourceWalk.next hx (ih h')

theorem SourceWalk.singleton {w : ℕ} {J : Type*} {source : J → Memory w → List (Report w) → Prop}
    {i : J} {m : Memory w} {rs : List (Report w)} (h : source i m rs) :
    SourceWalk source [i] m rs := by simpa using SourceWalk.next h (SourceWalk.done _)

end CompressorRecords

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

open Compression LevelFields

end CompressorRecords.HeaderPacket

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkHistoryTrace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linking the selected shrinking placement and role scans

A completed row returns the next ordinal. Its four writes lie in the
placement or role array. The online dispatcher's tag, ordinal, directory
length and installed frame therefore stay ready throughout the scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkHistoryTrace

open BurstRAM Schedule OrdinalRun PrimedStackRAM
open scoped Fin.CommRing

variable {w n : ℕ} {Q : Type*} {d : ℕ}

open _root_.OAI.Computability.VPVNP.CompressorRecords.DemandRAM (store_outside)

open Compression SelectedArena

/-- Exact numerical ranges of the two output tables on the selected
branch, including the permutation from old ports to absolute arc IDs. -/
theorem selected_ranges {a g : ℕ} (X : State a (packingLaneBits a g)) (term stride : Word w)
    (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w) (m : Memory w) {b : Bool}
    (hp : ShrinkRAM.Params p₀ a (Shrink.colors a) (Shrink.J a) g b) (fit : Fits X term stride) :
    (∀ (j : ℕ), j < positions X → ∀ t : Fin 4,
      let a := ShrinkRAM.outAddr (selectedWords X term stride p₀ m) t (j : Word w)
      placementBase X term stride ≤ a ∧ a < roleBase X term stride) ∧
    (∀ (j : ℕ), j < DemandRAM.oldCount X → ∀ t : Fin 4,
      let a := DemandRAM.fieldAddr (demandWords X term stride p₀ T) (j : Word w) t
      roleBase X term stride ≤ a ∧ a < endAddr X term stride) := by
  have room : roleBase X term stride + 4*DemandRAM.absoluteCount X < 2^w := fit
  have hn : placementBase X term stride + 4*positions X = roleBase X term stride := rfl
  constructor
  · intro j hj t
    let bit := m (origin X term stride+2)
    have hcols := output_column X term stride p₀ bit fit t
    have ht := Nat.mul_le_mul_right (positions X) t.isLt
    rw [Nat.succ_mul] at ht
    have sj : ((j : Word w)).val = j := Nat.mod_eq_of_lt (by omega)
    dsimp only [selectedWords,ShrinkRAM.outAddr,Fin.val_add]
    rw [hcols,sj,Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j hj t
    let E := BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
    let edge := E.symm ⟨j,hj⟩
    have base := role_base_val X term stride p₀ T fit
    have sizes := DemandRAM.count_eq X
    have sj : ((j : Word w)).val = (E edge).val := by
      rw [show E edge = ⟨j,hj⟩ from Equiv.apply_symm_apply E _]
      exact Nat.mod_eq_of_lt (by omega)
    rw [DemandRAM.fieldAddr_exact X (demand_params X term stride p₀ T hp) (by rw [base]; exact room.le) edge sj t,base]
    have he : (DemandRAM.absoluteIndex X edge).val < DemandRAM.absoluteCount X := (DemandRAM.absoluteIndex X edge).isLt
    have ht := t.isLt
    change _ ∧ _ < roleBase X term stride + 4*DemandRAM.absoluteCount X
    omega

end CompressorRecords.ShrinkHistoryTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkSelectedInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Old directories available when a shrinking layout has been selected

The term bank starts after the deterministic input arena. Therefore both
greedy columns and the actual incidence arrays fit below the selected
layout's fresh score, position and role tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput.Run

open BurstRAM Compression

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : Run X T start m)

private theorem origin_bounds : start ≤ placementBase X start ∧ placementBase X start ≤ stop X start := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := range_bounds X start
  exact ⟨h₀,h₁.trans (h₂.trans h₃)⟩

include r

theorem selectedInputs (termBase stride : Word w) (later : stop X start ≤ termBase.val) :
    SelectedArena.OldInputs X termBase stride (placementBank X T start) T := by
  obtain ⟨hc,ho,hm,hs⟩ := r.inputBounds
  obtain ⟨h₀,h₁⟩ := origin_bounds (X := X) (start := start)
  have h : placementBase X start ≤ SelectedArena.origin X termBase stride :=
    h₁.trans (later.trans (Nat.le_add_right ..))
  exact ⟨hc.trans h, ho.trans h, hm.trans h, hs.trans h, (r.greedy.old 3).trans (h₀.trans h)⟩

theorem selectedActualInputs (termBase stride : Word w) (later : stop X start ≤ termBase.val) :
    T.actualIn.val+DemandRAM.oldCount X ≤ SelectedArena.origin X termBase stride ∧
      T.width.val+DemandRAM.oldCount X ≤ SelectedArena.origin X termBase stride := by
  obtain ⟨h₀,h₁⟩ := origin_bounds (X := X) (start := start)
  have h := h₀.trans (h₁.trans (later.trans (Nat.le_add_right termBase.val (SelectedArena.motifs X*stride.val))))
  exact ⟨(r.greedy.old 4).trans h,(r.greedy.old 5).trans h⟩

/-- Specialization to the native term bank after the compact AB/CD pairs. -/
theorem termInputs (stride : Word w) (room : termEnd X start stride.val < 2^w) :
    SelectedArena.OldInputs X (termHead X start) stride (placementBank X T start) T ∧
    T.actualIn.val+DemandRAM.oldCount X ≤ SelectedArena.origin X (termHead X start) stride ∧
    T.width.val+DemandRAM.oldCount X ≤ SelectedArena.origin X (termHead X start) stride := by
  let M := ShrinkTermSelection.bundles X * ShrinkTermSelection.ranks a
  change stop X start+2*M+M*stride.val < _ at room
  have h : stop X start ≤ (termHead (w := w) X start).val := by
    change stop X start ≤ (stop X start+2*M) % (2^w)
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨r.selectedInputs _ stride h,r.selectedActualInputs _ stride h⟩

end CompressorRecords.ShrinkInput.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHistoryAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # External read and write addresses of the selected shrinking rows -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkHistoryTrace

open BurstRAM OrdinalRun SourceTransport PrimedStackRAM
open scoped Fin.CommRing Classical

variable {w : ℕ}

private theorem placement_events (p : Fin 14 → Word w) (m : Memory w) (i : Word w) :
    Reads (fun x => ∃ c : Fin 4, x = ShrinkRAM.readAddr p c i) (ShrinkRAM.events p m i) ∧
      Writes (fun x => ∃ c : Fin 4, x = ShrinkRAM.outAddr p c i) (ShrinkRAM.events p m i) := by
  constructor <;> intro a v ha
  · simp [ShrinkRAM.events] at ha
    rcases ha with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  · simp [ShrinkRAM.events] at ha
    rcases ha with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

private theorem role_events (p : Fin 11 → Word w) (m : Memory w) (i : Word w) :
    Reads (fun x => ∃ c : Fin 6, x = DemandRAM.inputAddr p m i c) (DemandRAM.events p m i) ∧
      Writes (fun x => ∃ t : Fin 4, x = DemandRAM.fieldAddr p i t) (DemandRAM.events p m i) := by
  constructor <;> intro a v ha
  · simp [DemandRAM.events] at ha
    rcases ha with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
  · simp [DemandRAM.events] at ha
    rcases ha with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

/-- The placement report group reads only the old color, offset, mate and
displacement addresses, and writes only the four new columns. -/
theorem placement_access (p : Fin 14 → Word w) (n : ℕ) (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template ShrinkRAM.visit 0).instantiate w p).program 65 (some 0) m
      (List.replicate n []) = some rs) :
    Reads (fun x => ∃ j < n, ∃ c : Fin 4, x = ShrinkRAM.readAddr p c (j : Word w)) (eventLog rs) ∧
      Writes (fun x => ∃ j < n, ∃ c : Fin 4, x = ShrinkRAM.outAddr p c (j : Word w)) (eventLog rs) := by
  let M := (template ShrinkRAM.visit 0).instantiate w p
  apply OrdinalRun.footprint M.program 65 (fun j => (j : Word w)) n (fun _ _ => True) _ _ _ 0 _ m rs
    (by simp) trivial run
  intro j hj mem _ bits rep h
  have eqn := (execute_prefix_unique (ShrinkRAM.visit_native p mem (j : Word w))
    (show execute M.program 65 (M.program.start (j : Word w)) mem ([]++bits) = some rep from h)).2
  subst rep
  obtain ⟨rd,wr⟩ := placement_events p mem (j : Word w)
  exact ⟨by simp,trivial,fun a v ha => ⟨j,hj,rd a v ha⟩,fun a v ha => ⟨j,hj,wr a v ha⟩⟩

private theorem role_input_stable {p : Fin 11 → Word w} {old m : Memory w} {N : ℕ} {i : Word w}
    (reg : DemandRAM.Regions p old N) (hi : i.val < N) (done : DemandRAM.Written p old m i.val)
    (c : Fin 6) : DemandRAM.inputAddr p m i c = DemandRAM.inputAddr p old i c := by
  have read (j : Fin 6) : m (DemandRAM.inputAddr p old i j) = old (DemandRAM.inputAddr p old i j) :=
    done.frame _ fun u t hu => reg.input i u j t hi (hu.trans hi)
  have t : BundleRAM.targetSite p m i = BundleRAM.targetSite p old i := congrArg (fun v => ShrinkRAM.div v (p 0)) (read 0)
  have a : m (p 6+BundleRAM.sourceSite p i).val = old (p 6+BundleRAM.sourceSite p i).val := read 1
  have ends : DemandRAM.endpoints p m i = DemandRAM.endpoints p old i := by simp only [DemandRAM.endpoints,t,a]
  simp only [DemandRAM.inputAddr,t,ends]

open _root_.OAI.Computability.VPVNP.CompressorRecords.DemandRAM (Written.step)

/-- Even the indirect role lookups refer to the addresses determined by the
original incidence columns at the start of this phase. -/
theorem role_access (p : Fin 11 → Word w) (n : ℕ) (old : Memory w) (rs : List (Report w))
    (reg : DemandRAM.Regions p old n)
    (run : runSegment ((template DemandRAM.visit 0).instantiate w p).program 65 (some 0) old
      (List.replicate n []) = some rs) :
    Reads (fun x => ∃ j < n, ∃ c : Fin 6, x = DemandRAM.inputAddr p old (j : Word w) c) (eventLog rs) ∧
      Writes (fun x => ∃ j < n, ∃ c : Fin 4, x = DemandRAM.fieldAddr p (j : Word w) c) (eventLog rs) := by
  let M := (template DemandRAM.visit 0).instantiate w p
  apply OrdinalRun.footprint M.program 65 (fun j => (j : Word w)) n (fun j mem => DemandRAM.Written p old mem j)
    _ _ _ 0 _ old rs (by simp) (DemandRAM.Written.start p old) run
  intro j hj mem inv bits rep h
  let i : Word w := j
  have val : i.val = j := Nat.mod_eq_of_lt (hj.trans_le reg.fits)
  have hi : i.val < n := val ▸ hj
  have atI : DemandRAM.Written p old mem i.val := val ▸ inv
  have eqn := (execute_prefix_unique (DemandRAM.visit_native p mem i)
    (show execute M.program 65 (M.program.start i) mem ([]++bits) = some rep from h)).2
  subst rep
  obtain ⟨rd,wr⟩ := role_events p mem i
  refine ⟨by simp [i],?_,?_,fun a v ha => ⟨j,hj,wr a v ha⟩⟩
  · rw [DemandRAM.visit_after]
    exact val ▸ Written.step reg hi atI
  · intro a v ha
    obtain ⟨c,hc⟩ := rd a v ha
    exact ⟨j,hj,c,hc.trans (role_input_stable reg hi atI c)⟩

open Compression SelectedArena
open _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedArena (decoded_offsets)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedArena (demand_offsets)

/-- Every event of the chronological placement and role scans lies in
its physical source or output interval. These estimates hold after selecting
either layout. -/
theorem selected_access {k : Type*} [_root_.Field k] {schedule : BlockSchedule k} (B : schedule.Templates)
    {a g : ℕ} (X : State a (packingLaneBits a g)) (term stride selectors : Word w)
    (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w) (s : SelectedScore.Selection B X)
    (m : Memory w) (p : SelectedStage.Passes w) (exec : SelectedStage.Execution X term stride selectors p₀ T m p)
    (stored : SelectedStage.Stored B X term stride p₀ s m p) (old : OldInputs X term stride p₀ T)
    {initialSide : Bool} (hp : ShrinkRAM.Params p₀ a (Shrink.colors a) (Shrink.J a) g initialSide)
    (fit : Fits X term stride) :
    Reads (fun x => inputFloor p₀ ≤ x ∧ x < origin X term stride) (eventLog p.positions) ∧
    Writes (fun x => placementBase X term stride ≤ x ∧ x < roleBase X term stride) (eventLog p.positions) ∧
    Reads (fun x => (T.actualOut.val ≤ x ∧ x < origin X term stride) ∨
      (placementBase X term stride ≤ x ∧ x < roleBase X term stride)) (eventLog p.roles) ∧
    Writes (fun x => roleBase X term stride ≤ x ∧ x < endAddr X term stride) (eventLog p.roles) := by
  let sh := selectedWords X term stride p₀ (p.afterScores m)
  let role := demandWords X term stride p₀ T
  let bit := (p.afterScores m) (origin X term stride+2)
  let chosen := X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth s
  have room : origin X term stride+3+4*positions X+4*DemandRAM.absoluteCount X < 2^w := fit
  have eo := DemandRAM.count_eq X
  have reg := demand_regions X term stride p₀ T bit (p.afterPositions m) chosen hp exec.incidenceBeforeRoles stored.placementBeforeRoles old fit
  obtain ⟨pr,pw⟩ := placement_access sh (positions X) (p.afterScores m) _ exec.positions
  obtain ⟨rr,rw'⟩ := role_access role (DemandRAM.oldCount X) (p.afterPositions m) _ reg exec.roles
  obtain ⟨pRange,rRange⟩ := selected_ranges X term stride p₀ T (p.afterScores m) hp fit
  have fbound (head off : Word w) {size : ℕ} (hold : head.val+size ≤ origin X term stride) (ho : off.val < size) :
      head.val ≤ (head+off).val ∧ (head+off).val < origin X term stride := by
    rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro x v hx
    obtain ⟨j,hj,c,eq⟩ := pr x v hx
    rw [eq]
    let i : Word w := j
    have vi : i.val=j := Nat.mod_eq_of_lt (by omega)
    obtain ⟨base,arc⟩ := decoded_offsets X p₀ hp i (vi ▸ hj)
    have here (head off : Word w) {N : ℕ} (hl : inputFloor p₀ ≤ head.val) (hstart : head.val+N ≤ origin X term stride)
        (hoff : off.val < N) : inputFloor p₀ ≤ (head+off).val ∧ (head+off).val < origin X term stride := by
      obtain ⟨ha,hb⟩ := fbound head off hstart hoff
      exact ⟨hl.trans ha,hb⟩
    fin_cases c
    · exact here _ _ ((min_le_left ..).trans (min_le_left ..)) old.color base
    · exact here _ _ ((min_le_left ..).trans (min_le_right ..)) old.offset base
    · exact here _ _ ((min_le_right ..).trans (min_le_left ..)) old.mate arc
    · exact here _ _ ((min_le_right ..).trans (min_le_right ..)) old.displacement arc
  · intro x v hx
    obtain ⟨j,hj,c,eq⟩ := pw x v hx
    exact eq ▸ pRange j hj c
  · intro x v hx
    obtain ⟨j,hj,c,eq⟩ := rr x v hx
    rw [eq]
    let i : Word w := j
    have vi : i.val=j := Nat.mod_eq_of_lt (by omega)
    obtain ⟨src,dst,lo,hi⟩ := demand_offsets X role sh T (p.afterPositions m) chosen (inputs X term stride p₀ T bit)
      hp.degree exec.incidenceBeforeRoles stored.placementBeforeRoles (by omega) i (vi ▸ hj)
    have col (t : Fin 4) (off : Word w) (ho : off.val < positions X) :
        placementBase X term stride ≤ (placementWord X term stride t+off).val ∧
        (placementWord X term stride t+off).val < roleBase X term stride := by
      have ht := Nat.mul_le_mul_right (positions X) t.isLt
      rw [Nat.succ_mul] at ht
      change placementBase X term stride ≤ _ ∧ _ < placementBase X term stride + 4*positions X
      rw [Fin.val_add,column_value X term stride fit,Nat.mod_eq_of_lt (by unfold placementBase; omega)]
      omega
    fin_cases c
    · exact .inl (fbound T.actualOut i old.actualOut (vi ▸ hj))
    · exact .inr (col 1 _ src)
    · exact .inr (col 1 _ dst)
    · exact .inr (col 2 _ lo)
    · exact .inr (col 3 _ lo)
    · exact .inr (col 0 _ hi)
  · intro x v hx
    obtain ⟨j,hj,c,eq⟩ := rw' x v hx
    exact eq ▸ rRange j hj c

end CompressorRecords.ShrinkHistoryTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ten selected-score visits as a chronological native walk

The one-shot calendar programs return cursor one. Their memory operations
coincide with the clear and comparison operations in the score calculation.
The eight strided scans use exactly the original reports.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open BurstRAM BlockPlanner PhaseRecipe TermScores

theorem length : stages.length = 10 := by simp [stages]

variable {w : ℕ} (T : Tables w) (n : ℕ)

private theorem axis_walk (js : List (Fin 8)) (mem : Memory w) (rs : List (Report w))
    (hr : runAxes T n (js.map SelectedScore.axes) mem = some rs) :
    SourceWalk (Native T n) (js.map Stage.axis) mem rs := by
  induction js generalizing mem rs with
  | nil =>
    have e : [] = rs := Option.some.inj hr
    subst rs
    exact .done mem
  | cons j js ih =>
    simp only [List.map_cons,runAxes] at hr
    cases hp : runSegment (workerMachine T (SelectedScore.axes j)).program 27 (some 0) mem
        (List.replicate n []) with
    | none => simp [hp] at hr
    | some head =>
      cases ht : runAxes T n (js.map SelectedScore.axes) (after mem (eventLog head)) with
      | none => simp [hp,ht] at hr
      | some tail =>
        simp [hp,ht] at hr
        subst rs
        exact .next hp (ih _ _ ht)

/-- Decompose the actual native score calculation into its ten recipe
occurrences, retaining every event and the complete post-memory. -/
theorem walk (mem : Memory w) (rs : List (Report w))
    (hr : _root_.OAI.Computability.VPVNP.CompressorRecords.TermScores.run T n (List.ofFn SelectedScore.axes) mem = some rs) :
    ∃ logs, SourceWalk (Native T n) stages mem logs ∧ eventLog logs = eventLog rs := by
  let c := clearReport T
  let mc := after mem c.events
  rw [_root_.OAI.Computability.VPVNP.CompressorRecords.TermScores.run,execute_clear] at hr
  change (runAxes T n (List.ofFn SelectedScore.axes) mc).bind _ = _ at hr
  cases ha : runAxes T n (List.ofFn SelectedScore.axes) mc with
  | none => rw [ha] at hr; cases hr
  | some middle =>
    let last := after mc (eventLog middle)
    rw [ha] at hr
    change (execute (compareMachine T).program 10 ((compareMachine T).program.start 0) last []).bind _ = _ at hr
    rw [execute_compare] at hr
    have e : c :: (middle ++ [compareReport T last]) = rs := Option.some.inj hr
    subst rs
    have ha' := axis_walk T n (List.ofFn id) mc middle (by simpa only [List.map_ofFn,Function.comp_id] using ha)
    have hw : SourceWalk (Native T n) (List.ofFn Stage.axis) mc middle := by
      simpa only [List.map_ofFn,Function.comp_id] using ha'
    have hlast : SourceWalk (Native T n) [.compare] last [advance (compareReport T last)] :=
      SourceWalk.singleton (i := Stage.compare) rfl
    refine ⟨advance c :: (middle ++ [advance (compareReport T last)]),?_,?_⟩
    · change SourceWalk (Native T n) (.clear :: (List.ofFn Stage.axis ++ [.compare])) mem
        ([advance c] ++ (middle ++ [advance (compareReport T last)]))
      exact .next (show Native T n .clear mem [advance c] from rfl) (hw.append hlast)
    · simp [eventLog,advance]

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Memory footprints and cursor progress of the ten score stages -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScorePackets

open BurstRAM SourceTransport SourceOnline TermScores Compression
open scoped Classical Fin.CommRing

variable {w : ℕ} (T : Tables w) (n : ℕ)

theorem Region.selected {a g : ℕ} (X : State a (packingLaneBits a g)) (term stride selectors : Word w)
    (wide : 10 ≤ stride.val) (fit : SelectedArena.Fits X term stride) :
    Region (SelectedArena.scoreTables X term stride selectors) (SelectedArena.motifs X) := by
  let L := SelectedArena.scoreTables X term stride selectors
  let N := SelectedArena.motifs X
  let endRows := term.val+N*stride.val
  have room : endRows+2 < 2^w := by
    change endRows+3+_+_ < 2^w at fit; omega
  have base : L.scoreBase.val = endRows := by
    change endRows % (2^w) = endRows
    exact Nat.mod_eq_of_lt (by omega)
  have le : N ≤ N*stride.val := Nat.le_mul_of_pos_right _ (by omega)
  have row (i : ℕ) (hi : i < N) : i*stride.val + stride.val ≤ N*stride.val := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right stride.val hi
  have hs : L.termBase.val = term.val := rfl
  have st : L.termStride.val = stride.val := rfl
  have hEnd : endRows = term.val+N*stride.val := rfl
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · intro l
    have hl : l.toNat ≤ 1 := by cases l <;> decide
    change term.val ≤ (counter L l).val
    rw [counter,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,base,Nat.mod_eq_of_lt (by omega)]
    omega
  · change term.val ≤ (endRows+2)%(2^w)
    rw [Nat.mod_eq_of_lt room]; omega
  · intro i hi
    have h := row i hi
    change term.val ≤ (TermScores.repetitions L _).val
    rw [repetitions_val L (by rw [hs,st]; omega),hs]; omega
  · intro j i hi
    have h := row i hi
    have hc : (SelectedScore.axes (w := w) j).coordinate.val ≤ j.val := Nat.mod_le ..
    change term.val ≤ (TermScores.payload L _ _).val
    rw [payload_val L _ (by rw [hs,st]; have := j.isLt; omega),hs]; omega

private theorem worker_access (region : Region T n) (j : Fin 8) (mem : Memory w) (k : ℕ) (hk : k < n) :
    Reads (T.termBase.val ≤ ·) (workerReport T (SelectedScore.axes j) mem (word k)).events ∧
      Writes (T.termBase.val ≤ ·) (workerReport T (SelectedScore.axes j) mem (word k)).events := by
  constructor
  · intro a v ha
    simp only [workerReport,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,
      reduceCtorEq,Event.read.injEq,and_false,or_false,false_or] at ha
    rcases ha with (⟨rfl,_⟩ | ⟨rfl,_⟩) | ⟨rfl,_⟩
    exacts [region.repetitions _ hk,region.payload _ _ hk,region.counters _]
  · intro a v ha
    simp only [workerReport,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,
      reduceCtorEq,Event.write.injEq,and_false,or_false,false_or] at ha
    obtain ⟨rfl,_⟩ := ha
    exact region.counters _

open _root_.OAI.Computability.VPVNP.CompressorRecords.TermScores (word_succ)

private theorem axis_progress (region : Region T n) (j : Fin 8) (left k : ℕ) (endAt : k+left=n)
    (mem : Memory w) (rs : List (Report w))
    (run : runSegment (workerMachine T (SelectedScore.axes j)).program 27 (some (word k)) mem
      (List.replicate left []) = some rs) :
    Progress (word n) (word k) rs ∧ Reads (T.termBase.val ≤ ·) (eventLog rs) ∧
      Writes (T.termBase.val ≤ ·) (eventLog rs) := by
  induction left generalizing k mem rs with
  | zero =>
    have e : [] = rs := Option.some.inj run
    subst rs
    rw [Nat.add_zero] at endAt
    subst k
    exact ⟨.done le_rfl,by simp [Reads,eventLog],by simp [Writes,eventLog]⟩
  | succ left ih =>
    have hk : k < n := by omega
    have active : word (w := w) k < word n := Fin.lt_def.mpr (by
      change k%(2^w)<n%(2^w)
      rw [Nat.mod_eq_of_lt (hk.trans region.rows),Nat.mod_eq_of_lt region.rows]; exact hk)
    let head := workerReport T (SelectedScore.axes j) mem (word k)
    rw [List.replicate_succ,runSegment,execute_worker] at run
    obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp run
    change runSegment _ _ (some (word k+1)) (after mem head.events) (List.replicate left []) = some tail at ht
    rw [word_succ] at ht
    obtain ⟨prog,rd,wr⟩ := ih (k+1) (by omega) _ tail ht
    have acc := worker_access T n region j mem k hk
    exact ⟨.next active (congrArg some (word_succ k)) prog,
      fun a v hv => (List.mem_append.mp hv).elim (acc.1 a v) (rd a v),
      fun a v hv => (List.mem_append.mp hv).elim (acc.2 a v) (wr a v)⟩

theorem Native.bounds (region : Region T n) (j : Stage) (mem : Memory w) (rs : List (Report w))
    (h : Native T n j mem rs) : Progress (word (j.limit n)) 0 rs ∧
    Reads (T.termBase.val ≤ ·) (eventLog rs) ∧ Writes (T.termBase.val ≤ ·) (eventLog rs) := by
  have pos : (0 : Word w) < 1 := Fin.lt_def.mpr (by
    change 0 < 1%(2^w); rw [Nat.mod_eq_of_lt region.one]; decide)
  have h₀ : T.termBase.val ≤ T.scoreBase.val := (counter_false T) ▸ region.counters false
  have h₁ : T.termBase.val ≤ (T.scoreBase+1).val := region.counters true
  cases j with
  | axis j => exact axis_progress T n region j n 0 (Nat.zero_add _) mem rs h
  | clear =>
    subst rs
    refine ⟨.next pos rfl (.done le_rfl),?_,?_⟩
    · simp [Reads,eventLog,advance,clearReport]
    · intro a v ha
      simp [eventLog,advance,clearReport] at ha
      rcases ha with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  | compare =>
    subst rs
    refine ⟨.next pos rfl (.done le_rfl),?_,?_⟩
    · intro a v ha
      simp [eventLog,advance,compareReport] at ha
      rcases ha with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
    · intro a v ha
      simp [eventLog,advance,compareReport] at ha
      obtain ⟨rfl,_⟩ := ha; exact region.level

private theorem Native.writes_walk {stages : List Stage} {mem : Memory w} {rs : List (Report w)}
    (region : Region T n) (h : SourceWalk (Native T n) stages mem rs) :
    Writes (T.termBase.val ≤ ·) (eventLog rs) := by
  induction h with
  | done => simp [Writes,eventLog]
  | next head _ ih =>
    have wr := (head.bounds T n region _ _ _).2.2
    intro a v ha
    rw [eventLog,List.flatMap_append] at ha
    exact (List.mem_append.mp ha).elim (wr a v) (ih a v)

/-- The actual score run leaves the old level header and every earlier
allocation untouched. -/
theorem score_frame (mem : Memory w) (rs : List (Report w))
    (execute : TermScores.run T n (List.ofFn SelectedScore.axes) mem = some rs)
    (region : Region T n) (x : ℕ) (hx : x < T.termBase.val) :
    after mem (eventLog rs) x = mem x := by
  obtain ⟨logs,hw,he⟩ := walk T n mem rs execute
  rw [← he]
  exact after_outside mem (Native.writes_walk T n region hw) (Nat.not_le_of_lt hx)

end CompressorRecords.ScorePackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreVisits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Typed planner launches for the score workers -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open scoped Fin.CommRing

open BurstRAM TermScores SourceTransport SourceOnline DescriptorSpace PhaseRecipe

variable {w : ℕ} (I : SelectedPlan.Inputs) (pub : Fin 5 → Word w) (st : Word w) (mem : Memory w)

theorem Stage.fuel_le (j : Stage) : j.fuel ≤ 27 := by cases j <;> simp [Stage.fuel]

theorem supported (D : ℕ → Prop) (j : Stage) (term : I.termBase.ReadsFrom D pub st mem)
    (motifs : I.motifs.ReadsFrom D pub st mem) :
    HeaderOperands.Supported D pub st mem (j.visit I) := by
  have score : (SelectedPlan.scoreBase I).ReadsFrom D pub st mem := ⟨term,motifs,trivial⟩
  cases j with
  | clear => exact ⟨trivial,trivial,fun _ => score⟩
  | axis j =>
    refine ⟨trivial,motifs,?_⟩
    intro u; change (SelectedPlan.axisBank I j u).ReadsFrom D pub st mem
    fin_cases u <;> first | exact term | exact score | trivial
  | compare =>
    refine ⟨trivial,trivial,?_⟩
    intro u; fin_cases u
    exacts [score,⟨score,trivial⟩]

variable (T : Tables w) (n : ℕ)

theorem Native.run (D : Layout) (low : levelStart D 0 ≤ T.termBase.val) (region : Region T n)
    (values : Readback I pub st mem T n) (j : Stage) (rs : List (Report w)) (h : Native T n j mem rs) :
    HeaderPacket.Run D pub st (j.visit I) mem rs j.fuel (List.replicate (j.limit n) []) := by
  have bounds := h.bounds T n region j mem rs
  have pos : 0 < j.fuel := by cases j <;> simp [Stage.fuel]
  have initial : (j.visit I).initial.eval pub st mem = 0 := by cases j <;> rfl
  have stop : (j.visit I).stop.eval pub st mem = word (j.limit n) := by
    cases j <;> first | rfl | exact values.rows
  refine ⟨pos,?_,(initial ▸ stop ▸ bounds.1),fun a v ha => low.trans (bounds.2.1 a v ha),
    fun a v ha => low.trans (bounds.2.2 a v ha)⟩
  cases j with
  | clear =>
    subst rs
    change runSegment (((SelectedPlan.clear I).worker.table.instantiate w
      (fun _ => (SelectedPlan.scoreBase I).eval pub st mem)).program) 7 (some 0) mem [[]] = _
    rw [values.score,runSegment,SelectedPlan.clear_native]; rfl
  | compare =>
    subst rs
    have bank : (fun u : Fin 2 => (![SelectedPlan.scoreBase I,SelectedPlan.layoutCell I] u).eval pub st mem) = ![T.scoreBase,T.levelCell] := by
      funext u; fin_cases u
      exacts [values.score,values.cell]
    change runSegment ((SelectedPlan.compareTable.instantiate w (fun u : Fin 2 => (![SelectedPlan.scoreBase I,SelectedPlan.layoutCell I] u).eval pub st mem)).program) 10 (some 0) mem [[]] = _
    rw [bank,runSegment,SelectedPlan.compare_native]; rfl
  | axis j =>
    have bank : (fun u => (SelectedPlan.axisBank I j u).eval pub st mem) = params T (SelectedScore.axes j) := by
      funext u; fin_cases u <;> first | exact values.term | exact values.stride | exact values.score | exact values.selectors | rfl
    change runSegment (((PrimedStackRAM.template TermScores.worker 0).instantiate w
      (fun u => (SelectedPlan.axisBank I j u).eval pub st mem)).program) 27 (some 0) mem (List.replicate n []) = _
    rw [bank]; exact h

end CompressorRecords.ScorePackets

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two shrinking term packets in the repeated online block

The gather occupies ordinal 20 of its shrinking substep, and the fused
term selector occupies ordinal 21. The stage occurrences retain the
original resetting instruction programs, physical operands, bit streams
and reports when placed into the global script.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkTermOnline

open BurstRAM BlockPlanner Compression Schedule DescriptorSpace ShrinkBlockInputs ShrinkTermPackets
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

theorem prior_length : (prior B i).length = 20 := by
  simp only [prior,List.length_append,BlockHeaderPlan.substep_length,GreedyLevelPlan.visits_length,ShrinkBundlePlan.visits_length]

end CompressorRecords.ShrinkTermOnline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The score packet group in the complete repeated block program

At the 22nd offset of each shrinking substep the actual ten visits clear both
accumulators, read the eight selected coordinates and publish the chosen bit.
The reports leave the same post-memory as the verified selected score run.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open BurstRAM Compression BlockPlanner ShrinkBlockInputs DescriptorSpace SourceTransport PhaseRecipe Schedule
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
local notation "script₀" => BlockProgram.script B
local notation "O" => BlockProgram.arena B i.val 0
local notation "I" => selectedInputs B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0)

theorem before_length : (window B i).before.length = (BlockIndex.earlier B i).length+22 := by
  change ((BlockIndex.earlier B i ++ ShrinkTermOnline.prior B i) ++ termVisits B i O).length = _
  rw [List.length_append,List.length_append,ShrinkTermOnline.prior_length,termVisits_length]

variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (base : Word w) (positions blocks t : ℕ)
local notation "W" => window B i
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog script₀)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first₀" => Script.levelsPerBlock script₀ * t
local notation "st" => (levelStart L (first₀) : Word w)
local notation "D" => Window.operandRegion script₀ L base
local notation "H" => levelStart L 0
local notation "head" => levelStart L (first₀+i.val)
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "table" => SelectedArena.scoreTables X term (10 : Word w) (B.shrink.selectorBits : Word w)
local notation "N" => SelectedArena.motifs X
local notation "Pkt" => SourceWalk.Packet (SourceOnline.Visit script₀ w) w

private theorem paths {tab : TermScores.Tables w} {n : ℕ} {js : List Stage} {m : Memory w} {rs : List (Report w)}
    (h : SourceWalk (Native tab n) js m rs) :
    branchPaths rs = List.replicate ((js.map (Stage.limit n)).sum) [] := by
  induction h with
  | done => rfl
  | @next j js m xs ys hs _ ih =>
    have eq : branchPaths xs = List.replicate (j.limit n) [] := by
      cases j with
      | axis j => exact ((runSegment_iff ..).mp hs).2.2
      | clear => subst xs; rfl
      | compare => subst xs; rfl
    rw [branchPaths,List.map_append,← branchPaths,← branchPaths,eq,ih,List.map_cons,List.sum_cons,List.replicate_add]

set_option maxHeartbeats 1200000 in
private theorem raw {js : List Stage} {mem : Memory w} {rs : List (Report w)}
    (run : SourceWalk (Native table N) js mem rs)
    (region : Region table N)
    (room : ShrinkInput.termEnd X start 10 < 2^w) (before : head+60 < start)
    (fit : H < 2^w) (header : ShrinkHeaderReads.Header i X T start L (first₀) mem)
    (pitch : mem (pub 1-1).val = (levelWords L : Word w)) :
    SourceWalk (Window.Raw (A:=script₀) L base t 27) (js.map (Stage.visit I)) mem rs := by
  have low : H ≤ head := levelStart_mono L (Nat.zero_le _)
  have lower := start_le_term i X start room
  have control := Window.lowCells (A:=script₀) L base rfl rfl fit
  induction run with
  | done => exact .done _
  | @next j js m xs ys hs _ ih =>
    have entry : LevelFields.Entry L (first₀) pub st m := ⟨rfl,pitch⟩
    have ev := term_values B i X T start pub st m (header.reads B entry) room
    have sup := term_support B i X T start pub st m header entry D (Or.inr (.inl rfl))
      (fun z _ => Or.inr (.inr (low.trans (Nat.le_add_right ..))))
    have score : (SelectedPlan.scoreBase I).eval pub st m = (table).scoreBase := by
      change (I).termBase.eval pub st m + (I).motifs.eval pub st m * (10 : Word w) = _
      rw [ev.1,ev.2]
      have tr : ((term).val : Word w) = term := Fin.ext (Nat.mod_eq_of_lt (term).isLt)
      have ten : 10 < 2^w := by
        have h := region.one
        have h₀ := header.room; omega
      change _ = (((term).val + N*(10 : Word w).val : ℕ) : Word w)
      have hten : (10 : Word w).val = 10 := Nat.mod_eq_of_lt ten
      rw [hten,Nat.cast_add,Nat.cast_mul,tr,Nat.cast_ofNat]
    have cell : (SelectedPlan.layoutCell I).eval pub st m = (table).levelCell := by
      change (SelectedPlan.scoreBase I).eval pub st m + 2 = _
      rw [score]
      change ((_ : ℕ) : Word w)+2 = ((_+2 : ℕ) : Word w)
      rw [Nat.cast_add,Nat.cast_ofNat]
    have values : Readback I pub st m table N := ⟨ev.2,ev.1,rfl,rfl,score,cell⟩
    have packet := hs.run I pub st m table N L (by change H ≤ (term).val; omega) region values j xs
    have bounds := hs.bounds table N region j m xs
    have keep (x : ℕ) (hx : x < start) : after m (eventLog xs) x = m x :=
      after_outside m bounds.2.2 (show ¬(term).val ≤ x by omega)
    have gap : (pub 1-1).val < start := by
      have h : (pub 1-1).val < H := control.2
      omega
    exact .next ⟨j.fuel,List.replicate (j.limit N) [],j.fuel_le,packet,supported I pub st m D j sup.2 sup.1⟩
      (ih (header.keep_below before keep) ((keep _ gap).trans pitch))

set_option maxHeartbeats 1800000 in
/-- Install all ten score visits at the true shrinking substep, from the
executed score run in the selected branch. The group has its exact post-memory
and one empty choice stream per actual worker call. -/
theorem group (cap : ℕ) (mem : Memory w) (scores : List (Report w))
    (execute : TermScores.run table N (List.ofFn SelectedScore.axes) mem = some scores)
    (live : t < blocks) (room : ShrinkInput.termEnd X start 10 < 2^w) (before : head+60 < start)
    (selectedFit : SelectedArena.Fits X term (10 : Word w))
    (header : ShrinkHeaderReads.Header i X T start L (first₀) mem)
    (rows : mem (pt).rows.val = (directoryRows L : Word w)) (pitch : mem (pub 1-1).val = (levelWords L : Word w))
    (clock : SourceOnline.scanCap script₀ 27 ≤ cap) :
    ∃ ps : List Pkt, SourceOnline.Group script₀ L base cap ((script₀).initial.length+t*(script₀).block.length+
        (BlockIndex.earlier B i).length+22) (directoryRows L) mem ps ∧
      ps.map (fun p => p.stage.phase) = (W).indices ∧
      eventLog (ps.flatMap SourceWalk.Packet.reports) = eventLog scores ∧
      ps.flatMap (fun p => p.stage.choices) = List.replicate (8*N+2) [] := by
  obtain ⟨logs,hs,events⟩ := walk table N mem scores execute
  have low := levelStart_mono L (Nat.zero_le (first₀+i.val))
  have hroom := header.room
  have ten : 10 < 2^w := by omega
  have region := Region.selected X term (10 : Word w) (B.shrink.selectorBits : Word w)
    (show 10 ≤ (10 : Word w).val by change 10 ≤ 10%(2^w); rw [Nat.mod_eq_of_lt ten]) selectedFit
  have hi : H < 2^w := by omega
  have hrs := raw B i X T start base positions blocks t hs region room before hi header pitch
  have clocks (j : Fin (script₀).size) :
      ((script₀).plan.recipes j).2.code.length+1+2*Online.N (script₀).size (script₀).size+5 ≤ cap ∧
      27+3+4*(((script₀).catalog j).params+1)+2*Online.N (script₀).size (script₀).size+5 ≤ cap :=
    SourceOnline.scanCap_clocks (p:=⟨HeaderPacket.attach script₀ j pub st mem 27 [],mem,[]⟩) 27 le_rfl clock
  obtain ⟨ps,gp,ids,logEq⟩ := (W).group L base t rfl rfl hi cap 27 mem logs hrs rows pitch
    (PublishedHeads.windowLive B base positions blocks t W live) (fun j _ => (clocks j).1) (fun j _ => (clocks j).2)
  refine ⟨ps,?_,ids,(congrArg eventLog logEq).trans events,?_⟩
  · rw [before_length,Nat.add_assoc] at gp
    convert gp using 1 <;> first | (with_reducible_and_instances rfl) | (omega)
  · rw [PublishedHeads.chronological_tapes mem ps gp.chronological,logEq,paths hs]
    congr 1
    simp [stages,Stage.limit]; omega

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotOrdinals
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guarded cursors of the shrinking slot program

Each successful slot worker advances the dense ordinal by exactly one,
including the guarded append into an owner's row. A run whose writes lie
outside the active scheduler controls passes every dispatch guard when
the initial row is ready and its exclusive stop fits the word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan.Scheduled

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Schedule
open scoped Fin.CommRing

variable {w d : ℕ}

private theorem result_of_run {Q : Type*} {M : BurstRAM.Program w Q} {f : ℕ} {i : Word w}
    {m : Memory w} {r : Report w} {es : List (Event w)}
    (known : execute M f (M.start i) m [] = some ⟨es,some (i+1)⟩)
    (run : execute M f (M.start i) m [] = some r) : r.result = some (i+1) :=
  congrArg Report.result (Option.some.inj (run.symm.trans known))

private theorem append_result (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (r : Report w) :
    let M := (template collectPreimage 3).instantiate w p
    execute M.program 23 (M.program.start i) m [] = some r → r.result = some (i+1) := by
  intro M run
  by_cases h : i < p 0 ∧ ownerAt p m i < p 2 ∧ m (countAt p (ownerAt p m i)).val < p 4
  · exact result_of_run (collectPreimage_native p m i h.1 h.2.1 h.2.2) run
  · change execute M.program (1+collectPreimage.length) ⟨M.entry,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _ at run
    rw [execute_template,run_eq_trace,collectPreimage_invalid p i _ m h] at run
    contradiction

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFillFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe addresses in the shrinking slot array passes

The append pass reads the owner and count columns and writes the count and row
columns. Scattering the resulting real rows, or the base-mate permutation, reads
the forward column and writes the inverse column. These bounds apply to the
actual chronological event log, so a scheduler can change unrelated control cells
and replay the same native calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotFillFootprint

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectPreimage_reject)
open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

variable {w : ℕ}

private theorem append_visit {p : Fin 6 → Word w} (regions : RowRegions p) (m : Memory w) (i : Word w)
    (hi : i < p 0) (ho : ownerAt p m i < p 2) (hcap : m (countAt p (ownerAt p m i)).val < p 4) :
    Reads (AppendReads p) (collectEvents p m i) ∧ Writes (AppendWrites p) (collectEvents p m i) := by
  let u := ownerAt p m i
  let len := m (countAt p u).val
  have hb := regions.ownersBeforeCounts
  have hw := (p 3).isLt
  have hfit := regions.rowsFit
  change i.val < (p 0).val at hi
  change u.val < (p 2).val at ho
  change len.val < (p 4).val at hcap
  have oaddr : InColumn (p 1).val (p 0).val (p 1 + i).val := by
    rw [InColumn, Fin.val_add, Nat.mod_eq_of_lt (by omega)]; omega
  have caddr : InColumn (p 3).val (p 2).val (countAt p u).val := by
    rw [InColumn, countAt_val regions ho]; omega
  have mul := Nat.mul_le_mul_right (p 4).val (Nat.succ_le_of_lt ho)
  rw [Nat.succ_mul] at mul
  have daddr : InColumn (p 5).val ((p 2).val*(p 4).val) (rowAt p u + len).val := by
    rw [InColumn, Fin.val_add, rowAt_val regions ho, Nat.mod_eq_of_lt (by omega)]; omega
  constructor <;> intro a v h
  · simp only [collectEvents, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
      Event.read.injEq] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl oaddr
    · exact .inr caddr
  · simp only [collectEvents, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
      Event.write.injEq] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inr daddr
    · exact .inl caddr

/-- Native append bounds for a successful partial or complete scan. The guards
on each call suffice for these bounds even with arbitrary starting memory. -/
theorem append_run {p : Fin 6 → Word w} (regions : RowRegions p) {m : Memory w} {i : Word w}
    {steps : ℕ} {rs : List (Report w)}
    (run : runSegment ((template collectPreimage 3).instantiate w p).program 23 (some i) m
      (List.replicate steps []) = some rs) :
    Reads (AppendReads p) (eventLog rs) ∧ Writes (AppendWrites p) (eventLog rs) := by
  induction steps generalizing m i rs with
  | zero =>
    change some [] = some rs at run
    cases run
    simp [eventLog, Reads, Writes]
  | succ steps ih =>
    rw [List.replicate_succ, runSegment] at run
    by_cases ok : i < p 0 ∧ ownerAt p m i < p 2 ∧ m (countAt p (ownerAt p m i)).val < p 4
    · rw [collectPreimage_native p m i ok.1 ok.2.1 ok.2.2] at run
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp run
      obtain ⟨tr, tw⟩ := ih ht
      obtain ⟨hr, hw⟩ := append_visit regions m i ok.1 ok.2.1 ok.2.2
      exact ⟨fun a v h => (List.mem_append.mp h).elim (hr a v) (tr a v),
        fun a v h => (List.mem_append.mp h).elim (hw a v) (tw a v)⟩
    · rw [collectPreimage_reject p m i ok] at run
      cases run

open SlotLevel

end CompressorRecords.SlotFillFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedScans
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Progress and address bounds of selected layout and child-directory scans -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkHistoryTrace

open BurstRAM Compression PrimedStackRAM SourceTransport SelectedArena
open scoped Fin.CommRing Classical

variable {w : ℕ}

theorem emptyScanned {Q : Type*} (P : BurstRAM.Program w Q) (f : ℕ)
    (advance : ∀ m i r, execute P f (P.start i) m [] = some r → r.result=some (i+1))
    {j n N : ℕ} (size : j+n=N) (m : Memory w) (rs : List (Report w))
    (run : runSegment P f (some (j : Word w)) m (List.replicate n [])=some rs) :
    StageFrame.Scanned j N rs := by
  induction n generalizing j rs m with
  | zero =>
    change some []=some rs at run
    rw [← Option.some.inj run,show j=N by omega]
    exact .done _
  | succ n ih =>
    rw [List.replicate_succ,runSegment] at run
    cases head : execute P f (P.start (j : Word w)) m [] with
    | none => rw [head] at run; contradiction
    | some r =>
      rw [head] at run
      obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp run
      have ret := advance m (j : Word w) r head
      rw [← Nat.cast_add_one] at ret
      rw [ret] at ht
      exact .next (by omega) ret (ih (by omega) _ tail ht)

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.Scheduled (append_result)

theorem append_scanned (p : Fin 6 → Word w) (n : ℕ) (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template collectPreimage 3).instantiate w p).program 23 (some 0) m (List.replicate n [])=some rs) :
    StageFrame.Scanned 0 n rs :=
  emptyScanned _ _ (append_result p) (Nat.zero_add n) m rs run

theorem clear_scanned (b : Word w) (n : ℕ) (room : b.val+n ≤ 2^w) (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template SliceRAM.clearOps 0).instantiate w (fun _ => b)).program 8 (some 0) m (List.replicate n [])=some rs) :
    StageFrame.Scanned 0 n rs ∧ Reads (fun _ => False) (eventLog rs) ∧
      Writes (SlotFillFootprint.InColumn b.val n) (eventLog rs) := by
  obtain ⟨hs,_,hr,hw⟩ := StageFrame.scan _ 8 0 n (fun _ _ => True)
    (fun _ i => (SliceRAM.clearReport b i).events) (fun _ => False) (SlotFillFootprint.InColumn b.val n)
    (fun j _ _ mem => SliceRAM.clearVisit_native b (j : Word w) mem) (fun j _ hj mem _ => by
      have addr : (b+(j : Word w)).val=b.val+j := by
        rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show j<2^w by omega),Nat.mod_eq_of_lt (show b.val+j<2^w by omega)]
      refine ⟨trivial,?_,?_⟩
      · intro a v h; simp [SliceRAM.clearReport] at h
      · intro a v h
        simp [SliceRAM.clearReport] at h
        rw [h.1,addr]; exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)
    (Nat.zero_le n) m rs trivial (by simpa only [Nat.sub_zero,Nat.cast_zero] using run)
  exact ⟨hs,hr,hw⟩

end CompressorRecords.ShrinkHistoryTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedTailPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four chronological placement, role and child-directory packets -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedTailPackets

open BurstRAM Compression BlockPlanner PhaseRecipe SourceTransport DescriptorSpace SelectedArena
open ShrinkHistoryTrace
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (I : SelectedPlan.Inputs) (X : State a (packingLaneBits a g))
  (term : Word w) (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w)
local notation "stride" => (I.termStride : Word w)
local notation "selectors" => (I.selectorBits : Word w)

variable (D : ℕ → Prop) (pub : Fin 5 → Word w) (st : Word w)
open SelectedPlan in
private theorem supported (m : Memory w) (h : Footprint I D pub st m)
    (layoutAddr : D ((layoutCell I).eval pub st m).val) :
    ∀ v ∈ tail I a, HeaderOperands.Supported D pub st m v := by
  let safe := fun (e : Expr) => e.ReadsFrom D pub st m
  have sc : safe (scoreBase I) := ⟨h.term,h.motifs,trivial⟩
  have pl : safe (placementBase I) := ⟨sc,trivial⟩
  have co (c : Fin 4) : safe (placementColumn I c) := ⟨pl,trivial,h.sites⟩
  have ro : safe (roleBase I) := ⟨pl,trivial,h.sites⟩
  have en : safe (roleEnd I) := ⟨ro,trivial,h.slots⟩
  have rows : safe (childRows I) := ⟨en,h.newSites⟩
  have la : safe (layout I) := ⟨⟨sc,trivial⟩,layoutAddr⟩
  intro v hv
  simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · refine ⟨trivial,h.sites,?_⟩
    intro j; change (placementBank I j).ReadsFrom D pub st m
    fin_cases j <;> first | exact h.prior _ | exact la | exact co _
  · refine ⟨trivial,h.slots,?_⟩
    intro j; change (rolesBank I j).ReadsFrom D pub st m
    fin_cases j <;> first | exact h.prior _ | exact h.oldOut | exact co _ | exact ro | trivial
  · exact ⟨trivial,h.newSites,fun _ => en⟩
  · refine ⟨trivial,h.sites,?_⟩
    intro j; change (childBank I a j).ReadsFrom D pub st m
    fin_cases j <;> first | exact h.sites | exact h.newSites | exact co _ | exact rows | exact en | trivial

variable (L : DescriptorSpace.Layout)
local notation "H" => levelStart L 0

private theorem packet (v : BlockPlanner.Visit) (n f : ℕ) (bank : Fin v.worker.params → Word w) (m : Memory w) (rs : List (Report w))
    (pos : 0<f) (hf : f≤65) (size : n<2^w) (start : v.initial.eval pub st m=0) (stop : v.stop.eval pub st m=(n : Word w))
    (args : (fun j => (v.params j).eval pub st m)=bank)
    (run : runSegment (v.worker.table.instantiate w bank).program f (some 0) m (List.replicate n [])=some rs)
    (shape : StageFrame.Scanned 0 n rs) (rd : Reads (H≤·) (eventLog rs)) (wr : Writes (H≤·) (eventLog rs))
    (supp : HeaderOperands.Supported D pub st m v) : Source D pub st L v m rs := by
  refine ⟨f,List.replicate n [],hf,⟨pos,?_,?_,rd,wr⟩,supp⟩
  · dsimp only; rw [args,start]; exact run
  · rw [start,stop]; exact shape.toProgress size

open _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedFinish (room_vals)

set_option maxHeartbeats 1200000 in
/-- Each of the four visits uses the memory left by its predecessor,
including the selected layout bit and the newly materialized owner column. -/
theorem walk {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
    (s : SelectedScore.Selection B X) (m : Memory w) (p : SelectedStage.Passes w) (q : SelectedFinish.Passes w)
    (exec : SelectedStage.Execution X term stride selectors p₀ T m p)
    (stored : SelectedStage.Stored B X term stride p₀ s m p)
    (built : SelectedFinish.Built B X term stride selectors p₀ s m p q)
    {side : Bool} (hp : ShrinkRAM.Params p₀ a (Shrink.colors a) (Shrink.J a) g side)
    (old : OldInputs X term stride p₀ T) (room : SelectedFinish.stop X term stride ≤ 2^w)
    (floor : H≤ inputFloor p₀) (oldOut : H≤T.actualOut.val) (termFloor : H≤term.val)
    (data : ∀ x, H≤x → D x)
    (raw : ∀ r ∈ inputs m p q, SelectedPlan.Reads I X p₀ T term pub st r ∧ Footprint I D pub st r) :
    SourceWalk (Source D pub st L) (tail I a) (p.afterScores m) (reports p q) := by
  obtain ⟨fit,cval,rval⟩ := room_vals X term stride room
  let sh : Fin 14 → Word w := selectedWords X term stride p₀ (p.afterScores m)
  let bank := SelectedFinish.params X term stride sh
  let area := SelectedFinish.areas X term stride p₀ ((p.afterScores m) (origin X term stride+2)) room
  have prec : ShrinkPreimages.Areas X sh (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) := area
  have sizes := prec.dimensions
  have fN : ShrinkPreimages.oldCount X<2^w := sizes.1 ▸ (bank 0).isLt
  have fV : ShrinkPreimages.newCount X<2^w := sizes.2.1 ▸ (bank 2).isLt
  have endFit : placementBase X term stride+4*positions X+4*DemandRAM.absoluteCount X < 2^w := fit
  have gN : DemandRAM.oldCount X < 2^w := by rw [DemandRAM.count_eq X]; omega
  have cLo : H ≤ SelectedFinish.countStart X term stride := by
    change H≤term.val+motifs X*(stride).val+3+4*positions X+4*DemandRAM.absoluteCount X
    omega
  have pLo : H ≤ placementBase X term stride := by change H≤term.val+motifs X*(stride).val+3; omega
  have rLo : H ≤ roleBase X term stride := pLo.trans (Nat.le_add_right ..)
  have here (r : Memory w) (hr : r ∈ inputs m p q) (v : BlockPlanner.Visit) (hv : v ∈ tail I a) :
      HeaderOperands.Supported D pub st r v := by
    obtain ⟨read,feet⟩ := raw r hr
    apply supported I D pub st r feet _ v hv
    apply data
    change H ≤ ((SelectedPlan.scoreBase I).eval pub st r+2).val
    rw [SelectedPlan.score_head I X p₀ T term pub st r read,← (Nat.cast_ofNat (R := Word w) (n := 2)),← Nat.cast_add,Fin.val_natCast]
    have hf : origin X term stride+2<2^w := by change origin X term stride+3+_+_<2^w at endFit; omega
    rw [Nat.mod_eq_of_lt hf]; change H≤term.val+motifs X*(stride).val+2; omega
  obtain ⟨pr,pw,rr,rw'⟩ := selected_access B X term stride selectors p₀ T s m p exec stored old hp fit
  have pl := (raw (p.afterScores m) (by simp [inputs])).1
  have ro := (raw (p.afterPositions m) (by simp [inputs])).1
  have cl := (raw (p.final m) (by simp [inputs])).1
  have ap := (raw (q.middle (p.final m)) (by simp [inputs])).1
  have posShape : StageFrame.Scanned 0 (positions X) p.positions :=
    emptyScanned _ 65 (fun mem i r h => congrArg Report.result (Option.some.inj (h.symm.trans (ShrinkRAM.visit_native sh mem i))))
      (Nat.zero_add _) _ _ exec.positions
  have roleShape : StageFrame.Scanned 0 (DemandRAM.oldCount X) p.roles :=
    emptyScanned _ 65 (fun mem i r h => congrArg Report.result (Option.some.inj (h.symm.trans (DemandRAM.visit_native _ mem i))))
      (Nat.zero_add _) _ _ exec.roles
  have hpos : Source D pub st L (SelectedPlan.placement I) (p.afterScores m) p.positions :=
    packet D pub st L (SelectedPlan.placement I) (positions X) 65 sh _ _ (by decide) le_rfl fN rfl pl.sites
      (SelectedPlan.placement_bank I X p₀ T term pub st _ pl fit) exec.positions posShape
      (fun a v h => floor.trans (pr a v h).1) (fun a v h => pLo.trans (pw a v h).1)
      (here _ (by simp [inputs]) _ (by simp [tail]))
  have hrole : Source D pub st L (SelectedPlan.roles I) (p.afterPositions m) p.roles :=
    packet D pub st L (SelectedPlan.roles I) _ 65 (demandWords X term stride p₀ T) _ _ (by decide) le_rfl gN rfl ro.slots
      (SelectedPlan.roles_bank I X p₀ T term pub st _ ro) exec.roles roleShape
      (fun a v h => (rr a v h).elim (fun b => oldOut.trans b.1) (fun b => pLo.trans b.1))
      (fun a v h => rLo.trans (rw' a v h).1) (here _ (by simp [inputs]) _ (by simp [tail]))
  obtain ⟨clearShape,cr,cw⟩ := clear_scanned _ _ (prec.countEnd.trans (SelectedFinish.rows X term stride).isLt.le)
    _ _ built.raw.clear
  have hclear : Source D pub st L (SelectedPlan.clearChildren I) (p.final m) q.clear :=
    packet D pub st L (SelectedPlan.clearChildren I) _ 8 (fun _ => SelectedFinish.counts X term stride) _ _ (by decide) (by decide) fV rfl cl.nextSites
      (funext fun _ => roleEnd_value I X term p₀ T pub st _ cl) built.raw.clear clearShape
      (fun a v h => (cr a v h).elim) (fun a v h => (cval.symm ▸ cLo).trans (cw a v h).1)
      (here _ (by simp [inputs]) _ (by simp [tail]))
  have arg := SelectedPlan.child_bank I X p₀ T term pub st _ ap sh rfl
  rw [roleEnd_value I X term p₀ T pub st _ ap,rows_value I X term p₀ T pub st _ ap] at arg
  have own : H ≤ (bank 1).val := by
    change H ≤ (placementWord X term stride 0).val
    rw [column_value X term stride fit,Fin.val_zero,Nat.zero_mul,Nat.add_zero]; exact pLo
  have cnt : H ≤ (bank 3).val := cval.symm ▸ cLo
  have rows : H ≤ (bank 5).val := rval.symm ▸ (cLo.trans (Nat.le_add_right ..))
  obtain ⟨ar,aw⟩ := SlotFillFootprint.append_run prec.regions built.raw.collect
  have happ : Source D pub st L (SelectedPlan.children I a) (q.middle (p.final m)) q.collect :=
    packet D pub st L (SelectedPlan.children I a) _ 23 bank _ _ (by decide) (by decide) fN rfl ap.sites arg built.raw.collect
      (append_scanned _ _ _ _ built.raw.collect)
      (fun a v h => (ar a v h).elim (fun b => own.trans b.1) (fun b => cnt.trans b.1))
      (fun a v h => (aw a v h).elim (fun b => cnt.trans b.1) (fun b => rows.trans b.1))
      (here _ (by simp [inputs]) _ (by simp [tail]))
  exact .next hpos (.next hrole (.next hclear (SourceWalk.singleton happ)))

end CompressorRecords.SelectedTailPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedTailGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing the four selected shrinking scans in the global block -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedTailPackets

open BurstRAM Compression BlockPlanner DescriptorSpace Schedule SourceTransport ShrinkBlockInputs SelectedArena
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
local notation "script₀" => BlockProgram.script B
local notation "I" => selectedInputs B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0)

theorem window_offset : (window B i).before.length = (BlockIndex.earlier B i).length+32 := by
  change ((BlockGroups.shrink B i 4).before++_).length=_
  rw [List.length_append,BlockGroups.shrink_offset]
  change (BlockIndex.earlier B i).length+
    ((BlockHeaderPlan.substep _ _ _ ++ (GreedyLevelPlan.visits _ _ _ _ ++
      (ShrinkBundlePlan.visits _ _ _ _ ++ (termVisits B i _ ++ [])))).length)+_ = _
  simp only [List.length_append,BlockHeaderPlan.substep_length,GreedyLevelPlan.visits_length,
    ShrinkBundlePlan.visits_length,termVisits_length,List.length_nil,List.length_cons,List.length_ofFn]

variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (base : Word w) (positions blocks t : ℕ)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (BlockPlanner.Script.catalog (BlockProgram.script B))) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => BlockPlanner.Script.levelsPerBlock (BlockProgram.script B)*t
local notation "st" => (levelStart L (first) : Word w)
local notation "H" => levelStart L 0
local notation "D" => Window.operandRegion script₀ L base
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "p₀" => ShrinkInput.placementBank X T start
local notation "W" => window B i
local notation "low" => levelStart L (first+i.val)


open _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedFinish (room_vals)

set_option maxHeartbeats 1800000 in
theorem group (s : SelectedScore.Selection B X) (m : Memory w) (p : SelectedStage.Passes w) (q : SelectedFinish.Passes w)
    (exec : SelectedStage.Execution X term 10 (B.shrink.selectorBits : Word w) p₀ T m p)
    (stored : SelectedStage.Stored B X term 10 p₀ s m p)
    (built : SelectedFinish.Built B X term 10 (B.shrink.selectorBits : Word w) p₀ s m p q)
    (hp : ShrinkRAM.Params p₀ (a i) (Shrink.colors (a i)) (Shrink.J (a i)) g false)
    (old : OldInputs X term 10 p₀ T) (termRoom : ShrinkInput.termEnd X start 10 < 2^w)
    (room : SelectedFinish.stop X term 10 ≤ 2^w)
    (header : ShrinkHeaderReads.Header i X T start L (first) (p.afterScores m)) (before : low+60 < start)
    (floor : H ≤ ShrinkHistoryTrace.inputFloor p₀) (outFloor : H≤T.actualOut.val)
    (rows : p.afterScores m (pt).rows.val=(directoryRows L : Word w))
    (pitch : p.afterScores m (pub 1-1).val=(levelWords L : Word w))
    (within : t<blocks) (fit : endAddress L<2^w) (cap : ℕ) (clock : SourceOnline.scanCap script₀ 65 ≤ cap) :
    ∃ ps : List (SourceOnline.Packet script₀ w), SourceOnline.Group script₀ L base cap
      ((script₀).initial.length+t*(script₀).block.length+(BlockIndex.earlier B i).length+32) (directoryRows L) (p.afterScores m) ps ∧
      ps.map (fun r => r.stage.phase) = (W).indices ∧ ps.flatMap SourceWalk.Packet.reports = reports p q ∧
      SourceOnline.post (p.afterScores m) ps=q.final (p.final m) := by
  have baseFit : H < 2^w := (levelStart_mono L (Nat.zero_le _)).trans_lt fit
  have lowBound : H≤low := levelStart_mono L (Nat.zero_le _)
  have hh := Window.lowCells (A:=script₀) L base rfl rfl baseFit
  have termLow := ScorePackets.start_le_term i X start termRoom
  have size : 10<2^w := by have := header.room; omega
  obtain ⟨full,cval,_⟩ := room_vals X term (10 : Word w) room
  obtain ⟨_,wp,_,wr⟩ := ShrinkHistoryTrace.selected_access B X term (10 : Word w) (B.shrink.selectorBits : Word w)
    p₀ T s m p exec stored old hp full
  have pl : start≤placementBase X term (10 : Word w) := termLow.trans (by
    change (term).val ≤ (term).val + _ + 3; omega)
  have rl : start ≤ roleBase X term (10 : Word w) := pl.trans (Nat.le_add_right ..)
  have posKeep (x : ℕ) (hx : x < start) : p.afterPositions m x=p.afterScores m x :=
    after_outside _ wp (fun h => Nat.not_le_of_lt (hx.trans_le pl) h.1)
  have roleKeep (x : ℕ) (hx : x < start) : p.final m x=p.afterScores m x :=
    (after_outside _ wr (fun h => Nat.not_le_of_lt (hx.trans_le rl) h.1)).trans (posKeep x hx)
  let area := SelectedFinish.areas X term 10 p₀ (p.afterScores m (origin X term 10+2)) room
  obtain ⟨_,_,wc⟩ := ShrinkHistoryTrace.clear_scanned _ _ (area.countEnd.trans (SelectedFinish.rows X term 10).isLt.le)
    _ _ built.raw.clear
  have countBound : start≤(SelectedFinish.counts X term 10).val := cval.symm ▸ (rl.trans (Nat.le_add_right ..))
  have clearKeep (x : ℕ) (hx : x < start) : q.middle (p.final m) x=p.afterScores m x :=
    (after_outside _ wc (fun h => Nat.not_le_of_lt (hx.trans_le countBound) h.1)).trans (roleKeep x hx)
  have source (r : Memory w) (hr : r∈inputs m p q) :
      SelectedPlan.Reads I X p₀ T term pub st r ∧ Footprint I D pub st r := by
    have same (x : ℕ) (hx : x < start) : r x=p.afterScores m x := by
      simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl
      · rfl
      · exact posKeep x hx
      · exact roleKeep x hx
      · exact clearKeep x hx
    have entry : LevelFields.Entry L (first) pub st r := ⟨rfl,(same _ (hh.2.trans (lowBound.trans_lt (by omega)))).trans pitch⟩
    exact header_values B i X T start pub st r (header.keep_below before same) entry termRoom size D
      (.inr (.inl rfl)) (fun n _ => .inr (.inr (lowBound.trans (Nat.le_add_right ..))))
  have walk := SelectedTailPackets.walk I X term p₀ T D pub st L B s m p q exec stored built hp old room
    floor outFloor (lowBound.trans ((show low ≤ start by omega).trans termLow)) (fun _ h => Or.inr (Or.inr h)) source
  have budget (j : Fin (script₀).size) :
      ((script₀).plan.recipes j).2.code.length+1+2*Online.N (script₀).size (script₀).size+5 ≤ cap ∧
      65+3+4*(((script₀).catalog j).params+1)+2*Online.N (script₀).size (script₀).size+5 ≤ cap := by
    let e := HeaderPacket.attach script₀ j pub st m 65 []
    exact SourceOnline.scanCap_clocks (p:=⟨e,m,[]⟩) 65 (by rfl) clock
  have live (j : Fin (tail I (a i)).length) : Window.ordinal (A:=script₀) t ((W).index j)<directoryRows L := by
    rw [(W).ordinal_index,BlockProgram.directory_rows,(script₀).calendar_total]
    have pos := ((W).position j).isLt
    have gt := Nat.mul_le_mul_right (script₀).block.length within
    rw [Nat.succ_mul] at gt
    omega
  obtain ⟨ps,hg,ph,rep⟩ := (W).group L base t rfl rfl baseFit cap 65 _ _ walk rows pitch live
    (fun j _ => (budget j).1) (fun j _ => (budget j).2)
  rw [window_offset] at hg
  refine ⟨ps,?_,ph,rep,?_⟩
  · simpa only [Nat.add_assoc] using hg
  · rw [SourceOnline.post,rep,reports,SourceWalk.after_append,SourceWalk.after_append,SourceWalk.after_append]
    rfl

end CompressorRecords.SelectedTailPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourteen selected-geometry visits on each admitted shrinking branch -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedTailPackets

open BurstRAM Compression ShrinkBlockInputs BlockPlanner DescriptorSpace Schedule SourceTransport
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (base : Word w) (positions blocks t : ℕ)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (BlockPlanner.Script.catalog (BlockProgram.script B))) base
local notation "pub" => Schedule.Ports.data pt
local notation "first₀" => BlockPlanner.Script.levelsPerBlock (BlockProgram.script B)*t
local notation "H" => levelStart L 0
local notation "head" => levelStart L (first₀+i.val)
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "p₀" => ShrinkInput.placementBank X T start
local notation "tab" => SelectedArena.scoreTables X term (10 : Word w) (B.shrink.selectorBits : Word w)


private theorem preliminaryFloor {mem : Memory w} (r : ShrinkInput.Run X T start mem)
    (lo : ℕ) (before : lo ≤ start) (inc : ∀ j, lo≤(T.column j).val) :
    lo ≤ ShrinkHistoryTrace.inputFloor p₀ := by
  have h := GreedyArena.bounds start (Fintype.card X.Base) (a i)
  have room := r.greedy.room
  have v₁ : GreedyArena.colorBase start < 2^w := by omega
  have v₂ : GreedyArena.offsetBase start (Fintype.card X.Base) (a i) < 2^w := by omega
  apply le_min
  · apply le_min
    · change lo≤GreedyArena.colorBase start%(2^w); rw [Nat.mod_eq_of_lt v₁]; exact before
    · change lo≤GreedyArena.offsetBase start _ _%(2^w); rw [Nat.mod_eq_of_lt v₂]
      exact before.trans (by unfold GreedyArena.offsetBase; omega)
  · exact le_min (inc 0) (inc 2)

set_option maxHeartbeats 2000000 in
/-- The fixed ten-score and four-directory groups join at the score post-memory.
The branch supplies all native proofs. The returned memory is the entry for
the next resident-directory group. -/
theorem selected_group_oai (s : SelectedScore.Selection B X) (m : Memory w) (fuel cap : ℕ)
    (p : ShrinkBranch.Prefix X T start fuel m)
    (v : ShrinkBranch.Selected B X T start (10 : Word w) (B.shrink.selectorBits : Word w) fuel m p s)
    (fits : ShrinkBranch.PrefixFits B X T start (10 : Word w) fuel) (room : SelectedFinish.stop X term 10 ≤ 2^w)
    (header : ShrinkHeaderReads.Header i X T start L (first₀) p.beforeTerm) (before : head+60 < start)
    (inc : ∀ j, H≤(T.column j).val) (rows : p.beforeTerm (pt).rows.val = (directoryRows L : Word w))
    (pitch : p.beforeTerm (pub 1-1).val = (levelWords L : Word w))
    (within : t<blocks) (fit : endAddress L<2^w) (clock : SourceOnline.scanCap prog 65 ≤ cap) :
    let mem := after p.beforeTerm (eventLog v.terms)
    let ordinal := (prog).initial.length+t*(prog).block.length+(BlockIndex.earlier B i).length+22
    ∃ ps : List (SourceOnline.Packet prog w), SourceOnline.Group prog L base cap ordinal (directoryRows L) mem ps ∧
      ps.length=14 ∧ eventLog (ps.flatMap SourceWalk.Packet.reports)=eventLog v.geometry.reports ∧
      SourceOnline.post mem ps=v.beforeOutput ∧
      ps.flatMap (fun q => q.stage.choices)=List.replicate (selectedCalls X) [] := by
  intro mem ordinal
  let r := v.geometry.placed
  let c := v.geometry.children
  have exec := v.postTerm.placed
  have selected := v.postTerm.selected
  have finish := v.postTerm.geometry
  have ten : 10<2^w := by have := header.room; omega
  have small : (10 : Word w).val=10 := Nat.mod_eq_of_lt ten
  have terms := fits.termRoom
  rw [small] at terms
  have lo := ScorePackets.start_le_term i X start terms
  have h0 : H≤head := levelStart_mono L (Nat.zero_le _)
  have startLo : H ≤ start := by omega
  have baseFit : H<2^w := (levelStart_mono L (Nat.zero_le _)).trans_lt fit
  have hctrl := Window.lowCells (A:=prog) L base rfl rfl baseFit
  have beforeTerm (j : ℕ) (hj : j < start) : mem j=p.beforeTerm j := v.termRun.frame j (.inl (hj.trans_le lo))
  have entryHeader := header.keep_below before beforeTerm
  have rowLo : (pt).rows.val < start := hctrl.1.trans_le startLo
  have pitchLo : (pub 1-1).val < start := hctrl.2.trans_le startLo
  have entryRows := (beforeTerm _ rowLo).trans rows
  have entryPitch := (beforeTerm _ pitchLo).trans pitch
  have selFit : SelectedArena.Fits X term (10 : Word w) := by
    have hn : 0<ShrinkPreimages.oldCount X := Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _)
    change SelectedArena.endAddr X term 10+ShrinkPreimages.newCount X+ShrinkPreimages.oldCount X ≤ _ at room
    change SelectedArena.endAddr X term 10 < _; omega
  have clock27 : SourceOnline.scanCap prog 27 ≤ cap := (show SourceOnline.scanCap prog 27≤SourceOnline.scanCap prog 65 by
    unfold SourceOnline.scanCap; omega).trans clock
  obtain ⟨ps,gp,ids,ev,cs⟩ := ScorePackets.group B i X T start base positions blocks t cap mem r.scores exec.scores
    within terms before selFit entryHeader entryRows entryPitch clock27
  have reg := ScorePackets.Region.selected X term (10 : Word w) (B.shrink.selectorBits : Word w) (small ▸ le_rfl) selFit
  have keep (j : ℕ) (hj : j < start) : r.afterScores mem j=mem j :=
    ScorePackets.score_frame tab (SelectedArena.motifs X) mem r.scores exec.scores reg j (hj.trans_le lo)
  have init := entryHeader.keep_below before keep
  have inputFit : ShrinkInput.stop X start<2^w := by unfold ShrinkInput.termEnd at terms; omega
  have old := (p.input.termInputs (10 : Word w) fits.termRoom).1
  have low := preliminaryFloor i X T start p.input H startLo inc
  obtain ⟨qs,gq,tailIds,tailReports,tailPost⟩ := group B i X T start base positions blocks t s mem r c
    exec selected finish (p.input.bankParams inputFit) old terms room init before low (inc 3)
    ((keep _ rowLo).trans entryRows) ((keep _ pitchLo).trans entryPitch) within fit cap clock
  have len : ps.length=10 := by
    have := congrArg List.length ids
    simpa only [Window.indices,List.length_map,List.length_ofFn,ScorePackets.visits,ScorePackets.length] using this
  have len' : qs.length=4 := by simpa only [Window.indices,List.length_map,List.length_ofFn,tail,List.length_cons,List.length_nil] using congrArg List.length tailIds
  have mid : SourceOnline.post mem ps = r.afterScores mem := congrArg (after mem) ev
  have indexEq : ordinal+ps.length = (prog).initial.length+t*(prog).block.length+(BlockIndex.earlier B i).length+32 := by
    dsimp only [ordinal]; omega
  have join := gp.append (show SourceOnline.Group prog L base cap (ordinal+ps.length) (directoryRows L) (SourceOnline.post mem ps) qs by rwa [mid,indexEq])
  refine ⟨ps++qs,join,by rw [List.length_append,len,len'],?_,?_,?_⟩
  · simp only [List.flatMap_append,eventLog] at ev ⊢
    rw [ev,tailReports]
    simp only [ChosenGeometry.Construction.reports,SelectedStage.Passes.all,reports,List.flatMap_append,List.append_assoc,r,c]
  · rw [SourceOnline.post_append,mid,tailPost]; rfl
  · rw [List.flatMap_append,cs,PublishedHeads.chronological_tapes _ qs gq.chronological,tailReports]
    have paths {Q : Type} {P : BurstRAM.Program w Q} {f : ℕ} {state : Option (Word w)} {mem : Memory w} {n : ℕ} {rs : List (Report w)}
        (run : runSegment P f state mem (List.replicate n [])=some rs) : branchPaths rs=List.replicate n [] :=
      ((runSegment_iff ..).mp run).2.2
    simp only [reports,branchPaths,List.map_append]
    rw [show r.positions.map (fun z => choiceBits z.events)=_ from paths (n:=SelectedArena.positions X) exec.positions,
      show r.roles.map (fun z => choiceBits z.events)=_ from paths (n:=DemandRAM.oldCount X) exec.roles,
      show c.clear.map (fun z => choiceBits z.events)=_ from paths (n:=ShrinkPreimages.newCount X) finish.raw.clear,
      show c.collect.map (fun z => choiceBits z.events)=_ from paths (n:=ShrinkPreimages.oldCount X) finish.raw.collect]
    simp only [← List.replicate_add,selectedCalls]

end CompressorRecords.SelectedTailPackets

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.SelectedTailPackets.selected_group_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.SelectedTailPackets.selected_group_oai.{u_1}
