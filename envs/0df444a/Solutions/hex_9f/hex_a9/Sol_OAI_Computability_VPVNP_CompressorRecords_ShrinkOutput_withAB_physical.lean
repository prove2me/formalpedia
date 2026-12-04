-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.withAB_physical
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:46.353628+00:00
-- url     : https://prove2.me/submissions/273b3c44-4e59-48d1-821e-f212d7075418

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
import Theorems.hex_ba.hex_05.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkOutput_finish_after_sweep_at

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded incidence lists in the descriptor scans

The third scan of Appendix E appends old-position and role identifiers to bounded lists at
their new owners. In the first scan the same operation records members of each wire bundle.
The arrays store the count and the contiguous identifier slots separately. The code below
executes one insertion in the burst RAM. Its three external probes and seven instructions
are independent of the payload width described by the identifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Under the row address bounds, the post-state represents the old list followed by the
new identifier, in the order in which the outer scan visits its incidences. -/
theorem appendRecord_represents {mem : Memory w} {count row cap value : Word w}
    {xs : List (Word w)} (hrep : rowRepresents mem count row xs)
    (hcap : xs.length < cap.val) (hfit : row.val + cap.val ≤ 2 ^ w)
    (hdisjoint : count.val < row.val ∨ row.val + cap.val ≤ count.val) :
    rowRepresents
      (writeMemory (writeMemory mem (row + mem count.val) value)
        count (mem count.val + 1)) count row (xs ++ [value]) := by
  obtain ⟨hlen, hvals⟩ := hrep
  have hadd : (row + mem count.val).val = row.val + xs.length := by
    rw [Fin.val_add, hlen, Nat.mod_eq_of_lt (by omega)]
  have hplus : (mem count.val + 1).val = xs.length + 1 := by
    have hv := cap.isLt
    have h1 : 1 % (2^w) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, Fin.val_one' _, h1, hlen, Nat.mod_eq_of_lt (by omega)]
  constructor
  · simp [writeMemory, hplus]
  · intro i
    have hi : i.val < xs.length + 1 := by simpa using i.isLt
    have hne : row.val + i.val ≠ count.val := by omega
    simp only [writeMemory, ite_eq_right hne]
    by_cases hpre : i.val < xs.length
    · have hx : row.val + i.val ≠ (row + mem count.val).val := by omega
      rw [ite_eq_right hx, List.getElem_append_left hpre]
      exact hvals ⟨i.val, hpre⟩
    · have hi' : i.val = xs.length := by omega
      have he : row.val + i.val = (row + mem count.val).val := by omega
      rw [ite_eq_left he, List.getElem_append_right (by omega)]
      simp [hi']

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval records for the compressor

Appendix E scans the widths in each of two ordered concatenations, then
intersects their fields in absolute coordinates. The output records name a
source and a target field and give their respective offsets and common length.
These computations never enumerate the individual bits of a payload.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open Compression.PackingData

/-- The field at a list position stores its width and the sum of all previous widths. -/
theorem fieldsFrom_get (ws : List ℕ) (index start i : ℕ) (hi : i < ws.length) :
    (fieldsFrom index start ws)[i]'(by simpa using hi) =
      ⟨index + i, start + (ws.take i).sum, ws[i]⟩ := by
  induction ws generalizing index start i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => simp [fieldsFrom]
    | succ i =>
      have h : i < ws.length := by simpa using hi
      simp [fieldsFrom, ih (index + 1) (start + w) i h, Nat.add_assoc, Nat.add_comm 1]

/-- All indices and interval endpoints stay inside the two running totals. -/
theorem fieldsFrom_bounds {ws : List ℕ} {index start : ℕ} {f : Field}
    (h : f ∈ fieldsFrom index start ws) :
    index ≤ f.index ∧ f.index < index + ws.length ∧
      start ≤ f.start ∧ f.start + f.width ≤ start + ws.sum := by
  induction ws generalizing index start with
  | nil => simp [fieldsFrom] at h
  | cons w ws ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.length_cons, List.sum_cons]
      omega

end CompressorRecords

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

theorem eval_table (e : Entry L first pub state m) (step : ℕ) (j : Fin L.shape.tables)
    (room : (tableHead L) (first + step) j < 2 ^ w) :
    (table L.shape step j).eval pub state m = m ((tableHead L) (first+step) j) := by
  simpa only [table,tableHead,Nat.add_assoc] using eval_scalar e step (L.shape.scalarFields+6+j.val)
    (by simpa only [tableHead,Nat.add_assoc] using room)

end CompressorRecords.LevelFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading local worker operands in a whole-level scan

For each parameter and for the local cursor, the prologue computes
`base + globalRow * stride`, optionally reads the word there, and adds a
fixed offset. The source-worker registers remain zero until its body starts.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlatRows

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

open _root_.OAI.Computability.VPVNP.CompressorRecords.Frame (update_left)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Frame (update_right)
open _root_.OAI.Computability.VPVNP.LiveStageLink (probe_append)
open _root_.OAI.Computability.VPVNP.LiveStageLink (bits_append)

variable {w r k : ℕ}

theorem update_ordinary (core : Fin r → Word w) (cache : Fin (k+1) → Word w) (temps : Fin 3 → Word w)
    (j : Fin r) (v : Word w) :
    Function.update (registers core cache temps) (ordinary k j) v = registers (Function.update core j v) cache temps := by
  exact update_left ..

theorem update_slot (core : Fin r → Word w) (cache : Fin (k+1) → Word w) (temps : Fin 3 → Word w)
    (j : Fin (k+1)) (v : Word w) :
    Function.update (registers core cache temps) (slot r j) v = registers core (Function.update cache j v) temps := by
  simp only [registers,slot,update_right,update_left]

theorem update_scratch (core : Fin r → Word w) (cache : Fin (k+1) → Word w) (temps : Fin 3 → Word w)
    (j : Fin 3) (v : Word w) :
    Function.update (registers core cache temps) (scratch r k j) v = registers core cache (Function.update temps j v) := by
  simp only [registers,scratch,update_right]

variable (load : Fin (k+1) → Bool) (p : Public k w) (s : Word w) (m : Memory w)

private theorem operand_trace (j : Fin (k+1)) (core : Fin r → Word w) (cache : Fin (k+1) → Word w)
    (temps : Fin 3 → Word w) (hs : temps 0 = s) :
    trace p s (operand r load j) (registers core cache temps) m =
      some (operandEvents load p s m j,
        registers core (Function.update cache j (value load p s m j))
          (Function.update temps 1 (p (field j 2))),m) := by
  cases hl : load j <;>
    simp (config := {decide := true}) [operand,operandEvents,value,hl,trace,Op.effect,BinaryOp.eval,addr,
      update_slot,update_scratch,Function.update_idem,hs]

private theorem trace_list (is : List (Fin (k+1))) (core : Fin r → Word w) (cache : Fin (k+1) → Word w)
    (temps : Fin 3 → Word w) (hs : temps 0 = s) :
    ∃ tmp, trace p s (is.flatMap (operand r load)) (registers core cache temps) m =
      some (is.flatMap (operandEvents load p s m),
        registers core (loadList load p s m is cache) (Function.update temps 1 tmp),m) := by
  induction is generalizing cache temps with
  | nil =>
    have h : loadList load p s m [] cache = cache := by funext j; simp [loadList]
    exact ⟨temps 1,by simp [trace,h]⟩
  | cons j is ih =>
    let v := value load p s m
    let temps' := Function.update temps 1 (p (field j 2))
    obtain ⟨tmp,hr⟩ := ih (Function.update cache j (v j)) temps' (by simpa [temps'] using hs)
    have h : loadList load p s m is (Function.update cache j (v j)) =
        loadList load p s m (j::is) cache := by
      funext t
      by_cases ht : t ∈ is <;> by_cases he : t = j <;> simp [loadList,Function.update,ht,he,v]
    refine ⟨tmp,?_⟩
    simp only [List.flatMap_cons,trace_append,operand_trace load p s m j core cache temps hs,Option.bind_some]
    change (trace p s (is.flatMap (operand r load)) (registers core (Function.update cache j (v j)) temps') m).map _ = _
    rw [hr]; simp [h,temps',Function.update_idem]

theorem prologue_trace :
    trace p s (prologue r load) (fun _ => 0) m =
      some (events load p s m,registers (fun _ : Fin r => 0) (value load p s m) ![s,1,s+1],m) := by
  let zero : Fin 3 → Word w := fun _ => 0
  let z : Fin (k+1) → Word w := fun _ => 0
  let core : Fin r → Word w := fun _ => 0
  let tmp := Function.update zero 0 s
  have hz : (fun _ => (0 : Word w)) = registers core z zero := by
    funext i; cases i using Fin.addCases with
    | left j => simp [registers,core]
    | right j => cases j using Fin.addCases <;> simp [registers,z,zero]
  obtain ⟨v,hr⟩ := trace_list load p s m (List.finRange _) core z tmp (by simp [tmp])
  have full : loadList load p s m (List.finRange (k+1)) z = value load p s m := by funext j; simp [loadList]
  rw [full] at hr
  have hlast : Function.update (Function.update tmp 1 (1 : Word w)) 2 (s+1) = ![s,1,s+1] := by
    funext j; fin_cases j <;> simp [tmp,Function.update]
  rw [hz]
  simp only [prologue,trace_append,trace,Op.effect,update_scratch,Option.bind_some,pure,bind]
  change ((trace p s ((List.finRange (k+1)).flatMap (operand r load)) (registers core z tmp) m).map _).bind _ = _
  rw [hr]
  simp only [Option.map_some,Option.bind_some,update_scratch,registers_scratch,BinaryOp.eval,Function.update_idem]
  simp [events,core,tmp,Function.update]
  exact congrArg (registers core (value load p s m)) hlast

theorem prologue_length : (prologue r load).length = 3+7*(k+1) := by
  have h (is : List (Fin (k+1))) : (is.flatMap (operand r load)).length = 7*is.length := by
    induction is with
    | nil => simp
    | cons j is ih => simp [operand,ih,Nat.mul_succ]
  simp [prologue,h]; omega

theorem events_cost :
    (events load p s m).length = 3+7*(k+1) ∧
      countProbes (events load p s m) ≤ k+1 ∧ after m (events load p s m) = m ∧
      choiceBits (events load p s m) = [] := by
  have h (is : List (Fin (k+1))) :
      (is.flatMap (operandEvents load p s m)).length = 7*is.length ∧
      countProbes (is.flatMap (operandEvents load p s m)) ≤ is.length ∧
      after m (is.flatMap (operandEvents load p s m)) = m ∧
      choiceBits (is.flatMap (operandEvents load p s m)) = [] := by
    induction is with
    | nil => exact ⟨rfl,le_rfl,rfl,rfl⟩
    | cons j js ih =>
      obtain ⟨hlen,hprobe,hmem,hbits⟩ := ih
      change (List.flatMap (operandEvents load p s m) js).foldl BurstRAM.update m = m at hmem
      cases hj : load j <;>
        simp [operandEvents,hj,countProbes,choiceBits,after,BurstRAM.update,Nat.mul_succ,hlen,hbits,hmem] <;> omega
  obtain ⟨hl,hp,hm,hb⟩ := h (List.finRange (k+1))
  simp only [List.length_finRange] at hl hp
  simp only [events,List.length_append,List.length_cons,List.length_nil,probe_append,bits_append,
    countProbes,choiceBits,after,List.foldl_append,List.foldl_cons,List.foldl_nil,BurstRAM.update,hl,hb] at *
  exact ⟨by omega,by omega,hm,rfl⟩

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowWorker
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed whole-level worker for repeated local descriptor calls

The original worker runs with the computed public operands and local cursor.
A successful return advances the global row cursor, while choice streams,
external effects and rejection agree with the original body.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlatRows

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open _root_.OAI.Computability.VPVNP.PrimedStackRAM (contains_indexed)

variable {w p r k : ℕ} (T : Template p r k) (load : Fin (k+1) → Bool)

private theorem resize_twice {b f : ℕ} (op : Instr b p r k) (h : b ≤ f) :
    (op.resize f).resize w = op.resize w := by
  cases op with
  | constant reg v t =>
    have hlt : v.val < 2^f := v.isLt.trans_le (Nat.pow_le_pow_right (by decide) h)
    simp [Instr.resize,Nat.mod_eq_of_lt hlt]
  | _ => rfl

private theorem body_code (pub : Public k w) (i : Fin p) :
    ((compile T load).instantiate w pub).code (bodyPC (r := r) load i) = liftOp load ((T.code i).resize w) := by
  let n := (prologue r load).length
  have hlt : ¬ n+i.val < n := by omega
  have hb : n+i.val-n < p := by rw [Nat.add_sub_cancel_left]; exact i.isLt
  change ((compile T load).code (bodyPC load i)).resize w = _
  simp only [compile,bodyPC]
  change ((if hp : n+i.val < n then _ else if h : n+i.val-n < p then _ else _ : Instr (max 2 T.literalWidth) (PCs p r load) (Registers r k) (Params k))).resize w = _
  rw [dite_eq_right hlt,dite_eq_left hb]
  have he : (⟨n+i.val-n,hb⟩ : Fin p) = i := Fin.ext (Nat.add_sub_cancel_left ..)
  rw [he]
  have h (op : Instr T.literalWidth p r k) :
      (liftOp load (op.resize (max 2 T.literalWidth))).resize w = liftOp load (op.resize w) := by
    have hw := resize_twice (w := w) op (le_max_right 2 T.literalWidth)
    rw [← hw]
    generalize op.resize (max 2 T.literalWidth) = op'
    cases op' <;> rfl
  exact h _

private theorem pre_contains (pub : Public k w) :
    Contains ((compile T load).instantiate w pub) (badPC load)
      (prePC T load 0) (prologue r load) (bodyPC load T.entry) := by
  have last : prePC T load (Fin.last (prologue r load).length) = bodyPC load T.entry := by simp [prePC]
  rw [← last]
  apply contains_indexed _ _ _ (prePC T load)
  intro i
  have hpre : (prePC T load i.castSucc).val = i.val := by simp [prePC,i.isLt]
  change ((compile T load).code (prePC T load i.castSucc)).resize w = _
  simp only [compile,hpre,dite_eq_left i.isLt]
  exact resize_twice _ (le_max_left 2 T.literalWidth)

private theorem bad_code (pub : Public k w) :
    ((compile T load).instantiate w pub).code (badPC load) = .reject := by
  let n := (prologue r load).length
  change ((compile T load).code (badPC load)).resize w = _
  simp only [compile,badPC,Fin.val_last]
  change ((if hp : n+p < n then _ else if h : n+p-n < p then _ else _ : Instr (max 2 T.literalWidth) (PCs p r load) (Registers r k) (Params k))).resize w = _
  rw [dite_eq_right (by omega),dite_eq_right (by omega)]; rfl

private theorem body_step (pub : Public k w) (s : Word w) (v : Fin k → Word w) (c : Config w p r) :
    ((compile T load).instantiate w pub).program.step (liftConfig load s v c) =
      mapAction s (liftConfig load s v) ((T.instantiate w v).program.step c) := by
  change (((compile T load).instantiate w pub).code (bodyPC load c.pc)).run _ _ = mapAction _ _ (((T.code c.pc).resize w).run v c)
  rw [body_code]
  generalize (T.code c.pc).resize w = op
  cases op <;> simp only [liftOp,Instr.run,liftConfig,mapAction,Config.put,Config.store,
    registers_ordinary,registers_slot,registers_scratch,Fin.snoc_castSucc,Fin.snoc_last,update_ordinary,Function.comp_def]
  all_goals first | rfl | (split <;> rfl) | (congr 1; funext b; cases b <;> rfl)

private theorem body_run (pub : Public k w) (s : Word w) (v : Fin k → Word w) (f : ℕ)
    (c : Config w p r) (m : Memory w) (bs : List Bool) :
    execute ((compile T load).instantiate w pub).program f (liftConfig load s v c) m bs =
      (execute (T.instantiate w v).program f c m bs).map (result s) := by
  induction f generalizing c m bs with
  | zero => rfl
  | succ f ih =>
    rw [execute,body_step,execute]
    cases h : (T.instantiate w v).program.step c <;> simp only [mapAction,Function.comp_apply]
    all_goals first
      | rfl
      | (split <;> rfl)
      | (rw [ih]; simp [Option.map_map,result,Report.prepend,Function.comp_def])
      | (cases bs <;> simp [ih,Option.map_map,result,Report.prepend,Function.comp_def])

/-- A successful local call contributes exactly its original events after the
operand prologue. Rejection and its accepted branch stream are preserved. -/
theorem execute_flat (pub : Public k w) (s : Word w) (m : Memory w) (bs : List Bool) (f : ℕ) :
    let vals := value load pub s m
    let src := (T.instantiate w (fun j => vals j.castSucc)).program
    let flat := ((compile T load).instantiate w pub).program
    execute flat (f+(3+7*(k+1))) (flat.start s) m bs =
      (execute src f (src.start (vals (Fin.last k))) m bs).map (fun rep =>
        ⟨events load pub s m ++ rep.events,rep.result.map (fun _ => s+1)⟩) := by
  intro vals src flat
  have init : flat.start s = ⟨prePC T load 0,s,fun _ => 0,fun _ => 0⟩ := rfl
  rw [init,← prologue_length (r := r) load,
    (pre_contains T load pub).execute (bad_code T load pub),run_eq_trace,prologue_trace]
  simp only [Option.bind_some]
  have full : Fin.snoc (fun j : Fin k => vals j.castSucc) (vals (Fin.last k)) = vals := by
    funext j; cases j using Fin.lastCases <;> simp
  have exactConfig : (⟨bodyPC load T.entry,s,registers (fun _ => 0) vals ![s,1,s+1],fun _ => 0⟩ :
      Config w (PCs p r load) (Registers r k)) =
      liftConfig load s (fun j => vals j.castSucc) (src.start (vals (Fin.last k))) := by
    simp only [liftConfig,src,Machine.program,Template.instantiate,full]
  change ((execute _ f (⟨bodyPC load T.entry,s,registers (fun _ => 0) vals ![s,1,s+1],fun _ => 0⟩ : Config w (PCs p r load) (Registers r k)) m bs).map _) = _
  rw [exactConfig,body_run]
  simp [Option.map_map,result,Function.comp_def]
  rfl

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceAdjacencyNative
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Indexing the copy records incident to each field

In the Appendix E interval scan, each candidate has a three-word output frame.
A second scan reads the length from this frame. For a positive length it appends
the candidate number to the adjacency lists of both fields. Rows are allocated
with one possible reference per opposite field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

theorem adjEvents_after (pub : Fin 7 → Word w) (mem : Memory w) (k : Word w) :
    after mem (adjEvents pub mem k) = adjUpdate pub mem k := by
  by_cases h : mem (adjFrameLength pub k).val = 0 <;>
    simp only [adjEvents, adjUpdate, h, ↓reduceIte] <;> rfl

theorem adjEvents_work (pub : Fin 7 → Word w) (mem : Memory w) (k : Word w) :
    countProbes (adjEvents pub mem k) = (if mem (adjFrameLength pub k).val = 0 then 1 else 7) ∧
      (adjEvents pub mem k).length + 1 = (if mem (adjFrameLength pub k).val = 0 then 12 else 36) := by
  by_cases h : mem (adjFrameLength pub k).val = 0 <;>
    simp only [adjEvents, h, ↓reduceIte] <;> exact ⟨rfl,rfl⟩

open Fin.NatCast

private theorem divWord (x y : Word w) : ((x.val / y.val : ℕ) : Word w) = x / y :=
  Fin.ext (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self ..) x.isLt))

private theorem modWord (x y : Word w) : ((x.val % y.val : ℕ) : Word w) = x % y :=
  Fin.ext (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le ..) x.isLt))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem adjVisit_native (pub : Fin 7 → Word w) (mem : Memory w) (k : Word w) :
    let M := adjTemplate.instantiate w pub
    execute M.program 36 (M.program.start k) mem [] = some ⟨adjEvents pub mem k, some (k + 1)⟩ := by
  dsimp only
  by_cases h : mem (adjFrameLength pub k).val = 0 <;>
    simp only [adjEvents, h, ↓reduceIte] <;>
    simp only [adjFrameLength] at h <;>
    simp (config := {decide := true}) [h, adjTemplate, Template.instantiate, Machine.program,
      execute, Instr.resize, Instr.run, Config.put, BinaryOp.eval, Function.update,
      adjFrameLength, adjOldCount, adjOldRow, adjNewCount, adjNewRow, adjAppend,
      appendEvents, Report.prepend, divWord, modWord]

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceAdjacencyRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endpoint rows of the copy-slice scan

A bounded row records all nonempty frame identifiers at an endpoint in scan order.
For a rectangular table the opposite coordinate injects the retained frames of
one row into its slot range.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM

variable {w : ℕ}

theorem adjPrefix_succ (length owner : ℕ → ℕ) (v k : ℕ) :
    adjPrefix w length owner v (k+1) = adjPrefix w length owner v k ++
      (if length k ≠ 0 ∧ owner k = v then [Fin.ofNat (2^w) k] else []) := by
  by_cases h : length k ≠ 0 ∧ owner k = v <;> simp [adjPrefix, List.range_succ, h]

namespace AdjBank

/-- Appending to one row preserves the other rows and every external cell. -/
theorem append_step {B : AdjBank w} (hf : B.Fits) {length owner : ℕ → ℕ} {k : ℕ}
    {mem : Memory w} (h : B.Represents mem length owner k) {v id : Word w}
    (hv : v < B.size) (ho : owner k = v.val) (hid : id = Fin.ofNat (2^w) k)
    (hne : length k ≠ 0)
    (cap : ∀ u : Word w, u < B.size → (adjPrefix w length owner u.val (k+1)).length ≤ B.cap.val) :
    let newMem := writeMemory (writeMemory mem (B.row v + mem (B.count v).val) id)
      (B.count v) (mem (B.count v).val + 1)
    B.Represents newMem length owner (k+1) ∧
      ∀ x, ¬ B.Inside x → newMem x = mem x := by
  dsimp only
  have hprefix : adjPrefix w length owner v.val (k+1) = adjPrefix w length owner v.val k ++ [id] := by
    rw [adjPrefix_succ, ite_eq_left ⟨hne, ho⟩, hid]
  have hc := cap v hv
  simp only [hprefix, List.length_append, List.length_singleton] at hc
  have hr := h v hv
  have hcap : (mem (B.count v).val).val < B.cap.val := by rw [hr.1]; omega
  have hcount := count_val hf hv
  have hrow := row_val hf hv
  have hmax := row_bound hv
  have hfit := hf.rowsFit
  have hsep := hf.countsBeforeRows
  have hv' := Fin.lt_def.mp hv
  have hslot : (B.row v + mem (B.count v).val).val = (B.row v).val + (mem (B.count v).val).val := by
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro u hu
    by_cases he : u = v
    · subst u
      rw [hprefix]
      exact appendRecord_represents (cap := B.cap) hr (by omega) (by omega) (Or.inl (by omega))
    · have huv : v.val ≠ u.val := fun eq => he (Fin.ext eq.symm)
      have huPrefix : adjPrefix w length owner u.val (k+1) = adjPrefix w length owner u.val k := by
        simp [adjPrefix_succ, ho, huv]
      rw [huPrefix]
      have huCap := cap u hu
      rw [huPrefix] at huCap
      have huC := count_val hf hu
      have huR := row_val hf hu
      have hu' := Fin.lt_def.mp hu
      have hpre := h u hu
      constructor
      · simpa only [writeMemory, ite_eq_right (show (B.count u).val ≠ (B.count v).val by omega),
          ite_eq_right (show (B.count u).val ≠ (B.row v + mem (B.count v).val).val by omega)] using hpre.1
      · intro i
        have hi := i.isLt
        have apart : u.val * B.cap.val + B.cap.val ≤ v.val * B.cap.val ∨
            v.val * B.cap.val + B.cap.val ≤ u.val * B.cap.val := by
          rcases lt_or_gt_of_ne huv with hlt | hlt
          · exact Or.inr (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right B.cap.val (Nat.succ_le_of_lt hlt))
          · exact Or.inl (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right B.cap.val (Nat.succ_le_of_lt hlt))
        simpa only [writeMemory, ite_eq_right (show (B.row u).val + i.val ≠ (B.count v).val by omega),
          ite_eq_right (show (B.row u).val + i.val ≠ (B.row v + mem (B.count v).val).val by omega)] using hpre.2 i
  · intro x hx
    simp only [Inside, not_or, not_and_or, not_le, not_lt] at hx
    simp only [writeMemory, ite_eq_right (show x ≠ (B.count v).val by omega),
      ite_eq_right (show x ≠ (B.row v + mem (B.count v).val).val by omega)]

end AdjBank

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceAdjacency
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native construction of both endpoint directories for copy slices

Scan the rectangular output frames of Appendix E in row-major order. A nonempty
frame appends its identifier to the row for its source and the row for its
target. The stored counts delimit the meaningful portions of both directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

private theorem oldFits {pub : Fin 7 → Word w} (a : AdjRegions pub) : (oldBank pub).Fits := by
  have := a.oldBeforeNewCounts
  have := a.countsBeforeFrames
  have := a.framesBeforeRefs
  exact ⟨by change (pub 3).val + (pub 1).val ≤ (pub 4).val; omega,
    a.oldBeforeNewRefs.trans (pub 6).isLt.le⟩

private theorem newFits {pub : Fin 7 → Word w} (a : AdjRegions pub) : (newBank pub).Fits := by
  have := a.countsBeforeFrames
  have := a.framesBeforeRefs
  have ht := a.oldBeforeNewRefs
  change (pub 4).val + (pub 1).val * (pub 0).val ≤ (pub 6).val at ht
  exact ⟨by change (pub 5).val + (pub 0).val ≤ (pub 6).val; omega, a.refsFit⟩

private theorem banks_disjoint {pub : Fin 7 → Word w} (a : AdjRegions pub) (x : ℕ)
    (ho : (oldBank pub).Inside x) (hn : (newBank pub).Inside x) : False := by
  have := a.oldBeforeNewCounts
  have := a.countsBeforeFrames
  have := a.framesBeforeRefs
  have h := a.oldBeforeNewRefs
  simp only [oldBank, newBank, AdjBank.Inside, AdjBank.stop] at ho hn h
  omega

/-- Every frame word retains its offsets or length throughout the adjacency pass. -/
theorem AdjAt.frame_eq {pub : Fin 7 → Word w} (bounds : AdjRegions pub)
    {length : ℕ → ℕ} {initial mem : Memory w} {k : ℕ} (h : AdjAt pub length initial mem k)
    {x : ℕ} (lo : (pub 2).val ≤ x) (hi : x < (pub 2).val + 3*((pub 1).val*(pub 0).val)) :
    mem x = initial x := by
  have := bounds.framesBeforeRefs
  have := bounds.countsBeforeFrames
  have := bounds.oldBeforeNewCounts
  have ho := bounds.oldBeforeNewRefs
  change (pub 4).val + (pub 1).val * (pub 0).val ≤ (pub 6).val at ho
  exact h.outside x (by simp only [oldBank, AdjBank.Inside]; omega)
    (by simp only [newBank, AdjBank.Inside]; omega)

theorem adjFrameLength_val {pub : Fin 7 → Word w} (bounds : AdjRegions pub)
    {id : Word w} (hk : id.val < (pub 1).val * (pub 0).val) :
    (adjFrameLength pub id).val = (pub 2).val + 3 * id.val + 2 := by
  have hfit := bounds.framesBeforeRefs
  have hlt := (pub 4).isLt
  have h3 : (3 : Word w).val = 3 := by
    change 3 % (2^w) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (2 : Word w).val = 2 := by
    change 2 % (2^w) = 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [adjFrameLength, Fin.val_add, Fin.val_add, Fin.val_mul, h3, h2,
    Nat.mod_eq_of_lt (show 3 * id.val < 2^w by omega),
    Nat.mod_eq_of_lt (show (pub 2).val + 3*id.val < 2^w by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem current_length {pub : Fin 7 → Word w} (bounds : AdjRegions pub)
    {length : ℕ → ℕ} {initial mem : Memory w}
    (frames : ∀ t, t < (pub 1).val * (pub 0).val → (initial ((pub 2).val + 3*t+2)).val = length t)
    {id : Word w} (hk : id.val < (pub 1).val * (pub 0).val) (h : AdjAt pub length initial mem id.val) :
    (mem (adjFrameLength pub id).val).val = length id.val := by
  rw [adjFrameLength_val bounds hk, h.frame_eq bounds (by omega) (by omega)]
  exact frames _ hk

private theorem adjAt_step {pub : Fin 7 → Word w} (bounds : AdjRegions pub)
    {length : ℕ → ℕ} {initial mem : Memory w}
    (frames : ∀ t, t < (pub 1).val * (pub 0).val → (initial ((pub 2).val + 3*t+2)).val = length t)
    {id : Word w} (hk : id.val < (pub 1).val * (pub 0).val) (h : AdjAt pub length initial mem id.val) :
    AdjAt pub length initial (adjUpdate pub mem id) (id.val+1) := by
  have hlen := current_length bounds frames hk h
  have hzero : mem (adjFrameLength pub id).val = 0 ↔ length id.val = 0 := by
    rw [← hlen]
    exact ⟨fun he => by simp [he], fun h => Fin.ext (by simpa using h)⟩
  by_cases hz : length id.val = 0
  · rw [adjUpdate, ite_eq_left (hzero.mpr hz)]
    exact ⟨fun v hv => by simpa [adjPrefix_succ, hz] using h.oldRows v hv,
      fun v hv => by simpa [adjPrefix_succ, hz] using h.newRows v hv, h.outside⟩
  rw [adjUpdate, ite_eq_right (mt hzero.mp hz)]
  let i := id / pub 0
  let j := id % pub 0
  let O := oldBank pub
  let N := newBank pub
  have hn : 0 < (pub 0).val := by
    by_contra! he
    rw [show (pub 0).val = 0 by omega, Nat.mul_zero] at hk
    omega
  have hi : i < O.size := (Nat.div_lt_iff_lt_mul hn).mpr hk
  have hj : j < N.size := Nat.mod_lt _ hn
  have hid : id = Fin.ofNat (2^w) id.val := Fin.ext (Nat.mod_eq_of_lt id.isLt).symm
  have ocap (k : ℕ) (hbound : k ≤ (pub 1).val * (pub 0).val) (v : Word w) :
      (adjPrefix w length (· / (pub 0).val) v.val k).length ≤ O.cap.val :=
    adjPrefix_old_le length hbound
  have ncap (k : ℕ) (hbound : k ≤ (pub 1).val * (pub 0).val) (v : Word w) :
      (adjPrefix w length (· % (pub 0).val) v.val k).length ≤ N.cap.val :=
    adjPrefix_new_le length hbound
  let middle := adjAppend mem (O.count i) (O.row i) id
  obtain ⟨ho, hmo⟩ := AdjBank.append_step (oldFits bounds) h.oldRows hi rfl hid hz
    (fun v _ => ocap _ hk v)
  change O.Represents middle length (· / (pub 0).val) (id.val+1) at ho
  change ∀ x, ¬ O.Inside x → middle x = mem x at hmo
  have hnRows : N.Represents middle length (· % (pub 0).val) id.val :=
    AdjBank.represents_congr (newFits bounds) h.newRows (fun v _ => ncap _ hk.le v)
      (fun x hx => hmo x (fun ho => banks_disjoint bounds x ho hx))
  obtain ⟨hn', hmn⟩ := AdjBank.append_step (newFits bounds) hnRows hj rfl hid hz
    (fun v _ => ncap _ hk v)
  exact ⟨AdjBank.represents_congr (oldFits bounds) ho (fun v _ => ocap _ hk v)
      (fun x hx => hmn x (banks_disjoint bounds x hx)), hn',
    fun x xo xn => (hmn x xn).trans ((hmo x xo).trans (h.outside x xo xn))⟩

private theorem adjNonempty_succ (length : ℕ → ℕ) (k steps : ℕ) :
    adjNonempty length k (steps+1) = (if length k = 0 then 0 else 1) +
      adjNonempty length (k+1) steps := by
  by_cases hz : length k = 0 <;> simp [adjNonempty, List.range'_succ, hz, Nat.add_comm]

/-- A segment of the native program visits all consecutive identifiers starting at `k`.
The total cost counts calls and probes, and the instruction total counts each return. -/
theorem adjSegment_run {pub : Fin 7 → Word w} (bounds : AdjRegions pub)
    {length : ℕ → ℕ} {initial mem : Memory w}
    (frames : ∀ t, t < (pub 1).val * (pub 0).val → (initial ((pub 2).val + 3*t+2)).val = length t)
    {k : ℕ} (h : AdjAt pub length initial mem k) (steps : ℕ)
    (hb : k + steps ≤ (pub 1).val * (pub 0).val) :
    let M := adjTemplate.instantiate w pub
    let idx := Fin.ofNat (2^w)
    ∃ rs, runSegment M.program 36 (some (idx k)) mem (List.replicate steps []) = some rs ∧
      AdjAt pub length initial (after mem (eventLog rs)) (k + steps) ∧
      endState (some (idx k)) rs = some (idx (k+steps)) ∧ rs.length = steps ∧
      RAMBuckets.cost Report.probes rs = 2*steps + 6*adjNonempty length k steps ∧
      (rs.map fun r => r.events.length + 1).sum = 12*steps + 24*adjNonempty length k steps := by
  let M := adjTemplate.instantiate w pub
  let idx := Fin.ofNat (2^w)
  have hfit := bounds.framesBeforeRefs
  have hspace := (pub 4).isLt
  induction steps generalizing k mem with
  | zero => exact ⟨[], rfl, h, rfl, rfl, by simp [RAMBuckets.cost, adjNonempty],
      by simp [adjNonempty]⟩
  | succ s ih =>
    have hi : (idx k).val = k := Nat.mod_eq_of_lt (by omega)
    have hnext : idx k + 1 = idx (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, hi, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2^w by omega)]
      rfl
    let r : Report w := ⟨adjEvents pub mem (idx k), some (idx k + 1)⟩
    have hlen := current_length bounds frames (id := idx k) (by omega) (hi ▸ h)
    rw [hi] at hlen
    have hzero : mem (adjFrameLength pub (idx k)).val = 0 ↔ length k = 0 := by
      rw [← hlen]
      exact ⟨fun he => by simp [he], fun h => Fin.ext (by simpa using h)⟩
    have hp := adjAt_step bounds frames (id := idx k) (by omega) (hi ▸ h)
    rw [hi] at hp
    obtain ⟨rs, hr, hp', he, hl, hc, hw⟩ := ih hp (by omega)
    have ha : k + (s+1) = k+1+s := by omega
    refine ⟨r :: rs, ?_, ?_, ?_, by simp [hl], ?_, ?_⟩
    · change runSegment M.program 36 (some (idx k)) mem (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, adjVisit_native]
      simp only [hnext, adjEvents_after]
      rw [hr]
      simp only [Option.map_some, r, hnext]
    · have hm : after mem (eventLog (r :: rs)) =
          after (adjUpdate pub mem (idx k)) (eventLog rs) := by
        change List.foldl update mem (r.events ++ eventLog rs) = _
        rw [List.foldl_append]
        change after (after mem (adjEvents pub mem (idx k))) (eventLog rs) = _
        rw [adjEvents_after]
      rw [hm, ha]
      exact hp'
    · change endState (some (idx k + 1)) rs = _
      rw [hnext, he, ha]
    · have hp := (adjEvents_work pub mem (idx k)).1
      change r.probes = _ at hp
      rw [RAMBuckets.cost, hp, hc, adjNonempty_succ]
      by_cases hz : length k = 0 <;> simp [hzero, hz] <;> omega
    · have hp := (adjEvents_work pub mem (idx k)).2
      change r.events.length + 1 = _ at hp
      rw [List.map_cons, List.sum_cons, hp, hw, adjNonempty_succ]
      by_cases hz : length k = 0 <;> simp [hzero, hz] <;> omega

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePairVisit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Indexed RAM visits for the interval scan

The persistent word enumerates the Cartesian product in source-major order.
One call reads both fields from the external start and width arrays. It stores
the two offsets and length of a nonempty copy in the pair's three-word slot.
For an empty copy it writes zero in the length cell, even when the slot
initially contains arbitrary words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM.IndexedPair

open BurstRAM BurstRAM.PrivateRAM Compression.PackingData

variable {w : ℕ}

theorem base_val (p : Fin 6 → Word w) (k : Word w) (ha : (p 5).val + 3*k.val < 2^w) :
    (base p k).val = (p 5).val + 3*k.val := by
  have hmul : ((3 : Word w) * k).val = 3*k.val := by
    change ((3 % (2^w)) * k.val) % (2^w) = _
    rw [Nat.mod_mul_mod, Nat.mod_eq_of_lt (by omega)]
  rw [base, Fin.val_add, hmul, Nat.mod_eq_of_lt ha]

theorem report_cost (p : Fin 6 → Word w) (k : Word w) (m : Memory w) (s : CopySlice) :
    (report p k m s).probes = (if s.length = 0 then 5 else 7) ∧
      (report p k m s).events.length + 1 = (if s.length = 0 then 34 else 38) := by
  by_cases h : s.length = 0 <;> simp only [report, stores, h, ↓reduceIte] <;> exact ⟨rfl, rfl⟩

theorem report_after (p : Fin 6 → Word w) (k : Word w) (m : Memory w) (s : CopySlice) :
    let a := base p k
    after m (report p k m s).events = if s.length = 0 then writeMemory m (a+1+1) 0 else
      writeMemory (writeMemory (writeMemory m a (Fin.ofNat _ s.sourceOffset))
        (a+1) (Fin.ofNat _ s.targetOffset)) (a+1+1) (Fin.ofNat _ s.length) := by
  by_cases h : s.length = 0 <;> simp only [report, stores, h, ↓reduceIte] <;> rfl

set_option maxRecDepth 4096 in
private theorem execute_reads (p : Fin 6 → Word w) (k : Word w) (m : Memory w) (fuel : ℕ) :
    let M := table.instantiate w p
    execute M.program (fuel + 24) (M.program.start k) m [] =
      (execute M.program fuel ⟨0, k, registers p k m, fun _ => 0⟩ m []).map
        (fun r => ⟨reads p k m ++ r.events, r.result⟩) := by
  simp (config := { decide := true }) [execute, Machine.program, table, Template.instantiate,
    Instr.run, Instr.resize, Config.put, BinaryOp.eval, Report.prepend, Function.comp_def,
    reads, oldIndex, newIndex]
  congr 4
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 600000 in
private theorem execute_stores (p : Fin 6 → Word w) (k : Word w) (m : Memory w)
    (rs : Fin 15 → Word w) (h₁ : rs 12 = rs 11 + 1) (h₂ : rs 13 = rs 11 + 1 + 1) :
    let M := table.instantiate w p
    let lo := if rs 0 < rs 2 then rs 2 else rs 0
    let e₁ := rs 0 + rs 1
    let e₂ := rs 2 + rs 3
    execute M.program 14 ⟨0, k, rs, fun _ => 0⟩ m [] =
      some ⟨wordStores (rs 11) (rs 0) (rs 2) lo (if e₁ < e₂ then e₁ else e₂), some (rs 14)⟩ := by
  dsimp only
  by_cases hl : rs 0 < rs 2 <;> by_cases hh : rs 0 + rs 1 < rs 2 + rs 3 <;>
    simp only [wordStores, hl, hh, ↓reduceIte]
  all_goals
    split <;> rename_i hc <;>
    simp (config := { decide := true }) [table, Template.instantiate, Machine.program,
      execute, Instr.resize, Instr.run, Config.put, BinaryOp.eval, Function.update,
      hl, hh, hc, h₁, h₂, Report.prepend]

private theorem stores_exact (a s ns t nt : Word w)
    (hs : s.val + ns.val < 2^w) (ht : t.val + nt.val < 2^w) :
    let lo := if s < t then t else s
    let hi := if s + ns < t + nt then s + ns else t + nt
    wordStores a s t lo hi = stores a (copySlice s.val ns.val t.val nt.val) := by
  intro lo hi
  have hlo : lo.val = max s.val t.val := by
    by_cases h : s < t
    · simp [lo, h, max_eq_right (Fin.le_iff_val_le_val.mp h.le)]
    · simp [lo, h, max_eq_left (Fin.le_iff_val_le_val.mp (le_of_not_gt h))]
  have hsum₁ : (s + ns).val = s.val + ns.val := Nat.mod_eq_of_lt hs
  have hsum₂ : (t + nt).val = t.val + nt.val := Nat.mod_eq_of_lt ht
  have hhi : hi.val = min (s.val + ns.val) (t.val + nt.val) := by
    rw [← hsum₁, ← hsum₂]
    by_cases h : s + ns < t + nt
    · simp [hi, h, min_eq_left (Fin.le_iff_val_le_val.mp h.le)]
    · simp [hi, h, min_eq_right (Fin.le_iff_val_le_val.mp (le_of_not_gt h))]
  have hlen : (copySlice s.val ns.val t.val nt.val).length = hi.val - lo.val := by
    simp [copySlice, hhi, hlo]
  by_cases h : lo < hi
  · have hsle : s ≤ lo := Fin.le_iff_val_le_val.mpr (hlo ▸ le_max_left ..)
    have htle : t ≤ lo := Fin.le_iff_val_le_val.mpr (hlo ▸ le_max_right ..)
    have offset (x : Word w) (hle : x ≤ lo) :
        lo - x = Fin.ofNat _ (lo.val - x.val) := by
      apply Fin.ext
      rw [Fin.sub_val_of_le hle, Fin.val_ofNat, Nat.mod_eq_of_lt (by have := lo.isLt; omega)]
    have len : hi - lo = Fin.ofNat _ (hi.val - lo.val) := by
      apply Fin.ext
      rw [Fin.sub_val_of_le h.le, Fin.val_ofNat, Nat.mod_eq_of_lt (by have := hi.isLt; omega)]
    have hn : (copySlice s.val ns.val t.val nt.val).length ≠ 0 :=
      hlen ▸ Nat.sub_ne_zero_of_lt (Fin.lt_def.mp h)
    simp only [wordStores, stores, h, hn, ↓reduceIte, offset s hsle, offset t htle, len]
    rw [hhi, hlo]
    rfl
  · simp [wordStores, stores, h, hlen, Nat.sub_eq_zero_of_le (le_of_not_gt h)]

/-- A reset call computes the interval intersection and returns the next
pair identifier. The two endpoint bounds suffice for correct word arithmetic. -/
theorem visit_native (p : Fin 6 → Word w) (k : Word w) (m : Memory w)
    (hs : (m (p 1 + oldIndex p k).val).val + (m (p 2 + oldIndex p k).val).val < 2^w)
    (ht : (m (p 3 + newIndex p k).val).val + (m (p 4 + newIndex p k).val).val < 2^w) :
    let M := table.instantiate w p
    execute M.program 38 (M.program.start k) m [] = some (report p k m (slice p k m)) := by
  dsimp only
  let r := registers p k m
  rw [execute_reads p k m 14, execute_stores p k m _ rfl rfl,
    stores_exact (r 11) (r 0) (r 1) (r 2) (r 3) hs ht]
  rfl

end CompressorRecords.SliceRAM.IndexedPair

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
-- module Solutions.OAIQ684.VPVNP_CompressorSliceSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheduling the compressor's interval records

The source-major Cartesian scan uses one persistent pair number. Its quotient
and remainder select source and target fields in their two external arrays.
The output frame for that pair consists of three words, two offsets and a
length. Empty intersections have length zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceSchedule

open BurstRAM BurstRAM.PrivateRAM Compression.PackingData

private theorem fields_eq_ofFn (ws : List ℕ) :
    fieldsFrom 0 0 ws = List.ofFn (fun i : Fin ws.length => fieldAt ws i) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have h : i < ws.length := by simpa using hi
  simp [fieldsFrom_get ws 0 0 i h, fieldAt]

private theorem emitted_succ (old new : List ℕ) (k t : ℕ) :
    emitted old new k (t+1) =
      (if (sliceAt old new k).length = 0 then 0 else 1) + emitted old new (k+1) t := by
  simp only [emitted, List.range'_succ, List.map_cons, List.countP_cons, intersectFields, sliceAt]
  split <;> simp [Nat.add_comm, *]

variable {w : ℕ}

private theorem frame_outside (m : Memory w) (a : ℕ) (s : CopySlice) (x : ℕ)
    (hx : x < a ∨ a + 3 ≤ x) : writeFrame m a s x = m x := by
  simp [writeFrame, show x ≠ a by omega, show x ≠ a+1 by omega, show x ≠ a+2 by omega]

private theorem field_bounds (ws : List ℕ) (i : ℕ) (hi : i < ws.length) :
    (fieldAt ws i).start + (fieldAt ws i).width ≤ ws.sum := by
  have h : fieldAt ws i ∈ fieldsFrom 0 0 ws := by
    rw [fields_eq_ofFn]
    exact List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩
  simpa using (fieldsFrom_bounds h).2.2.2

private theorem indices_lt {m n k : ℕ} (h : k < m*n) :
    k / n < m ∧ k % n < n := by
  have hn : 0 < n := by by_contra! hn; rw [show n = 0 by omega, Nat.mul_zero] at h; omega
  exact ⟨(Nat.div_lt_iff_lt_mul hn).mpr h, Nat.mod_lt k hn⟩

private theorem pair_bounds (old new : List ℕ) (k : ℕ) (hk : k < old.length * new.length) :
    let p := pairAt old new k
    p.1.start + p.1.width ≤ old.sum ∧ p.2.start + p.2.width ≤ new.sum :=
  ⟨field_bounds _ _ (indices_lt hk).1, field_bounds _ _ (indices_lt hk).2⟩

private theorem slice_fits (old new : List ℕ) (k : ℕ) (hk : k < old.length * new.length)
    (hs : old.sum < 2^w) (ht : new.sum < 2^w) :
    let s := sliceAt old new k
    s.sourceOffset < 2^w ∧ s.targetOffset < 2^w ∧ s.length < 2^w := by
  have hb := pair_bounds old new k hk
  dsimp only [sliceAt, copySlice]
  dsimp only at hb
  omega

private theorem frame_step {old new : List ℕ} {p : Fin 6 → Word w} {initial mem : Memory w}
    {k : ℕ} (reg : FrameSpace p old.length new.length) (hs : old.sum < 2^w)
    (ht : new.sum < 2^w) (hk : k < old.length * new.length) (h : FramesAt p old new initial mem k) :
    FramesAt p old new initial (writeFrame mem ((p 5).val + 3*k) (sliceAt old new k)) (k+1) := by
  let a := (p 5).val + 3*k
  let s := sliceAt old new k
  let post := writeFrame mem a s
  have sameInput (t : Fin 4) (i : ℕ) (hi : i < (if t.val < 2 then old.length else new.length)) :
      post ((p t.succ.castSucc).val + i) = mem ((p t.succ.castSucc).val + i) := by
    apply frame_outside
    have := reg.apart t
    dsimp only [a]
    omega
  obtain ⟨hf₀,hf₁,hf₂⟩ := slice_fits old new k hk hs ht
  constructor
  · constructor
    · intro i hi; exact (congrArg Fin.val (sameInput 0 i hi)).trans (h.inputs.oldStart i hi)
    · intro i hi; exact (congrArg Fin.val (sameInput 1 i hi)).trans (h.inputs.oldWidth i hi)
    · intro i hi; exact (congrArg Fin.val (sameInput 2 i hi)).trans (h.inputs.newStart i hi)
    · intro i hi; exact (congrArg Fin.val (sameInput 3 i hi)).trans (h.inputs.newWidth i hi)
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [frame_outside _ _ _ _ (Or.inl (by omega)), h.lengths j hj]
    · simp [writeFrame, Fin.ofNat, Nat.mod_eq_of_lt hf₂]
  · intro j hj hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [frame_outside _ _ _ _ (Or.inl (by omega)), frame_outside _ _ _ _ (Or.inl (by omega))]
      exact h.offsets j hj hp
    · simp [writeFrame, hp.ne', Fin.ofNat, Nat.mod_eq_of_lt hf₀, Nat.mod_eq_of_lt hf₁]
  · intro x hx
    rw [frame_outside _ _ _ _ (by omega), h.outside x (by omega)]

open SliceRAM.IndexedPair

private theorem read_inputs {p : Fin 6 → Word w} {old new : List ℕ} {mem : Memory w}
    (reg : FrameSpace p old.length new.length) (h : Inputs p old new mem)
    (id : Word w) (hk : id.val < old.length * new.length) :
    let f := pairAt old new id.val
    (mem (p 1 + oldIndex p id).val).val = f.1.start ∧
    (mem (p 2 + oldIndex p id).val).val = f.1.width ∧
    (mem (p 3 + newIndex p id).val).val = f.2.start ∧
    (mem (p 4 + newIndex p id).val).val = f.2.width := by
  obtain ⟨hi,hj⟩ := indices_lt hk
  have hd : (oldIndex p id).val = id.val / new.length := by
    change (id.val / (p 0).val) % (2^w) = _
    rw [reg.targetCount, Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt id.isLt)]
  have hm : (newIndex p id).val = id.val % new.length := by
    change (id.val % (p 0).val) % (2^w) = _
    rw [reg.targetCount, Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt id.isLt)]
  have addr (t : Fin 4) (v : Word w)
      (hv : v.val < (if t.val < 2 then old.length else new.length)) :
      (p t.succ.castSucc + v).val = (p t.succ.castSucc).val + v.val := by
    have := reg.inputsFit t
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  have a₀ : (p 1 + oldIndex p id).val = (p 1).val + (oldIndex p id).val := addr 0 _ (hd ▸ hi)
  have a₁ : (p 2 + oldIndex p id).val = (p 2).val + (oldIndex p id).val := addr 1 _ (hd ▸ hi)
  have a₂ : (p 3 + newIndex p id).val = (p 3).val + (newIndex p id).val := addr 2 _ (hm ▸ hj)
  have a₃ : (p 4 + newIndex p id).val = (p 4).val + (newIndex p id).val := addr 3 _ (hm ▸ hj)
  rw [a₀, a₁, a₂, a₃]
  simp [hd, hm, pairAt, fieldAt, hi, hj, h.oldStart _ hi, h.oldWidth _ hi, h.newStart _ hj, h.newWidth _ hj]

private theorem after_indexed {p : Fin 6 → Word w} {old new : List ℕ}
    (reg : FrameSpace p old.length new.length) (mem : Memory w) (id : Word w)
    (hk : id.val < old.length * new.length) (s : CopySlice) :
    after mem (report p id mem s).events = writeFrame mem ((p 5).val + 3*id.val) s := by
  let a := (p 5).val + 3*id.val
  have hf := reg.framesFit
  have h1 : (1 : Word w).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2^w by omega)]
  have hb : (base p id).val = a := base_val p id (by omega)
  have hb₁ : (base p id+1).val = a+1 := by
    rw [Fin.val_add, hb, h1, Nat.mod_eq_of_lt (by dsimp [a]; omega)]
  have hb₂ : (base p id+1+1).val = a+2 := by
    rw [Fin.val_add, hb₁, h1, Nat.mod_eq_of_lt (by dsimp [a]; omega)]
  rw [report_after]
  funext x
  by_cases hz : s.length = 0 <;> by_cases h₀ : x = a <;> by_cases h₁ : x = a + 1 <;>
    by_cases h₂ : x = a + 2 <;>
    simp [writeFrame, writeMemory, hb, hb₁, hb₂, ← show a = (p 5).val + 3*id.val from rfl,
      hz, h₀, h₁, h₂]

/-- A contiguous segment of actual pair calls carries the linear pair cursor
and writes every completed frame. The scan starts from arbitrary prior contents
of its unused output slots. -/
theorem frameSegment_run {p : Fin 6 → Word w} {old new : List ℕ}
    (reg : FrameSpace p old.length new.length) (hs : old.sum < 2^w) (ht : new.sum < 2^w)
    {initial mem : Memory w} {k : ℕ} (h : FramesAt p old new initial mem k)
    (t : ℕ) (htot : k+t ≤ old.length * new.length) :
    let M := table.instantiate w p
    let idx := Fin.ofNat (2^w)
    ∃ rs, runSegment M.program 38 (some (idx k)) mem (List.replicate t []) = some rs ∧
      FramesAt p old new initial (after mem (eventLog rs)) (k+t) ∧
      endState (some (idx k)) rs = some (idx (k+t)) ∧ rs.length = t ∧
      (rs.map Report.probes).sum = 5*t + 2*emitted old new k t ∧
      (rs.map fun r => r.events.length+1).sum = 34*t + 4*emitted old new k t := by
  let idx := Fin.ofNat (2^w)
  let M := table.instantiate w p
  induction t generalizing k mem with
  | zero => exact ⟨[],rfl,by simpa [after,eventLog] using h,rfl,rfl,by simp [emitted],by simp [emitted]⟩
  | succ t ih =>
    have hk : k < old.length * new.length := by omega
    have hv : (idx k).val = k := Nat.mod_eq_of_lt (hk.trans reg.cursorFit)
    have hn : idx k + 1 = idx (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2^w by have := reg.cursorFit; omega), hv]
      rfl
    obtain ⟨h₀,h₁,h₂,h₃⟩ := read_inputs reg h.inputs (idx k) (by simpa only [hv] using hk)
    rw [hv] at h₀ h₁ h₂ h₃
    have hb := pair_bounds old new k hk
    dsimp only at hb
    have hs' : slice p (idx k) mem = sliceAt old new k := by
      simp only [slice, h₀, h₁, h₂, h₃, sliceAt]
    have hvst := visit_native p (idx k) mem (by rw [h₀,h₁]; omega) (by rw [h₂,h₃]; omega)
    rw [hs'] at hvst
    let r := report p (idx k) mem (sliceAt old new k)
    have hnext := frame_step reg hs ht hk h
    have hm := after_indexed reg mem (idx k) (by simpa only [hv] using hk) (sliceAt old new k)
    rw [hv] at hm
    change after mem r.events = _ at hm
    obtain ⟨rs,hr,hf,he,hlen,hcost,hinst⟩ := ih (hm ▸ hnext) (by omega)
    have hresult : r.result = some (idx (k+1)) := congrArg some hn
    refine ⟨r::rs,?_,?_,?_,by simp [hlen],?_,?_⟩
    · change runSegment M.program 38 (some (idx k)) mem (List.replicate (t+1) []) = _
      rw [List.replicate_succ, runSegment, hvst]
      change (runSegment M.program 38 r.result (after mem r.events) (List.replicate t [])).map _ = _
      rw [hresult,hr]; rfl
    · have hl : after mem (eventLog (r :: rs)) = after (after mem r.events) (eventLog rs) := by
        change List.foldl BurstRAM.update mem (r.events ++ eventLog rs) = _
        rw [List.foldl_append]; rfl
      simpa only [hl, show k+(t+1)=k+1+t by omega] using hf
    · change endState r.result rs = _
      rw [hresult, he, show k+1+t = k+(t+1) by omega]
    · have hc := (report_cost p (idx k) mem (sliceAt old new k)).1
      change r.probes = _ at hc
      simp only [List.map_cons, List.sum_cons, hcost, hc, emitted_succ]
      split <;> omega
    · have hc := (report_cost p (idx k) mem (sliceAt old new k)).2
      change r.events.length + 1 = _ at hc
      simp only [List.map_cons, List.sum_cons, hinst, hc, emitted_succ]
      split <;> omega

open SliceRAM

end CompressorRecords.SliceSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkKernelSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical slice records of the six-party shrinking kernel

AB reads use the two bundle numberings at both endpoints. Surviving wires
use the selected payload-plus-selector width and the fixed subdivision count
of their role edge. The live frame stores the source offset, target offset
and length used by the local kernel.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceArrays

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open SliceSchedule

variable {w : ℕ}

section Bundle

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c)
variable (number : P.BundleNumbering) (order : P.ThickNumbering) (width : Arc V H Tag L d c → ℕ)
variable (b : Site V Tag L × Fin d)

theorem thickWidths_sum : (thickWidths P order width b).sum = P.bundleWidth width b := by
  rw [thickWidths,orderedWidths,List.sum_ofFn,bundleWidth]
  exact (order b).symm.sum_comp (fun a : P.ThickFiber b => width a.1.1)

end Bundle


end CompressorRecords.ShrinkSliceArrays

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceIndexedStarts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval frames from precomputed field starts

The sorted shrinking-bundle tables already contain field starts. Read them
directly during the pair scan, then index each positive frame at both ends.
A row occupies consecutive count cells, frames and endpoint-reference cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IndexedStarts

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SliceRAM SliceSchedule

variable {w : ℕ}

private theorem pair_space {input : Fin 4 → Word w} {B : Word w} {m n : ℕ}
    (h : Space input B m n) : FrameSpace (pair input B m n) m n := by
  have hf := h.fits
  unfold capacity at hf
  have hb : ((pair input B m n) 5).val = B.val+m+n := Nat.mod_eq_of_lt (by omega)
  constructor
  · exact Nat.mod_eq_of_lt (by omega)
  · omega
  · intro i; have hi := h.reads i; fin_cases i <;> exact hi.trans B.isLt.le
  · rw [hb]; omega
  · intro i; left
    rw [hb]
    have hi := h.reads i
    fin_cases i <;> exact hi.trans (by omega)

private theorem adj_space {input : Fin 4 → Word w} {B : Word w} {m n : ℕ}
    (h : Space input B m n) : AdjRegions (adj B m n) := by
  obtain ⟨n',m',a,b,c,d,e⟩ := adj_vals h
  have hf := h.fits
  dsimp [capacity] at hf
  constructor <;> simp only [oldBank,newBank,AdjBank.stop,n',m',a,b,c,d,e,Nat.mul_comm n m] <;> omega

end CompressorRecords.IndexedStarts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# All AB copy slices in the shrinking graph

Each assigned bundle receives a contiguous bank. The three native scans
clear the endpoint counts, read both existing prefix columns to write
interval frames, and link positive frames into the two endpoint directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceTable

open BurstRAM Compression Compression.PackingData BundleLists ShrinkSliceArrays
open IndexedStarts

variable {w : ℕ}

variable {thick ab : Fin 5 → Word w} {rows m n first : ℕ}
variable (L : Layout thick ab rows m n first)

include L

omit L

section Graph

variable {V H Tag Lanes : Type} {d c nv : ℕ}
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype Lanes]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq Lanes]
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup Lanes]
variable (P : PackingData V H Tag Lanes d c) (site : Site V Tag Lanes ≃ Fin nv)
variable (width : Arc V H Tag Lanes d c → ℕ) (dd : P.ThickNumbering) (cd : P.BundleNumbering)

local notation "ns" => 2^c*d/4
local notation "nt" => pieceCount d c
local notation "ord" => portIndex site (d := d)

set_option maxHeartbeats 600000 in
private theorem inputs (t u p : Fin 5 → Word w) (mem : Memory w)
    (h : DemandWidths.Stored P site width dd cd t u p mem)
    (l : Layout t p (nv*d) ns nt first) (i : Fin (nv*d)) :
    let b := (ord).symm i
    let src := thickWidths P dd width b
    let dst := abWidths P cd width b
    let B := bank (w := w) first ns nt i.val
    SliceSchedule.Inputs (pair (columns t p i.val) B ns nt) src dst mem := by
  intro b src dst B
  have hb : ord b = i := (ord).apply_symm_apply _
  have hm : src.length = ns := List.length_ofFn
  have hn : dst.length = nt := List.length_ofFn
  obtain ⟨s₀,w₀,s₁,w₁⟩ := columns_val l i
  let data := pair (columns t p i.val) B ns nt
  constructor
  · intro j hj
    let k : Fin ns := ⟨j,hm ▸ hj⟩
    let a := (dd b).symm k
    have read := h.thickStarts b a
    rw [hb,show dd b a = k from (dd b).apply_symm_apply k] at read
    have start := congrArg Field.start (fieldAt_ordered (dd b) (fun a : P.ThickFiber b => width a.1.1) a)
    rw [show dd b a = k from (dd b).apply_symm_apply k] at start
    change (src.take j).sum = _ at start
    change (mem (((columns t p i.val) 0).val+j)).val = _
    rw [s₀,start]; exact read
  · intro j hj
    let k : Fin ns := ⟨j,hm ▸ hj⟩
    have read := h.thickWidths b k
    rw [hb] at read
    change (mem (((columns t p i.val) 1).val+j)).val = _
    rw [w₀]; simp only [src,thickWidths,orderedWidths,List.getElem_ofFn]; exact read
  · intro j hj
    let k : Fin nt := ⟨j,hn ▸ hj⟩
    let a := (cd b).symm k
    have read := h.ab.starts b k
    rw [hb] at read
    have start := congrArg Field.start (fieldAt_ordered (cd b) (fun z : P.MotifFiber b => P.abWidth cd width z.1) a)
    rw [show cd b a = k from (cd b).apply_symm_apply k] at start
    change (dst.take j).sum = _ at start
    change (mem (((columns t p i.val) 2).val+j)).val = _
    rw [s₁,start]; exact read
  · intro j hj
    let k : Fin nt := ⟨j,hn ▸ hj⟩
    have read := h.ab.widths b k
    rw [hb] at read
    change (mem (((columns t p i.val) 3).val+j)).val = _
    rw [w₁]; simp only [dst,abWidths,orderedWidths,List.getElem_ofFn]; exact read

end Graph

end CompressorRecords.ShrinkABSliceTable

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Whole-level calendar visits for the shrinking AB slice bank

Each fixed field count or rank pair contributes one catalog visit. The global
cursor ranges over assigned bundles. Register operands are computed from
that ordinal and the level's four sorted width/offset heads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM PhaseRecipe BlockPlanner
open IndexedStarts ShrinkABSliceTable SliceRAM
open scoped Fin.CommRing

variable {w : ℕ}

variable (I : Inputs) (pub : Fin 5 → Word w) (s : Word w) (mem : Memory w)


private theorem affine {k : ℕ} (par : Fin k → Affine) (j : Fin k) (id : ℕ) (row : Word w) (m : Memory w) :
    FlatRows.value (fun _ => false) (evaluated pub s mem par id) row m j.castSucc =
      (par j).1.eval pub s mem+row*(par j).2.eval pub s mem := by
  simp [FlatRows.value,FlatRows.addr,evaluated,arguments,FlatRows.field,Expr.eval]

private theorem local_val {k : ℕ} (par : Fin k → Affine) (id : ℕ) (row : Word w) (m : Memory w) :
    FlatRows.value (fun _ => false) (evaluated pub s mem par id) row m (Fin.last k) = (id : Word w) := by
  simp [FlatRows.value,FlatRows.addr,evaluated,arguments,FlatRows.field,Expr.eval,constant]

private theorem bank_add (B i cap offset : ℕ) :
    (B : Word w)+(offset : Word w)+(i : Word w)*(cap : Word w) = Fin.ofNat _ (B+i*cap+offset) := by
  change _ = ((B+i*cap+offset : ℕ) : Word w)
  push_cast <;> ring

variable {t p : Fin 5 → Word w} {rows first : ℕ}
variable (D : Describes I pub s mem t p rows first)
include D

theorem clear_operands (m n id row : ℕ) (m' : Memory w) :
    (fun j : Fin 1 => FlatRows.value (fun _ => false) (evaluated pub s mem (clearParams I m n) id)
      (row : Word w) m' j.castSucc) = (fun _ => bank first m n row) := by
  funext j
  rw [affine]
  change I.firstBank.eval pub s mem+0+(row : Word w)*((capacity m n : ℕ) : Word w) = _
  rw [D.start,add_zero]
  change _ = ((first+row*capacity m n : ℕ) : Word w)
  push_cast; rfl

theorem pair_operands {m n : ℕ} (L : Layout t p rows m n first) (id : ℕ) (i : Fin rows) (m' : Memory w) :
    (fun j : Fin 6 => FlatRows.value (fun _ => false) (evaluated pub s mem (pairParams I m n) id)
      (i.val : Word w) m' j.castSucc) = IndexedStarts.pair (columns t p i.val) (bank first m n i.val) m n := by
  funext j
  rw [affine]
  have hb := bank_val L i
  fin_cases j
  · simp [pairParams,constant,IndexedStarts.pair,Expr.eval]
  · change I.oldStarts.eval pub s mem+_ * I.oldStride.eval pub s mem = Fin.ofNat _ ((t 3).val+i.val*(t 1).val)
    rw [D.oldStarts,D.oldStride]; change _ = (((t 3).val+i.val*(t 1).val : ℕ) : Word w); push_cast; rfl
  · change I.oldWidths.eval pub s mem+_ * I.oldStride.eval pub s mem = Fin.ofNat _ ((t 2).val+i.val*(t 1).val)
    rw [D.oldWidths,D.oldStride]; change _ = (((t 2).val+i.val*(t 1).val : ℕ) : Word w); push_cast; rfl
  · change I.newStarts.eval pub s mem+_ * I.newStride.eval pub s mem = Fin.ofNat _ ((p 4).val+i.val*(p 1).val)
    rw [D.newStarts,D.newStride]; change _ = (((p 4).val+i.val*(p 1).val : ℕ) : Word w); push_cast; rfl
  · change I.newWidths.eval pub s mem+_ * I.newStride.eval pub s mem = Fin.ofNat _ ((p 3).val+i.val*(p 1).val)
    rw [D.newWidths,D.newStride]; change _ = (((p 3).val+i.val*(p 1).val : ℕ) : Word w); push_cast; rfl
  · change I.firstBank.eval pub s mem+((m+n : ℕ) : Word w)+(i.val : Word w)*((capacity m n : ℕ) : Word w) =
      Fin.ofNat _ ((bank (w := w) first m n i.val).val+m+n)
    rw [D.start,hb,bank_add]; congr 1; omega

theorem refs_operands {m n : ℕ} (L : Layout t p rows m n first) (id : ℕ) (i : Fin rows) (m' : Memory w) :
    (fun j : Fin 7 => FlatRows.value (fun _ => false) (evaluated pub s mem (refParams I m n) id)
      (i.val : Word w) m' j.castSucc) = IndexedStarts.adj (bank first m n i.val) m n := by
  funext j
  rw [affine]
  have hb := bank_val L i
  have fieldVal (o : ℕ) : (bankField I m n o).1.eval pub s mem+(i.val : Word w)*(bankField I m n o).2.eval pub s mem =
      Fin.ofNat (2^w) ((bank (w := w) first m n i.val).val+o) := by
    change I.firstBank.eval pub s mem+(o : Word w)+(i.val : Word w)*(capacity m n : Word w) = _
    rw [D.start,bank_add,hb]
  fin_cases j
  · change (n : Word w)+(i.val : Word w)*0 = Fin.ofNat _ n; simp
  · change (m : Word w)+(i.val : Word w)*0 = Fin.ofNat _ m; simp
  · apply (fieldVal (m+n)).trans; congr 1; omega
  · apply (fieldVal 0).trans; exact Fin.ext (Nat.mod_eq_of_lt (bank (w := w) first m n i.val).isLt)
  · apply (fieldVal (m+n+3*(m*n))).trans; congr 1; omega
  · exact fieldVal m
  · apply (fieldVal (m+n+4*(m*n))).trans; congr 1; omega

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense shrinking visits between greedy preparation and term selection

The preliminary placement uses layout zero. Classification, append, gather
and rank work in the dyadic rank arena. After ranking, its gathered-key
rectangle becomes the absolute motif ID rectangle. Sorted widths, the two
prefixes and AB pieces occupy the consecutive width arena. The resulting
heads are the inputs to the motif demand and term planners.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable (step a : ℕ) (origin : Expr)

variable (shape : DescriptorSpace.Shape)


section Readback

variable {step a shape origin} {g w : ℕ} (X : State a (packingLaneBits a g))
variable {pub : Fin 5 → Word w} {state : Word w} {m : Memory w} {T : IncidenceDirectory w} {start : ℕ}

local notation "ev" => Expr.eval pub state m
local notation "Z" => ShrinkInput.plan X start
local notation "q" => ShrinkRankSpace.Shape.collectBank (ShrinkInput.plan X start) w
local notation "sh" => ShrinkInput.placementBank X T start
local notation "rankWord" => (Fin.ofNat (2^w) (ShrinkRankSpace.Shape.ranks (ShrinkInput.plan X start)))
local notation "W" => ShrinkInput.widthBase X start
local notation "scatter" => ShrinkWidthArena.scatterBank T q rankWord W
local notation "prefix" => ShrinkWidthArena.prefixBase X q W

variable (h : Reads X shape step origin pub state m start T)

include h in
theorem prefix_bank (motif : Bool) (fit : (Z).stop < 2^w) :
    (fun i ↦ ev (prefixParams step a origin motif i)) = ShrinkWidthArena.prefixBank X T q rankWord W motif := by
  have v := head_values X h
  obtain ⟨hp,ht,_⟩ := end_heads X h fit
  have stride : (scatter 3).val = (Z).Q := ((Z).values T sh Fintype.card_pos fit).stride
  have width : (scatter 4).val = W := Nat.mod_eq_of_lt fit
  cases motif <;> funext i <;> fin_cases i
  · rfl
  · rfl
  · change ev (sorted step a origin) = Fin.ofNat _ (scatter 4).val
    rw [width]; exact v.sorted
  · exact hp
  · change ev (totalStart step a origin) = Fin.ofNat _ (prefix+2*((Z).B*(scatter 3).val))
    rw [stride]; exact ht
  · rfl
  · rfl
  · change ev ((sorted step a origin).add (blockSize step a)) = Fin.ofNat _ ((scatter 4).val+(Z).B*(scatter 3).val)
    rw [eval_add,v.sorted,v.blockSize,width,stride,← Nat.cast_add]; rfl
  · change ev ((prefixStart step a origin).add (blockSize step a)) = Fin.ofNat _ (prefix+(Z).B*(scatter 3).val)
    rw [eval_add,hp,v.blockSize,stride,← Nat.cast_add]; rfl
  · change ev ((totalStart step a origin).add (bundles step a)) =
      Fin.ofNat _ (prefix+2*((Z).B*(scatter 3).val)+(Z).B)
    rw [eval_add,ht,eval_bundles X h,stride,← Nat.cast_add]; rfl

include h in
theorem ab_bank (fit : (Z).stop < 2^w) :
    (fun i ↦ ev (abParams step a origin i)) = ShrinkWidthArena.abBank X T q rankWord W := by
  have ab := (end_heads X h fit).2.2
  have total := congrFun (prefix_bank X h false fit) 4
  have v := head_values X h
  funext i; fin_cases i
  · rfl
  · rfl
  · exact total
  · exact ab
  · change ev ((abStart step a origin).add (blockSize step a)) = _
    rw [eval_add,ab,v.blockSize,← Nat.cast_add]; rfl

end Readback

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScatterCall
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A native call with a bank of scattered stores

A finite list of assignments snapshots every operand from the entry memory.
The call then stores selected registers to computed addresses and returns
one designated register. The exact external effect is a fold of these stores.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScatterCall

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (eval_cost)

variable {w r k : ℕ}

private theorem assignments (xs : List (Assign r k)) (pub : Fin k → Word w) (st : Word w)
    (m : Memory w) (rs : Regs w r) :
    let out := evaluate pub st m xs rs
    trace pub st (xs.map op) rs m = some (out.1,out.2,m) := by
  induction xs generalizing rs with
  | nil => rfl
  | cons a as ih =>
    have effect : (op a).effect pub st rs m = some (a.rhs.event m rs,
        Function.update rs a.dst (a.rhs.value pub st m rs),m) := by
      cases a with | mk dst rhs => cases rhs <;> rfl
    simp only [List.map_cons,trace,effect,bind,Option.bind_some,ih,evaluate]; rfl

private theorem writing (xs : List (Fin r × Fin r)) (pub : Fin k → Word w) (st : Word w)
    (m : Memory w) (rs : Regs w r) :
    trace pub st (xs.map (fun (i,j) => .write i j)) rs m =
      some (storeLog (stores rs xs),rs,applyStores m (stores rs xs)) := by
  induction xs generalizing m with
  | nil => rfl
  | cons av xs ih =>
    cases av
    simp [trace,Op.effect,ih,stores,storeLog,applyStores]

private theorem trace_call (xs : List (Assign r k)) (writes : List (Fin r × Fin r)) (ret : Fin r)
    (pub : Fin k → Word w) (st : Word w) (m : Memory w) :
    let out := evaluate pub st m xs (fun _ => 0)
    trace pub st (ops xs writes) (fun _ => 0) m = some
      ((report xs writes ret pub st m).events,out.2,applyStores m (stores out.2 writes)) := by
  rw [ops,trace_append,assignments]; simp only [Option.bind_some,writing]; rfl

theorem native (xs : List (Assign r k)) (writes : List (Fin r × Fin r)) (ret : Fin r)
    (pub : Fin k → Word w) (st : Word w) (m : Memory w) :
    let T := ((template (ops xs writes) ret).instantiate w pub).program
    execute T (1+(ops xs writes).length) (T.start st) m [] = some (report xs writes ret pub st m) := by
  let T := (template (ops xs writes) ret).instantiate w pub
  change execute T.program (1+(ops xs writes).length) ⟨T.entry,st,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template,run_eq_trace,trace_call xs writes ret]; simp [report]

theorem effect (xs : List (Assign r k)) (writes : List (Fin r × Fin r)) (ret : Fin r)
    (pub : Fin k → Word w) (st : Word w) (m : Memory w) :
    after m (report xs writes ret pub st m).events =
      applyStores m (stores (evaluate pub st m xs (fun _ => 0)).2 writes) :=
  Greedy.trace_after (trace_call xs writes ret pub st m)

theorem cost (xs : List (Assign r k)) (writes : List (Fin r × Fin r)) (ret : Fin r)
    (pub : Fin k → Word w) (st : Word w) (m : Memory w) :
    let rep := report xs writes ret pub st m
    rep.events.length = xs.length+writes.length ∧ rep.probes = (xs.map fun a => a.rhs.reads).sum + writes.length ∧
      choiceBits rep.events = [] := by
  dsimp only
  have e := eval_cost pub st m xs (fun _ => 0)
  have sl (vs : List (Word w × Word w)) : countProbes (storeLog vs) = vs.length := by
    induction vs with | nil => rfl | cons x xs ih => simpa only [storeLog,List.map_cons,countProbes,List.length_cons,Nat.add_comm 1] using congrArg Nat.succ ih
  refine ⟨by simp [report,storeLog,stores,e.1],?_,(execute_spec (native xs writes ret pub st m)).2.2⟩
  change countProbes (_ ++ storeLog _) = _
  rw [Greedy.probes_append,e.2,sl]; simp [stores]

theorem outside (xs : List (Word w × Word w)) (m : Memory w) (x : ℕ)
    (h : ∀ av ∈ xs, av.1.val ≠ x) : applyStores m xs x = m x := by
  induction xs generalizing m with
  | nil => rfl
  | cons av xs ih =>
    change applyStores (writeMemory m av.1 av.2) xs x = _
    rw [ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    exact ite_eq_right (h av List.mem_cons_self).symm

theorem stored (xs : List (Word w × Word w)) (m : Memory w) {x : ℕ} {v : Word w}
    (live : ∃ av ∈ xs, av.1.val = x) (agree : ∀ av ∈ xs, av.1.val = x → av.2 = v) :
    applyStores m xs x = v := by
  induction xs generalizing m with
  | nil => simp at live
  | cons av xs ih =>
    change applyStores (writeMemory m av.1 av.2) xs x = _
    by_cases h : ∃ u ∈ xs, u.1.val = x
    · exact ih _ h (fun u hu => agree u (List.mem_cons_of_mem _ hu))
    · rw [outside _ _ _ (fun u hu he => h ⟨u,hu,he⟩)]
      have ha : av.1.val = x := by
        obtain ⟨u,hu,he⟩ := live
        rcases List.mem_cons.mp hu with rfl | hu
        · exact he
        · exact (h ⟨u,hu,he⟩).elim
      simp [writeMemory,ha,agree av List.mem_cons_self ha]

end CompressorRecords.ScatterCall

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceSweep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the shrinking supply rows

Each dense term contributes four surviving rows. The width cells use the
absolute old CD arc number. The interval frames use the dense term number.
The total cell immediately precedes each row's private interval workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression SliceSchedule ShrinkSliceArrays

variable {w : ℕ}

private theorem rows_separate {i j width : ℕ} (hne : i ≠ j) :
    i*width+width ≤ j*width ∨ j*width+width ≤ i*width := by
  rcases lt_or_gt_of_ne hne with hi | hj
  · exact Or.inl (Nat.succ_mul i width ▸ Nat.mul_le_mul_right width hi)
  · exact Or.inr (Nat.succ_mul j width ▸ Nat.mul_le_mul_right width hj)

variable {ι : Type*}


variable {n A : ℕ}

namespace Allocation

variable (D : Allocation w n A)

theorem apart (h : D.Fits) (i : Id n) :
    (D.row i).total.val < (D.row i).dst.val ∨
      (D.row i).dst.val+(D.row i).count.val ≤ (D.row i).total.val := by
  obtain ⟨_,ht,_,hd,hc⟩ := D.row_vals h i
  right
  rw [ht,hd,hc]
  exact (Nat.add_le_add_left (D.sub_le i.2) _).trans ((D.width_stop i).trans (Nat.le_add_right ..))

private theorem key_injective : Function.Injective D.absoluteKey := by
  intro i j he
  have h := finProdFinEquiv.injective he
  exact Prod.ext (D.absolute.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem separate (h : D.Fits) {i j : Id n} (hne : i ≠ j) (x : ℕ)
    (hi : ¬ (D.row i).Outside x) : (D.row j).Outside x := by
  rw [D.outside_iff h i] at hi
  rw [D.outside_iff h j]
  have hkey : (D.absoluteKey i).val ≠ (D.absoluteKey j).val :=
    fun e => hne (D.key_injective (Fin.ext e))
  have hden : (denseKey i).val ≠ (denseKey j).val :=
    fun e => hne (finProdFinEquiv.injective (Fin.ext e))
  have hw := rows_separate (width := D.stride) hkey
  have hr := rows_separate (width := D.recordStride) hden
  have hwi := D.width_stop i
  have hwj := D.width_stop j
  have hci := D.sub_le i.2
  have hcj := D.sub_le j.2
  have hri := D.local_stop i
  have hrj := D.local_stop j
  dsimp only [widthStart,recordStart] at *
  omega

theorem termOutside (h : D.Fits) (i : Id n) (j : Fin n) (x : ℕ) (hx : x < D.termStart j+10) :
    (D.row i).Outside x := by
  rw [D.outside_iff h i]
  have hterm := D.term_stop h j
  have hw : D.widthBase ≤ D.widthStart i := Nat.le_add_right ..
  have hr : D.widthBase ≤ D.recordStart i := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact ⟨Or.inl (by omega),Or.inl (by omega)⟩

end Allocation

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingNative
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed native surviving-slice visit for one subdivision

Each of the four role passes has a constant public bank. Its ordinal gives
the dense motif number and subdivision index. Four reads obtain the absolute
arc number, the common layout, the repetition word and the selected payload.
The call writes the balanced width and both endpoint directories directly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe PhaseRecipe
open scoped Fin.CommRing

variable {w : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem registers (p : Public w) (st : Word w) (m : Memory w) :
    let rs := (evaluate p st m lines (fun _ => 0)).2
    let d := read p st m
    (∀ f, rs (destinations f) = d.addresses f ∧ rs (sources f) = d.values f) ∧ rs 44 = st+1 := by
  constructor
  · intro f; fin_cases f <;> exact ⟨rfl,rfl⟩
  · rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem native (p : Public w) (st : Word w) (m : Memory w) :
    let T := (pass.table.instantiate w p).program
    let rep := report p st m
    execute T (1+ops.length) (T.start st) m [] = some rep ∧ rep.result = some (st+1) ∧
      after m rep.events = ScatterCall.applyStores m (stores (read p st m)) ∧
      rep.probes = 17 ∧ rep.events.length = ops.length ∧ choiceBits rep.events = [] := by
  obtain ⟨fields,ret⟩ := registers p st m
  obtain ⟨steps,probes,bits⟩ := ScatterCall.cost lines writes 44 p st m
  refine ⟨ScatterCall.native lines writes 44 p st m,congrArg some ret,?_,probes.trans (by decide),?_,bits⟩
  · rw [ScatterCall.effect]
    unfold stores ScatterCall.stores writes
    rw [List.map_ofFn]
    exact congrArg (ScatterCall.applyStores m) (congrArg List.ofFn (funext fun f => Prod.ext (fields f).1 (fields f).2))
  · exact steps.trans (by simp [ops,ScatterCall.ops])

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Visiting every bundle in one online calendar stage

The persistent cursor of a calendar visit is the bundle ordinal. Its report
updates that bundle's bank and advances the cursor. A finite stage list may
therefore transpose the fixed per-bundle operations while retaining the
input columns and every previously completed bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlatRows

open BurstRAM

variable {w R : ℕ} {C J : Type*}

theorem scan (P : BurstRAM.Program w C) (fuel : ℕ) (R : ℕ)
    (shared : Memory w → Prop) (bank : Fin R → ℕ → Prop)
    (apart : ∀ {i j : Fin R}, i ≠ j → ∀ x, bank i x → ¬ bank j x)
    (before done : Fin R → Memory w → Prop)
    (keepBefore : ∀ i m out, before i m → (∀ x, bank i x → out x = m x) → before i out)
    (keepDone : ∀ i m out, done i m → (∀ x, bank i x → out x = m x) → done i out)
    (one : ∀ i : Fin R, ∀ m, shared m → before i m →
      ∃ r, execute P fuel (P.start (Fin.ofNat _ i.val)) m [] = some r ∧
        r.result = some (Fin.ofNat _ (i.val+1)) ∧ shared (after m r.events) ∧ done i (after m r.events) ∧
        ∀ x, ¬ bank i x → after m r.events x = m x)
    (m : Memory w) (hshared : shared m) (ready : ∀ i, before i m) :
    ∃ rs, runSegment P fuel (some 0) m (List.replicate R []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat _ R) ∧ rs.length = R ∧
      shared (after m (eventLog rs)) ∧ (∀ i, done i (after m (eventLog rs))) ∧
      ∀ x, (∀ i, ¬ bank i x) → after m (eventLog rs) x = m x := by
  have sweep (k len : ℕ) (room : k+len ≤ R) (mem : Memory w)
      (hs : shared mem) (rows : ∀ i : Fin R, (if i.val < k then done i mem else before i mem)) :
      ∃ rs, runSegment P fuel (some (Fin.ofNat _ k)) mem (List.replicate len []) = some rs ∧
        endState (some (Fin.ofNat _ k)) rs = some (Fin.ofNat _ (k+len)) ∧ rs.length = len ∧
        shared (after mem (eventLog rs)) ∧
        (∀ i : Fin R, if i.val < k+len then done i (after mem (eventLog rs)) else before i (after mem (eventLog rs))) ∧
        ∀ x, (∀ i, ¬ bank i x) → after mem (eventLog rs) x = mem x := by
    induction len generalizing k mem with
    | zero => exact ⟨[],rfl,rfl,rfl,hs,rows,fun _ _ => rfl⟩
    | succ len ih =>
      let i : Fin R := ⟨k,by omega⟩
      obtain ⟨r,exec,ret,shared',row,frame⟩ := one i mem hs (by simpa [i] using rows i)
      let post := after mem r.events
      have status (j : Fin R) : if j.val < k+1 then done j post else before j post := by
        by_cases eq : j = i
        · subst j; simpa [i,post] using row
        · have hv : j.val ≠ k := fun e => eq (Fin.ext e)
          have preserve (x) (hx : bank j x) : post x = mem x := frame x (apart eq x hx)
          by_cases lt : j.val < k
          · rw [ite_eq_left (by omega)]
            exact keepDone _ _ _ (by simpa only [ite_eq_left lt] using rows j) preserve
          · rw [ite_eq_right (by omega)]
            exact keepBefore _ _ _ (by simpa only [ite_eq_right lt] using rows j) preserve
      obtain ⟨tail,run,end',size,hs',rows',outside⟩ := ih (k+1) (by omega) post shared' status
      have replay : after mem (eventLog (r::tail)) = after post (eventLog tail) := by
        change List.foldl update mem (r.events ++ eventLog tail) = _
        rw [List.foldl_append]; rfl
      refine ⟨r::tail,?_,?_,by simp [size],replay ▸ hs',?_,?_⟩
      · rw [List.replicate_succ,runSegment,exec]
        simp only [ret,i,run,Option.map_some,post] at *
      · change endState r.result tail = _
        rw [ret,end',show k+1+len = k+(len+1) by omega]
      · intro j; rw [replay,show k+(len+1) = k+1+len by omega]; exact rows' j
      · intro x hx; exact (congrFun replay x).trans ((outside x hx).trans (frame x (hx i)))
  obtain ⟨rs,run,hend,hlen,hs,rows,frame⟩ := sweep 0 R (by omega) m hshared (by simpa using ready)
  exact ⟨rs,run,by simpa using hend,hlen,hs,fun i => by simpa using rows i,frame⟩

/-- Compose the calendar visits in their actual list order, retaining the
post-memory for all stages. -/
theorem walk {source : J → Memory w → List (Report w) → Prop}
    (js : List J) (inv : ℕ → Memory w → Prop) (start : ℕ) (m : Memory w) (hm : inv start m)
    (step : ∀ i : Fin js.length, ∀ m, inv (start+i.val) m →
      ∃ rs, source js[i.val] m rs ∧ inv (start+i.val+1) (after m (eventLog rs))) :
    ∃ rs, SourceWalk source js m rs ∧ inv (start+js.length) (after m (eventLog rs)) := by
  induction js generalizing m start with
  | nil => exact ⟨[],.done _,hm⟩
  | cons j js ih =>
    obtain ⟨head,hh,hn⟩ := step 0 m (by simpa using hm)
    obtain ⟨tail,ht,hf⟩ := ih (start+1) _ hn (fun i m h => by
      simpa only [List.getElem_cons_succ,Fin.val_succ,show start+(i.val+1) = start+1+i.val by omega] using
        step i.succ m (by simpa only [Fin.val_succ,show start+(i.val+1) = start+1+i.val by omega] using h))
    refine ⟨head++tail,.next hh ht,?_⟩
    rw [SourceWalk.after_append,List.length_cons,show start+(js.length+1) = start+1+js.length by omega]
    exact hf

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceProgress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local progress of the transposed AB scans

A bundle can be visited at a fixed count, interval or incidence ordinal
after any number of calls on other bundles. Its input fields and its own bank
suffice to continue the three stages from their verified prefixes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IndexedStarts

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SliceRAM SliceSchedule
open _root_.OAI.Computability.VPVNP.CompressorRecords.IndexedStarts (adj_vals)
open _root_.OAI.Computability.VPVNP.CompressorRecords.IndexedStarts (adj_space)
open _root_.OAI.Computability.VPVNP.CompressorRecords.IndexedStarts (pair_space)

variable {w : ℕ}

theorem Cleared.keep {B : Word w} {m n k : ℕ} {mem out : Memory w} (hk : k ≤ m+n)
    (h : Cleared B k mem) (eqn : ∀ x, BankAt B m n x → out x = mem x) : Cleared B k out := by
  intro i hi
  rw [eqn _ (by dsimp [BankAt,capacity]; omega)]
  exact h i hi

theorem Frames.keep {B : Word w} {old new : List ℕ} {k : ℕ} {mem out : Memory w}
    (hk : k ≤ old.length*new.length) (h : Frames B old new k mem)
    (eqn : ∀ x, BankAt B old.length new.length x → out x = mem x) : Frames B old new k out := by
  constructor
  · intro j hj; rw [eqn _ (by dsimp [BankAt,capacity]; omega)]; exact h.lengths j hj
  · intro j hj hl
    rw [eqn _ (by dsimp [BankAt,capacity]; omega),eqn _ (by dsimp [BankAt,capacity]; omega)]
    exact h.offsets j hj hl

variable {B : Word w} {old new : List ℕ} {input : Fin 4 → Word w}
variable (space : Space input B old.length new.length)
local notation "m₀" => old.length
local notation "n₀" => new.length

include space

theorem Dirs.keep {k : ℕ} {mem out : Memory w} (hk : k ≤ m₀*n₀) (h : Dirs B old new k mem)
    (eqn : ∀ x, BankAt B m₀ n₀ x → out x = mem x) : Dirs B old new k out := by
  obtain ⟨hn,hm,_,hc,hr,hc',hr'⟩ := adj_vals space
  let q := adj B m₀ n₀
  have fit := space.fits
  dsimp [capacity] at fit
  have ho : (oldBank q).Fits := by
    constructor <;> simp only [oldBank,q,AdjBank.stop,hn,hm,hc,hr] <;> omega
  have hh : (newBank q).Fits := by
    constructor <;> simp only [newBank,q,AdjBank.stop,hn,hm,hc',hr',Nat.mul_comm n₀ m₀] <;> omega
  constructor
  · apply AdjBank.represents_congr ho h.oldRows
    · intro v _
      change _ ≤ (adj B m₀ n₀ 0).val; rw [hn]; exact adjPrefix_old_le _ hk
    · intro x hx; simp only [q,oldBank,AdjBank.Inside,AdjBank.stop,hn,hm,hc,hr] at hx
      exact eqn _ (by dsimp [BankAt,capacity]; omega)
  · apply AdjBank.represents_congr hh h.newRows
    · intro v _
      change _ ≤ (adj B m₀ n₀ 1).val; rw [hm]; exact adjPrefix_new_le _ hk
    · intro x hx; simp only [q,newBank,AdjBank.Inside,AdjBank.stop,hn,hm,hc',hr',Nat.mul_comm n₀ m₀] at hx
      exact eqn _ (by dsimp [BankAt,capacity]; omega)

theorem Dirs.zero {mem : Memory w} (h : Cleared B (m₀+n₀) mem) : Dirs B old new 0 mem := by
  obtain ⟨hn,hm,_,hc,_,hc',_⟩ := adj_vals space
  have hf := space.fits
  dsimp [capacity] at hf
  constructor
  · intro v hv
    change v.val < (adj B m₀ n₀ 1).val at hv
    rw [hm] at hv
    have addr : ((oldBank (adj B m₀ n₀)).count v).val = B.val+v.val := by
      change (B.val+v.val) % (2^w) = _
      exact Nat.mod_eq_of_lt (by omega)
    simp [rowRepresents,adjPrefix,addr]; exact ⟨h v.val (by omega), fun i => Fin.elim0 i⟩
  · intro v hv
    change v.val < (adj B m₀ n₀ 0).val at hv
    rw [hn] at hv
    have addr : ((newBank (adj B m₀ n₀)).count v).val = B.val+(m₀+v.val) := by
      rw [newBank,AdjBank.count,Fin.val_add,hc',Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
    simp [rowRepresents,adjPrefix,addr]; exact ⟨h (m₀+v.val) (by omega), fun i => Fin.elim0 i⟩

omit space

private theorem single_exec {C : Type*} {P : BurstRAM.Program w C} {f : ℕ} {s : Word w}
    {mem : Memory w} {r : Report w}
    (h : runSegment P f (some s) mem (List.replicate 1 []) = some [r]) :
    execute P f (P.start s) mem [] = some r := by
  cases he : execute P f (P.start s) mem [] <;> simp [runSegment,he] at h
  exact congrArg some h

private theorem single (rs : List (Report w)) (h : rs.length = 1) : ∃ r, rs = [r] := by
  cases rs with
  | nil => simp at h
  | cons r rs => exact ⟨r,by simp [List.eq_nil_iff_length_eq_zero.mpr (by simpa using h)]⟩

include space

theorem clear_one (k : Fin (m₀+n₀)) (mem : Memory w) (h : Cleared B k.val mem) :
    let idx := Fin.ofNat (2^w) k.val
    let M := (template clearOps 0).instantiate w (fun _ => B)
    ∃ r, execute M.program 8 (M.program.start idx) mem [] = some r ∧ r.result = some (idx+1) ∧
      Cleared B (k.val+1) (after mem r.events) ∧
      ∀ x, ¬ BankAt B m₀ n₀ x → after mem r.events x = mem x := by
  intro idx M
  have hf := space.fits
  dsimp [capacity] at hf
  have hi := k.isLt
  have hv : idx.val = k.val := Nat.mod_eq_of_lt (by omega)
  have ha : (B+idx).val = B.val+k.val := by rw [Fin.val_add,hv,Nat.mod_eq_of_lt (by omega)]
  refine ⟨clearReport B idx,clearVisit_native _ _ _,rfl,?_,?_⟩
  · intro j hj
    change writeMemory mem (B+idx) 0 (B.val+j) = 0
    by_cases he : j = k.val
    · simp [writeMemory,ha,he]
    · simpa [writeMemory,ha,he] using h j (by omega)
  · intro x hx
    change writeMemory mem (B+idx) 0 x = mem x
    exact ite_eq_right (fun e => hx (by rw [e,ha]; dsimp [BankAt,capacity]; omega))

theorem frame_one (k : Fin (m₀*n₀)) (mem : Memory w) (hs : old.sum < 2^w) (ht : new.sum < 2^w)
    (reads : Inputs (pair input B m₀ n₀) old new mem) (clear : Cleared B (m₀+n₀) mem)
    (h : Frames B old new k.val mem) :
    let idx := Fin.ofNat (2^w) k.val
    let M := IndexedPair.table.instantiate w (pair input B m₀ n₀)
    ∃ r, execute M.program 38 (M.program.start idx) mem [] = some r ∧ r.result = some (Fin.ofNat _ (k.val+1)) ∧
      (Cleared B (m₀+n₀) (after mem r.events) ∧ Frames B old new (k.val+1) (after mem r.events)) ∧
      ∀ x, ¬ BankAt B m₀ n₀ x → after mem r.events x = mem x := by
  intro idx M
  let p := pair input B m₀ n₀
  have hf := space.fits
  dsimp [capacity] at hf
  have hp : (p 5).val = B.val+m₀+n₀ := Nat.mod_eq_of_lt (by omega)
  have ready : FramesAt p old new mem mem k.val := by
    exact ⟨reads,fun j hj => hp ▸ h.lengths j hj,fun j hj hl => hp ▸ h.offsets j hj hl,fun _ _ => rfl⟩
  obtain ⟨rs,run,post,ret,len,_,_⟩ := frameSegment_run (pair_space space) hs ht ready 1 k.isLt
  obtain ⟨r,rfl⟩ := single rs len
  simp only [eventLog,List.flatMap_singleton] at post
  change FramesAt p old new mem (after mem r.events) (k.val+1) at post
  refine ⟨r,single_exec run,ret,⟨?_,?_⟩,?_⟩
  · intro j hj; rw [post.outside _ (Or.inl (by rw [hp]; omega))]; exact clear j hj
  · exact ⟨fun j hj => hp ▸ post.lengths j hj,fun j hj hl => hp ▸ post.offsets j hj hl⟩
  · intro x hx
    apply post.outside
    dsimp [BankAt,capacity] at hx
    rw [hp]; have := k.isLt; omega

theorem refs_one (k : Fin (m₀*n₀)) (mem : Memory w) (frames : Frames B old new (m₀*n₀) mem)
    (dirs : Dirs B old new k.val mem) :
    let idx := Fin.ofNat (2^w) k.val
    let M := adjTemplate.instantiate w (adj B m₀ n₀)
    ∃ r, execute M.program 36 (M.program.start idx) mem [] = some r ∧ r.result = some (Fin.ofNat _ (k.val+1)) ∧
      (Frames B old new (m₀*n₀) (after mem r.events) ∧ Dirs B old new (k.val+1) (after mem r.events)) ∧
      ∀ x, ¬ BankAt B m₀ n₀ x → after mem r.events x = mem x := by
  intro idx M
  let q := adj B m₀ n₀
  let len := fun j => (sliceAt old new j).length
  obtain ⟨hn,hm,hf,hc,hr,hc',hr'⟩ := adj_vals space
  have sq : AdjRegions q := adj_space space
  have ready : AdjAt q len mem mem k.val := by
    refine ⟨?_,?_,fun _ _ _ => rfl⟩
    · simpa only [q,hn] using dirs.oldRows
    · simpa only [q,hn] using dirs.newRows
  have lengths (j : ℕ) (hj : j < (q 1).val*(q 0).val) : (mem ((q 2).val+3*j+2)).val = len j := by
    simpa only [q,hf] using frames.lengths j (by simpa only [q,hm,hn] using hj)
  obtain ⟨rs,run,post,ret,size,_,_⟩ := adjSegment_run sq lengths ready 1 (by simpa only [q,hm,hn] using Nat.succ_le_of_lt k.isLt)
  obtain ⟨r,rfl⟩ := single rs size
  simp only [eventLog,List.flatMap_singleton] at post
  change AdjAt q len mem (after mem r.events) (k.val+1) at post
  have same (x : ℕ) (lo : B.val+m₀+n₀ ≤ x) (up : x < B.val+m₀+n₀+3*(m₀*n₀)) :
      after mem r.events x = mem x := post.frame_eq sq (by simpa only [q,hf] using lo)
        (by simpa only [q,hm,hn,hf] using up)
  refine ⟨r,single_exec run,ret,⟨?_,?_⟩,?_⟩
  · constructor
    · intro j hj; rw [same _ (by omega) (by omega)]; exact frames.lengths j hj
    · intro j hj hl; rw [same _ (by omega) (by omega),same _ (by omega) (by omega)]; exact frames.offsets j hj hl
  · exact ⟨by simpa only [q,hn] using post.oldRows,by simpa only [q,hn] using post.newRows⟩
  · intro x hx
    dsimp [BankAt,capacity] at hx
    apply post.outside <;>
      simp only [oldBank,newBank,q,AdjBank.Inside,AdjBank.stop,hn,hm,hc,hr,hc',hr',Nat.mul_comm n₀ m₀] <;> omega

end CompressorRecords.IndexedStarts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceVisits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native whole-bundle segments of the AB calendar -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM BlockPlanner
open ShrinkABSliceTable IndexedStarts SliceRAM

variable {w m n rows first : ℕ}

private theorem stage_flat (I : Inputs) (j : Stage m n) :
    stage I j = flat j.pass.table I (j.affineParams I) j.localIdx := by cases j <;> rfl

variable (I : Inputs) (pub : Fin 5 → Word w) (state : Word w) (ref : Memory w)
variable {t p : Fin 5 → Word w} (L : Layout t p rows m n first) (D : Describes I pub state ref t p rows first)

open scoped Fin.CommRing

include L D

private theorem local_data (j : Stage m n) (i : Fin rows) (mem : Memory w) :
    (fun x : Fin j.pass.params =>
      FlatRows.value (fun _ => false) (evaluated pub state ref (j.affineParams I) j.localIdx)
        (i.val : Word w) mem x.castSucc) = j.data t p i first := by
  cases j with
  | clear v => exact clear_operands I pub state ref D _ _ _ _ _
  | pair v => exact pair_operands I pub state ref D L _ _ _
  | refs v => exact refs_operands I pub state ref D L _ _ _

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe (local_val)

/-- Lifting one local instruction-table execution to the calendar's global
bundle cursor preserves its entire memory effect. -/
theorem one (j : Stage m n) (i : Fin rows) (mem : Memory w) (cap : ℕ) (hcap : 95 ≤ cap) (r : Report w)
    (run : let M := j.pass.table.instantiate w (j.data t p i first)
      execute M.program j.fuel (M.program.start (j.localIdx : Word w)) mem [] = some r)
    (ret : r.result.isSome) :
    let v := stage I j
    let P := (v.worker.table.instantiate w (fun a => (v.params a).eval pub state ref)).program
    ∃ s, execute P cap (P.start (i.val : Word w)) mem [] = some s ∧
      s.result = some (Fin.ofNat _ (i.val+1)) ∧ after mem s.events = after mem r.events := by
  rw [stage_flat]
  let a := evaluated pub state ref (j.affineParams I) j.localIdx
  let row : Word w := i.val
  let t' := FlatRows.events (fun _ => false) a row mem
  let flatProg := ((FlatRows.compile j.pass.table (fun _ => false)).instantiate w a).program
  let s' : Report w := ⟨t'++r.events, some (row+1)⟩
  change ∃ s, execute flatProg cap (flatProg.start row) mem [] = some s ∧ _ ∧ _
  have ld := local_data I pub state ref L D j i mem
  have result := FlatRows.execute_flat j.pass.table (fun _ => false) a row mem [] j.fuel
  dsimp only at result
  rw [ld,local_val pub state ref (j.affineParams I) j.localIdx row mem,run,Option.map_some] at result
  have hs : r.result.map (fun _ => row+1) = some (row+1) := by
    cases hr : r.result <;> simp [hr] at ret ⊢
  rw [hs] at result
  have hlim : j.fuel+(3+7*(j.pass.params+1)) ≤ cap := by
    cases j <;> dsimp [Stage.fuel,Stage.pass] <;> omega
  have hdone := execute_extend result (cap-(j.fuel+(3+7*(j.pass.params+1))))
  rw [Nat.add_sub_of_le hlim] at hdone
  refine ⟨s',hdone,?_,?_⟩
  · apply congrArg some
    change (i.val : Word w)+1 = ((i.val+1 : ℕ) : Word w)
    push_cast; rfl
  · have hm := (FlatRows.events_cost (fun _ => false) a row mem).2.2.1
    change List.foldl update mem (t'++r.events) = _
    rw [List.foldl_append,show List.foldl update mem t' = mem from hm]; rfl

omit D

/-- Distinct bundle ordinals have disjoint output banks, including when the
fixed shape has zero occupied fields. -/
theorem banks_disjoint {i j : Fin rows} (h : i ≠ j) (x : ℕ)
    (hx : BankAt (bank (w := w) first m n i.val) m n x) :
    ¬ BankAt (bank (w := w) first m n j.val) m n x := by
  intro hy
  have hn : i.val ≠ j.val := fun eqn => h (Fin.ext eqn)
  simp only [BankAt,bank_val L i,bank_val L j] at hx hy
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · have h := Nat.mul_le_mul_right (capacity m n) hlt
    rw [Nat.succ_mul] at h; omega
  · have h := Nat.mul_le_mul_right (capacity m n) hlt
    rw [Nat.succ_mul] at h; omega

include D

/-- Every whole-level visit threads actual native reports through the banks
and preserves the shared inputs. -/
theorem phase_run (j : Stage m n) (cap : ℕ) (hcap : 95 ≤ cap)
    (shared : Memory w → Prop) (before done : Fin rows → Memory w → Prop)
    (keepShared : ∀ i : Fin rows, ∀ mem out, shared mem →
      (∀ x, ¬ BankAt (bank (w := w) first m n i.val) m n x → out x = mem x) → shared out)
    (keepB : ∀ i mem out, before i mem →
      (∀ x, BankAt (bank (w := w) first m n i.val) m n x → out x = mem x) → before i out)
    (keepD : ∀ i mem out, done i mem →
      (∀ x, BankAt (bank (w := w) first m n i.val) m n x → out x = mem x) → done i out)
    (localStep : ∀ i : Fin rows, ∀ mem, shared mem → before i mem →
      let M := j.pass.table.instantiate w (j.data t p i first)
      ∃ r, execute M.program j.fuel (M.program.start (j.localIdx : Word w)) mem [] = some r ∧
        r.result.isSome ∧ done i (after mem r.events) ∧
        ∀ x, ¬ BankAt (bank (w := w) first m n i.val) m n x → after mem r.events x = mem x)
    (mem : Memory w) (hs : shared mem) (hb : ∀ i, before i mem) :
    ∃ rs, Source I pub state ref rows cap j mem rs ∧ shared (after mem (eventLog rs)) ∧
      ∀ i, done i (after mem (eventLog rs)) := by
  let v := stage I j
  let P := (v.worker.table.instantiate w (fun a => (v.params a).eval pub state ref)).program
  have worker (i : Fin rows) (st : Memory w) (h₁ : shared st) (h₂ : before i st) :
      ∃ r, execute P cap (P.start (Fin.ofNat _ i.val)) st [] = some r ∧
        r.result = some (Fin.ofNat _ (i.val+1)) ∧ shared (after st r.events) ∧ done i (after st r.events) ∧
        ∀ x, ¬ BankAt (bank (w := w) first m n i.val) m n x → after st r.events x = st x := by
    obtain ⟨r,run,ret,hd,frame⟩ := localStep i st h₁ h₂
    obtain ⟨s,hr,hc,hm⟩ := one I pub state ref L D j i st cap hcap r run ret
    exact ⟨s,hr,hc,hm ▸ keepShared i st _ h₁ frame,hm ▸ hd,hm ▸ frame⟩
  obtain ⟨rs,run,_,_,hs',hd,_⟩ := FlatRows.scan P cap rows shared (fun i => BankAt (bank first m n i.val) m n)
    (banks_disjoint L) before done keepB keepD worker mem hs hb
  exact ⟨rs,run,hs',hd⟩

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological realization of the fixed AB slice calendar

Every visit scans all bundles. The old and new ranks are fixed by the visit,
so each call computes its addresses from the current bundle ordinal. After
the count, interval and incidence visits, each bundle has its exact interval
frames and both compact endpoint lists in the common memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM Compression Compression.PackingData PrimedStackRAM ShrinkSliceArrays
open ShrinkABSliceTable IndexedStarts

variable {w m n rows first : ℕ}

private theorem fin_walk {J : Type*} {source : J → Memory w → List (Report w) → Prop} {k : ℕ}
    (label : Fin k → J) (inv : ℕ → Memory w → Prop) (mem : Memory w) (start : inv 0 mem)
    (step : ∀ j : Fin k, ∀ mem, inv j.val mem →
      ∃ rs, source (label j) mem rs ∧ inv (j.val+1) (after mem (eventLog rs))) :
    ∃ rs, SourceWalk source ((List.finRange k).map label) mem rs ∧ inv k (after mem (eventLog rs)) := by
  let js := (List.finRange k).map label
  have len : js.length = k := by simp [js]
  have hstep (i : Fin js.length) (st : Memory w) (h : inv (0+i.val) st) :
      ∃ rs, source js[i.val] st rs ∧ inv (0+i.val+1) (after st (eventLog rs)) := by
    let j := i.cast len
    have he : js[i.val] = label j := by simp [js,j]; rfl
    rw [he,Nat.zero_add]
    exact step j st (by change inv i.val st; simpa only [Nat.zero_add] using h)
  simpa only [len,Nat.zero_add] using FlatRows.walk js inv 0 mem start hstep

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceTable (before)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceTable (inputs)

variable (I : Inputs) (pub : Fin 5 → Word w) (state : Word w) (ref : Memory w)
variable {t p : Fin 5 → Word w} (L : Layout t p rows m n first) (D : Describes I pub state ref t p rows first)

include L D

/-- Exact worker runs for all field ordinals in the fixed catalog. The bank
and frame addresses are the same as the native row-major descriptor builder. -/
theorem run (old new : Fin rows → List ℕ) (om : ∀ i, (old i).length = m) (nm : ∀ i, (new i).length = n)
    (hs : ∀ i, (old i).sum < 2^w) (ht : ∀ i, (new i).sum < 2^w)
    (start : Memory w)
    (reads : ∀ i : Fin rows, SliceSchedule.Inputs (IndexedStarts.pair (columns t p i.val) (bank first m n i.val) m n)
      (old i) (new i) start)
    (cap : ℕ) (hcap : 95 ≤ cap) :
    ∃ rs, SourceWalk (Source I pub state ref rows cap) (phases m n) start rs ∧
      (∀ i : Fin rows, IndexedStarts.Stored (bank first m n i.val) (old i) (new i) (after start (eventLog rs))) ∧
      ∀ x, x < first ∨ first+rows*capacity m n ≤ x → after start (eventLog rs) x = start x := by
  let B (i : Fin rows) := bank (w := w) first m n i.val
  let src := Source (m := m) (n := n) I pub state ref rows cap
  let Shared (mem : Memory w) := ∀ x, x < first ∨ first+rows*capacity m n ≤ x → mem x = start x
  have shared : Shared start := fun _ _ => rfl
  have sp (i : Fin rows) : Space (columns t p i.val) (B i) (old i).length (new i).length :=
    by simpa only [om i,nm i] using ShrinkABSliceTable.space L i
  have retain (i : Fin rows) (mem out : Memory w) (h : Shared mem)
      (outside : ∀ x, ¬ BankAt (B i) m n x → out x = mem x) : Shared out := by
    intro x hx
    have hv := bank_val L i
    change (B i).val = _ at hv
    have hi := Nat.mul_le_mul_right (capacity m n) i.isLt
    rw [Nat.succ_mul] at hi
    exact (outside x (by dsimp only [BankAt]; omega)).trans (h x hx)
  have inp (i : Fin rows) (mem : Memory w) (h : Shared mem) :
      SliceSchedule.Inputs (IndexedStarts.pair (columns t p i.val) (B i) (old i).length (new i).length)
        (old i) (new i) mem := by
    rw [om i,nm i]
    have eqn (c : Fin 4) (j : ℕ) (hj : j < (if c.val < 2 then m else n)) :
        mem (((columns t p i.val) c).val+j) = start (((columns t p i.val) c).val+j) :=
      h _ (Or.inl (by have := before L i c; omega))
    constructor <;> intro j hj
    · exact (congrArg Fin.val (eqn 0 j (om i ▸ hj))).trans ((reads i).oldStart _ hj)
    · exact (congrArg Fin.val (eqn 1 j (om i ▸ hj))).trans ((reads i).oldWidth _ hj)
    · exact (congrArg Fin.val (eqn 2 j (nm i ▸ hj))).trans ((reads i).newStart _ hj)
    · exact (congrArg Fin.val (eqn 3 j (nm i ▸ hj))).trans ((reads i).newWidth _ hj)
  let C (k : ℕ) (i : Fin rows) (mem : Memory w) := Cleared (B i) k mem
  let F (k : ℕ) (i : Fin rows) (mem : Memory w) := Frames (B i) (old i) (new i) k mem
  let R (k : ℕ) (i : Fin rows) (mem : Memory w) := Dirs (B i) (old i) (new i) k mem
  let State (pred : Fin rows → Memory w → Prop) (mem : Memory w) := Shared mem ∧ ∀ i, pred i mem
  have ck {k} (hk : k ≤ m+n) (i : Fin rows) (mem out : Memory w) (h : C k i mem)
      (eqn : ∀ x, BankAt (B i) m n x → out x = mem x) : C k i out := h.keep hk eqn
  have fk {k} (hk : k ≤ m*n) (i : Fin rows) (mem out : Memory w) (h : F k i mem)
      (eqn : ∀ x, BankAt (B i) m n x → out x = mem x) : F k i out :=
    h.keep (om i ▸ nm i ▸ hk) (om i ▸ nm i ▸ eqn)
  have rk {k} (hk : k ≤ m*n) (i : Fin rows) (mem out : Memory w) (h : R k i mem)
      (eqn : ∀ x, BankAt (B i) m n x → out x = mem x) : R k i out :=
    h.keep (sp i) (om i ▸ nm i ▸ hk) (om i ▸ nm i ▸ eqn)
  have clearStep (j : Fin (m+n)) (mem : Memory w) (cur : State (C j.val) mem) :
      ∃ rs, src (.clear j) mem rs ∧ State (C (j.val+1)) (after mem (eventLog rs)) := by
    apply phase_run I pub state ref L D (.clear j) cap hcap Shared (C j.val) (C (j.val+1)) retain
      (ck j.isLt.le) (ck j.isLt) _ mem cur.1 cur.2
    intro i st _ prev
    let k : Fin ((old i).length+(new i).length) := ⟨j.val,by rw [om i,nm i]; exact j.isLt⟩
    obtain ⟨r,hr,he,hd,hframe⟩ := clear_one (sp i) k st prev
    exact ⟨r,hr,he ▸ rfl,hd,by simpa only [om i,nm i] using hframe⟩
  obtain ⟨clears,cr,cleared⟩ := fin_walk (Stage.clear (m := m) (n := n)) (fun k => State (C k)) start
    ⟨shared,fun _ _ hj => by omega⟩ clearStep
  let firstMem := after start (eventLog clears)
  let CF (k : ℕ) (i : Fin rows) (mem : Memory w) := C (m+n) i mem ∧ F k i mem
  have keepCF {k} (hk : k ≤ m*n) (i : Fin rows) (mem out : Memory w) (h : CF k i mem)
      (eqn : ∀ x, BankAt (B i) m n x → out x = mem x) : CF k i out :=
    ⟨ck le_rfl i _ _ h.1 eqn,fk hk i _ _ h.2 eqn⟩
  have pairStep (j : Fin (m*n)) (mem : Memory w) (cur : State (CF j.val) mem) :
      ∃ rs, src (.pair j) mem rs ∧ State (CF (j.val+1)) (after mem (eventLog rs)) := by
    apply phase_run I pub state ref L D (.pair j) cap hcap Shared (CF j.val) (CF (j.val+1)) retain
      (keepCF j.isLt.le) (keepCF j.isLt) _ mem cur.1 cur.2
    intro i st sh prev
    let k : Fin ((old i).length*(new i).length) := ⟨j.val,by rw [om i,nm i]; exact j.isLt⟩
    obtain ⟨r,hr,he,hd,hframe⟩ := frame_one (sp i) k st (hs i) (ht i) (inp i st sh)
      (om i ▸ nm i ▸ prev.1) prev.2
    dsimp only [k] at hr hd he
    rw [om i,nm i] at hr hframe
    exact ⟨r,hr,he ▸ rfl,⟨by simpa only [om i,nm i] using hd.1,hd.2⟩,hframe⟩
  obtain ⟨pairs,pr,framed⟩ := fin_walk (Stage.pair (m := m) (n := n)) (fun k => State (CF k)) firstMem
    ⟨cleared.1,fun i => ⟨cleared.2 i,fun _ hj => by omega,fun _ hj _ => by omega⟩⟩ pairStep
  let secondMem := after firstMem (eventLog pairs)
  let FR (k : ℕ) (i : Fin rows) (mem : Memory w) := F (m*n) i mem ∧ R k i mem
  have keepFR {k} (hk : k ≤ m*n) (i : Fin rows) (mem out : Memory w) (h : FR k i mem)
      (eqn : ∀ x, BankAt (B i) m n x → out x = mem x) : FR k i out :=
    ⟨fk le_rfl i _ _ h.1 eqn,rk hk i _ _ h.2 eqn⟩
  have refStep (j : Fin (m*n)) (mem : Memory w) (cur : State (FR j.val) mem) :
      ∃ rs, src (.refs j) mem rs ∧ State (FR (j.val+1)) (after mem (eventLog rs)) := by
    apply phase_run I pub state ref L D (.refs j) cap hcap Shared (FR j.val) (FR (j.val+1)) retain
      (keepFR j.isLt.le) (keepFR j.isLt) _ mem cur.1 cur.2
    intro i st _ prev
    let k : Fin ((old i).length*(new i).length) := ⟨j.val,by rw [om i,nm i]; exact j.isLt⟩
    obtain ⟨r,hr,he,hd,hframe⟩ := refs_one (sp i) k st (om i ▸ nm i ▸ prev.1) prev.2
    dsimp only [k] at hr hd he
    rw [om i,nm i] at hr hframe
    exact ⟨r,hr,he ▸ rfl,⟨by simpa only [om i,nm i] using hd.1,hd.2⟩,hframe⟩
  obtain ⟨refs,rr,final⟩ := fin_walk (Stage.refs (m := m) (n := n)) (fun k => State (FR k)) secondMem
    ⟨framed.1,fun i => ⟨(framed.2 i).2,Dirs.zero (sp i) (om i ▸ nm i ▸ (framed.2 i).1)⟩⟩ refStep
  have firstTwo := cr.append pr
  have second : after start (eventLog (clears++pairs)) = secondMem := SourceWalk.after_append ..
  have all := firstTwo.append (second ▸ rr)
  have replay : after start (eventLog ((clears++pairs)++refs)) = after secondMem (eventLog refs) := by
    rw [SourceWalk.after_append,second]
  refine ⟨(clears++pairs)++refs,all,?_,replay ▸ final.1⟩
  rw [replay]
  intro i
  obtain ⟨frames,dirs⟩ := final.2 i
  rw [← om i,← nm i] at frames dirs
  exact ⟨frames.lengths,frames.offsets,dirs.oldRows,dirs.newRows⟩

omit L D

section Graph

variable {V H Tag Lane : Type} {d c nv : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup Lane]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype Lane]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq Lane]
variable (P : PackingData V H Tag Lane d c) (site : Site V Tag Lane ≃ Fin nv)
variable (width : Arc V H Tag Lane d c → ℕ) (dd : P.ThickNumbering) (cd : P.BundleNumbering)
local notation "ns" => 2^c*d/4
local notation "nt" => pieceCount d c
local notation "ord" => BundleLists.portIndex site (d := d)

/-- The native whole-level calendar on the width-and-start columns of the
selected shrinking branch. Each resulting endpoint directory and frame
is interpreted directly in the final memory of the actual calendar. -/
theorem graph_run (hc : 2 ≤ c) (hd : 0 < d) (t u p : Fin 5 → Word w) (initial : Memory w)
    (stored : DemandWidths.Stored P site width dd cd t u p initial)
    (layout : Layout t p (nv*d) ns nt first)
    (heads : Describes I pub state ref t p (nv*d) first)
    (fit : ∀ b, P.bundleWidth width b < 2^w) (cap : ℕ) (hcap : 95 ≤ cap) :
    ∃ rs, SourceWalk (Source I pub state ref (nv*d) cap) (phases ns nt) initial rs ∧
      (∀ b, IndexedStarts.Stored (bank first ns nt (ord b).val) (thickWidths P dd width b)
        (abWidths P cd width b) (after initial (eventLog rs))) ∧
      ∀ x, x < first ∨ first+(nv*d)*capacity ns nt ≤ x → after initial (eventLog rs) x = initial x := by
  let old := fun i => thickWidths P dd width ((ord).symm i)
  let new := fun i => abWidths P cd width ((ord).symm i)
  have hs (i) : (old i).sum < 2^w := (thickWidths_sum P dd width _).symm ▸ fit _
  have ht (i) : (new i).sum < 2^w := by
    dsimp only [new]
    rw [abWidths,orderedWidths,List.sum_ofFn,
      (cd _).symm.sum_comp (fun z : P.MotifFiber _ => P.abWidth cd width z.1),P.sum_abWidth hc hd cd width _]
    exact fit _
  obtain ⟨rs,walk,rows,outside⟩ := run I pub state ref layout heads old new (fun _ => List.length_ofFn)
    (fun _ => List.length_ofFn) hs ht initial (inputs P site width dd cd t u p initial stored layout) cap hcap
  exact ⟨rs,walk,fun b => by simpa only [old,new,Equiv.symm_apply_apply] using rows (ord b),outside⟩

end Graph

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockABSliceRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# AB interval scans in the block's physical address space

The level planner reads the same prefix and AB heads that the demand builder
writes. Its four input columns lie below the demand head. An AB interval bank
placed after that head needs only its own rectangular capacity, and every
thick bundle sum fits under the word bound already used to build the prefixes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockSlices

open BurstRAM Compression Compression.PackingData PhaseRecipe
open ShrinkBlockInputs
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (T : IncidenceDirectory w) (start : ℕ)

local notation "Z" => ShrinkInput.plan X start
local notation "t" => ShrinkInput.thickBank X T start
local notation "u" => ShrinkInput.cdBank X T start
local notation "p" => ShrinkInput.piecesBank X T start
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)
local notation "sites" => Shrink.packedIndex (a := a i) (g := g) X.baseIndex

variable {F : DescriptorSpace.Shape} {origin abArena : Expr} {pub : Fin 5 → Word w}
variable {state : Word w} {ref : Memory w}

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan (eval_bundles)

/-- Evaluation of the fixed block's eight AB operands in the real directory. -/
theorem ab_describes {first : ℕ} (level : ShrinkBundlePlan.Reads X F i.val origin pub state ref start T)
    (rankFit : (Z).stop < 2^w) (arena : abArena.eval pub state ref = (first : Word w)) :
    ShrinkABSliceRecipe.Describes (abInputs i origin abArena) pub state ref t p (Z).B first := by
  have thick := ShrinkBundlePlan.prefix_bank X level false rankFit
  have pieces := ShrinkBundlePlan.ab_bank X level rankFit
  exact ⟨eval_bundles X level,arena,congrFun thick 3,congrFun thick 2,congrFun thick 1,
    congrFun pieces 4,congrFun pieces 3,congrFun pieces 1⟩

/-- A bundle sum uses at most the sorted thick row count, which is at most
the CD rectangle capacity already charged to the prefix scan. -/
theorem ab_widthFit (fit : nt*X.maxWireWidth < 2^w) :
    ∀ b, X.packingData.bundleWidth X.packingWidth b < 2^w := by
  have hsmall : ns ≤ nt := by
    change 2^(Shrink.colors (a i))*2^(a i)/4 ≤ pieceCount (2^(a i)) (Shrink.colors (a i))
    unfold pieceCount; omega
  intro b
  exact ((X.packingData.bundleWidth_le (State.two_le_packingColors _) X.packingWidth
    (fun e => X.width_le_maxWireWidth _) b).trans (Nat.mul_le_mul_right X.maxWireWidth hsmall)).trans_lt fit

set_option maxHeartbeats 900000 in
/-- Execute the actual AB part of the online block calendar in the current
shrinking state. The post-memory has the exact compact lists and interval
records of every assigned bundle and preserves both outside intervals. -/
theorem ab_run {first stride : ℕ} (initial : Memory w)
    (stored : DemandWidths.Stored X.packingData sites X.packingWidth X.shrinkOrder X.shrinkNumber t u p initial)
    (level : ShrinkBundlePlan.Reads X F i.val origin pub state ref start T)
    (arena : abArena.eval pub state ref = (first : Word w))
    (termRoom : ShrinkInput.termEnd X start stride < 2^w) (fresh : ShrinkInput.stop X start ≤ first)
    (room : first+(Z).B*IndexedStarts.capacity ns nt < 2^w) (widthRoom : nt*X.maxWireWidth < 2^w)
    (cap : ℕ) (hcap : 95 ≤ cap) :
    ∃ rs, SourceWalk (ShrinkABSliceRecipe.Source (abInputs i origin abArena) pub state ref (Z).B cap)
      (ShrinkABSliceRecipe.phases ns nt) initial rs ∧
      (∀ b, IndexedStarts.Stored (ShrinkABSliceTable.bank first ns nt (BundleLists.portIndex sites b).val)
        (ShrinkSliceArrays.thickWidths X.packingData X.shrinkOrder X.packingWidth b)
        (ShrinkSliceArrays.abWidths X.packingData X.shrinkNumber X.packingWidth b) (after initial (eventLog rs))) ∧
      ∀ x, x < first ∨ first+(Z).B*IndexedStarts.capacity ns nt ≤ x → after initial (eventLog rs) x = initial x := by
  have rankFit : (Z).stop < 2^w := by
    change ShrinkInput.widthBase X start < _
    change ShrinkInput.stop X start + _ + _ < _ at termRoom
    change ShrinkInput.widthBase X start + _ + _ + _ + _ < _ at termRoom
    omega
  exact ShrinkABSliceRecipe.graph_run (abInputs i origin abArena) pub state ref X.packingData sites X.packingWidth
    X.shrinkOrder X.shrinkNumber (State.two_le_packingColors _) (Nat.two_pow_pos _) t u p initial stored
    (ab_layout i X T start termRoom fresh room) (ab_describes i X T start level rankFit arena)
    (ab_widthFit i X widthRoom) cap hcap

end CompressorRecords.BlockSlices

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete surviving width and slice tables of one shrinking step

The dense CD order is the assigned bundle followed by the relative-key rank.
Every role of every chosen CD term runs once. The next slot directory can
read all surviving widths from the same final external memory by absolute
arc number and subdivision.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData
open ShrinkSliceArrays Allocation SliceSchedule MotifBlocks MotifGrid MotifConversion
open MotifDemandPadding ShrinkMotif

variable {w d c n N J nL : ℕ} {V H Tag L : Type}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (site : Site V Tag L ≃ Fin n)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

local notation "M" => (n*d)*pieceCount d c

variable (T : Allocation w ((n*d)*pieceCount d c) (Slots.oldBaseArcCount N J d c * nL))
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable {K : Type*} [_root_.Field K] {factor : ℝ}
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (old : Arc V H Tag L d c → ℕ)
variable (choice : ∀ m : P.Motif, P.ShrinkChoice cd old F m)

private theorem term_val (fit : T.Fits) (i : Fin M) :
    (Fin.ofNat (2^w) (T.termStart i)).val = T.termStart i := (T.row_vals fit (i,0)).1

/-- A surviving-row write preserves every admitted term in the dense directory. -/
theorem keep_terms (fit : T.Fits) (i : Id M) (m out : Memory w)
    (ht : Terms P cd site T F old choice m) (frame : ∀ x, (T.row i).Outside x → out x = m x) :
    Terms P cd site T F old choice out := by
  intro j
  let base := Fin.ofNat (2^w) (T.termStart j)
  have hv : base.val = T.termStart j := term_val T fit j
  have keep (x : ℕ) (hx : x < base.val+10) : out x = m x := frame x (T.termOutside fit i j _ (hv ▸ hx))
  obtain ⟨g,u,v⟩ := ht j
  exact ⟨(keep base.val (by omega)) ▸ g,(keep (base.val+1) (by omega)) ▸ u,
    fun k => (keep (base.val+2+k.val) (by have := k.isLt; omega)) ▸ v k⟩

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceHeads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing the physical ports of a shrinking supply row

One fixed worker takes a dense motif-and-role cursor. It reads the absolute
old arc identifier, the fixed subdivision count and the stored layout bit,
then writes the seven operands of the supply, split and interval passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.Heads

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkSliceArrays
open Allocation Compression

variable {w n A : ℕ}

/-- The dense directory produced by the physical classified-port scatter
supplies the absolute index column required by the head worker. -/
theorem directory_input {V : Type} {a g N : ℕ}
    (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (ord : V ≃ Fin N)
    (cd : (orderedDyadicPacking G ord).BundleNumbering) (base : Word w) (m : Memory w)
    (h : MotifAbsolute.Directory G ord cd base m) :
    let P := orderedDyadicPacking G ord
    let sites := Shrink.packedIndex (a := a) (g := g) ord
    let ids := ShrinkSliceSweep.absolute P cd sites ord (bitWordFinEquiv (Shrink.J a)) (bitWordFinEquiv g)
    ∀ i, (m (base.val+i.val)).val = (ids i).val := h

end CompressorRecords.ShrinkSliceSweep.Heads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval tables of an admitted shrinking branch

The surviving sweep reads the physical term rows emitted by the fused term
verifier in precisely its dense bundle order. The source bits and rounded
pieces needed for AB slicing come from the other columns of that same
post-memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM Compression MotifGrid MotifBlocks MotifConversion ShrinkMotif
open scoped Classical

variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "M" => ((Fintype.card X.Base*(2^(Shrink.J a)*2^g))*2^a)*PackingData.pieceCount (2^a) (Shrink.colors a)

/-- Extra calls between term selection and slicing may update the chosen-layout
cell and scores. Equality at the ten term words suffices for the width sweep. -/
theorem terms_after (term : Word w) (stride widthBase : ℕ) (subdiv : Fin 4 → ℕ)
    (s : X.ShrinkSelection F) (prior next : Memory w)
    (ht : Terms X.packingData X.shrinkNumber sites (selectedAllocation F X s term stride widthBase subdiv)
      F X.packingWidth s prior)
    (frame : ∀ i : Fin M, ∀ j < 10, let base := Fin.ofNat (2^w) (term.val+i.val*stride)
      next (base.val+j) = prior (base.val+j)) :
    Terms X.packingData X.shrinkNumber sites (selectedAllocation F X s term stride widthBase subdiv)
      F X.packingWidth s next := by
  intro i
  obtain ⟨grid,rep,payload⟩ := ht i
  let b := Fin.ofNat (2^w) (term.val+i.val*stride)
  have read (j : ℕ) (h : j < 10) : next (b.val+j) = prior (b.val+j) := frame i j h
  exact ⟨(read 0 (by decide)) ▸ grid,(read 1 (by decide)) ▸ rep,
    fun j => (show next (b.val+2+j.val) = prior (b.val+2+j.val) by
      simpa only [Nat.add_assoc] using read (2+j.val) (by have := j.isLt; omega)) ▸ payload j⟩

set_option maxHeartbeats 900000 in
/-- Physical input to the width-sweep header's absolute-ID read in the same
dyadic state and dense order as the fused verifier. -/
theorem directory_for_selected (term abs : Word w) (stride widthBase : ℕ) (subdiv : Fin 4 → ℕ)
    (s : X.ShrinkSelection F) (mem : Memory w)
    (directory : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber abs mem) :
    let T := selectedAllocation F X s term stride widthBase subdiv
    ∀ i : Fin M, (mem (abs.val+i.val)).val = (T.absolute i).val :=
  Heads.directory_input X.slots X.baseIndex X.shrinkNumber abs mem directory

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkOutputBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Constructing the next shrinking incidence directory from selected term rows

The width sweep reads the ten words written for each admitted motif. Its
absolute split rows feed the ordered-slot passes in the same memory. All
old directories below the new width rectangle and all interval records
of the sweep survive the slot construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotOwners SlotLevel ShrinkSlots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkSliceSweep

variable {a b g w : ℕ} {k : Type*} [_root_.Field k] {factor δ : ℝ}
variable (X : State a (packingLaneBits a g))
variable (F : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection F)
variable (term : Word w) (stride role retained : ℕ)

local notation "sitesOrd" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "T" => splitBank (b := b) X F sel term stride role retained
local notation "side" => selectedLayout X F sel
local notation "sizeAt" => selected X.packingData X.shrinkNumber sitesOrd T F X.packingWidth sel

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.instDecidableEqBase_p0
/-- Every selected physical supply width is bounded by the same quantity
fixed before the verifier chooses the terms. -/
theorem supply_fit (hw : FitsWords (b := b) X F term stride role retained) (i : Allocation.Id (motifCount X)) :
    sizeAt i < 2^w := by
  let m := (ShrinkMotifOrder.stateNumber X).symm i.1
  have bound := X.packingData.shrinkTerm_bounds (State.two_le_packingColors _) (Nat.two_pow_pos _)
    X.shrinkNumber X.packingWidth (fun _ => X.width_le_maxWireWidth _) F m (sel m)
  exact (bound.2 (side,i.2)).2.trans_lt hw.supply

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputRetained
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the selected preimages below the output workspace

Each packed site's child ordinal is strictly below the common capacity
of a preimage row. Preserving memory through the end of the contiguous
count and row tables therefore preserves the full preimage directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression BurstRAM
open scoped Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (term stride : Word w)

theorem preimages_retained {layout : Bool} {before after : Memory w}
    (h : ShrinkPreimages.Directory X layout (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) before)
    (frame : ∀ j < SelectedFinish.stop X term stride, after j = before j) :
    ShrinkPreimages.Directory X layout (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) after := by
  have length (v : Shrink.Packed X.Base a g) : (ShrinkPreimages.children X layout v).length = ShrinkPreimages.capacity a := by
    change Fintype.card {x : Shrink.Old X.Base a g // v = X.packingData.placement layout x} = _
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => eq_comm))).trans
      (X.packingData.card_placement (by omega) layout v)
  have hcount : (SelectedFinish.counts X term stride).val ≤ SelectedFinish.countStart X term stride := Nat.mod_le ..
  have hrow : (SelectedFinish.rows X term stride).val ≤ SelectedFinish.rowStart X term stride := Nat.mod_le ..
  constructor
  · intro v
    have idx : (Shrink.packedIndex X.baseIndex v).val < ShrinkPreimages.newCount X := (Shrink.packedIndex X.baseIndex v).isLt
    rw [frame]; exact h.count v
    unfold SelectedFinish.stop SelectedFinish.rowStart; omega
  · intro v j
    have hj := j.isLt.trans_le (length v).le
    have hi := Nat.mul_le_mul_right (ShrinkPreimages.capacity a) (Shrink.packedIndex X.baseIndex v).isLt
    rw [Nat.succ_mul] at hi
    change _ ≤ ShrinkPreimages.newCount X * ShrinkPreimages.capacity a at hi
    rw [← ShrinkPreimages.oldCount_eq X] at hi
    rw [frame]; exact h.child v j
    unfold SelectedFinish.stop; omega

end CompressorRecords.ShrinkOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingCells
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cells written for each subdivision of a surviving wire

Every piece writes its own width, offset, interval frame and references. The
source width and source directory header are shared across all pieces. These
repeated writes agree, even when the source width is zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingCells

open BurstRAM SliceSchedule Compression

variable {w b q j k : ℕ} {r : Row w}

theorem value_fit (hb : b < 2^w) (hq : q < 2^w) (hj : j < q) (f : Fin 13) :
    value b q j f < 2^w := by
  have hwidth := Finset.single_le_sum (f := splitWidth b q) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ (⟨j,hj⟩ : Fin q))
  rw [sum_splitWidth b q (Nat.zero_lt_of_lt hj)] at hwidth
  have hpiece : b/q + (if j < b%q then 1 else 0) ≤ b := by
    by_cases h : j < b%q <;> simpa [splitWidth, h] using hwidth
  have hstart : j*(b/q) + min j (b%q) ≤ b := by
    have := Nat.mul_le_mul_right (b/q) hj.le
    have := Nat.div_add_mod b q
    omega
  fin_cases f <;> dsimp [value] <;> first | omega | split <;> omega

theorem address_fit (space : Workspace r.total r.dst r.bank 1 r.count.val)
    (hj : j < r.count.val) (f : Fin 13) : address r j f < 2^w := by
  have := r.total.isLt
  have := space.newFit
  have := space.fits
  simp only [stop, frameHead, one_mul] at this
  fin_cases f <;> dsimp [address, frameHead] <;> omega

theorem inside (hj : j < r.count.val) (f : Fin 13) : ¬ r.Outside (address r j f) := by
  fin_cases f <;> dsimp [address, Row.Outside, frameHead, stop] <;> omega

set_option maxHeartbeats 2500000 in
/-- Disjoint header columns and endpoint arrays determine the field number
uniquely. The three interleaved frame columns differ modulo three. -/
private theorem same_field (space : Workspace r.total r.dst r.bank 1 r.count.val)
    (apart : r.total.val < r.dst.val ∨ r.dst.val+r.count.val ≤ r.total.val)
    (hj : j < r.count.val) (hk : k < r.count.val) {f g : Fin 13}
    (e : address r j f = address r k g) : f = g := by
  have ht := space.oldApart
  have hd := space.newApart
  simp only [stop, frameHead, one_mul] at ht hd
  fin_cases f <;> fin_cases g <;> first
    | rfl
    | dsimp [address, frameHead] at e
      omega

theorem address_injective (space : Workspace r.total r.dst r.bank 1 r.count.val)
    (apart : r.total.val < r.dst.val ∨ r.dst.val+r.count.val ≤ r.total.val)
    (hj : j < r.count.val) : Function.Injective (address r j) := by
  intro f g e
  exact same_field space apart hj hj e

/-- Two writes in the same row can only collide within the same column.
For a piece-specific column the address then determines the piece, and for a
shared header column the value depends only on the row. -/
theorem same_value (space : Workspace r.total r.dst r.bank 1 r.count.val)
    (apart : r.total.val < r.dst.val ∨ r.dst.val+r.count.val ≤ r.total.val)
    (hj : j < r.count.val) (hk : k < r.count.val) {f g : Fin 13}
    (e : address r j f = address r k g) :
    value b r.count.val j f = value b r.count.val k g := by
  have he := same_field space apart hj hk e
  subst g
  fin_cases f <;> dsimp [address, value] at e ⊢ <;> first
    | rfl
    | rw [show j = k by omega]

end CompressorRecords.ShrinkSliceSweep.SurvivingCells

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingImage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closed form for the descriptor of a surviving wire

A source field of width `b` meets every target subdivision in the entire
target. Its live reference list is the initial segment of length `min b q`.
Each live target has exactly one reference, its own index.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM SliceRAM SliceSchedule ShrinkSliceArrays Compression

variable {w : ℕ}

private theorem start_eq (b q j : ℕ) (hj : j ≤ q) :
    ((List.ofFn (splitWidth b q)).take j).sum = j*(b/q)+min j (b%q) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : j < q := hj
    have hi : j < (List.ofFn (splitWidth b q)).length := by simpa
    rw [List.sum_take_succ _ _ hi,ih hlt.le,List.getElem_ofFn,Nat.succ_mul]
    simp only [splitWidth]
    split <;> omega

private theorem live_iff (b q : ℕ) (j : Fin q) :
    splitWidth b q j ≠ 0 ↔ j.val < min b q := by
  by_cases hb : b < q
  · simp [splitWidth,Nat.div_eq_of_lt hb,Nat.mod_eq_of_lt hb,Nat.min_eq_left hb.le]
  · have hpos : 0 < b/q := Nat.div_pos_iff.mpr ⟨Nat.zero_lt_of_lt j.isLt,by omega⟩
    simp [splitWidth,Nat.min_eq_right (by omega : q ≤ b),j.isLt]
    split <;> omega

private theorem frame_live {b q j : ℕ} (hj : j < q) :
    frameLength b q j ≠ 0 ↔ j < min b q := by
  rw [frameLength,surviving_sliceAt b q (Nat.zero_lt_of_lt hj) ⟨j,hj⟩]
  exact live_iff b q ⟨j,hj⟩

private theorem sourcePrefix (b q t : ℕ) (ht : t ≤ q) :
    adjPrefix w (frameLength b q) (· / q) 0 t =
      (List.range (min b t)).map (Fin.ofNat (2^w)) := by
  induction t with
  | zero => simp [adjPrefix]
  | succ t ih =>
    have hlt : t < q := ht
    have live : frameLength b q t ≠ 0 ∧ t / q = 0 ↔ t < b := by
      rw [frame_live hlt,Nat.div_eq_of_lt hlt]; omega
    rw [adjPrefix_succ,ih hlt.le,if_congr live rfl rfl]
    by_cases hl : t < b
    · rw [Nat.min_eq_right hl.le,Nat.min_eq_right hl,List.range_succ,List.map_append]
      simp [hl]
    · have hb : b ≤ t := by omega
      simp [hl,Nat.min_eq_left hb,Nat.min_eq_left (Nat.le_succ_of_le hb)]

private theorem targetPrefix (b q v t : ℕ) (ht : t ≤ q) :
    adjPrefix w (frameLength b q) (· % q) v t =
      if v < min b t then [Fin.ofNat (2^w) v] else [] := by
  induction t with
  | zero => simp [adjPrefix]
  | succ t ih =>
    have hlt : t < q := ht
    rw [adjPrefix_succ,ih hlt.le,Nat.mod_eq_of_lt hlt]
    by_cases hv : t = v
    · subst v
      have next : ¬ t < min b t := by omega
      simp only [next,ite_false, if_false,List.nil_append,frame_live hlt,and_true]
      apply if_congr _ rfl rfl
      omega
    · simp only [hv,and_false,ite_false, if_false,List.append_nil]
      apply if_congr _ rfl rfl
      omega

/-- The closed-form numerical fields are a complete stored interval schedule,
including the incidence ordering required by the endpoint readers. -/
theorem SurvivingWords.image {r : Row w} {b : ℕ} {mem : Memory w} (h : SurvivingWords r b mem)
    (positive : 0 < r.count.val) (fits : stop r.bank.val 1 r.count.val < 2^w) : Image r b mem := by
  let q := r.count.val
  let B := r.bank.val
  let a := frameHead B 1 q
  let ws := List.ofFn (splitWidth b q)
  have nq : ws.length = q := List.length_ofFn
  have bound : a+5*q < 2^w := by simpa only [stop,one_mul,a,B,q] using fits
  have ha : a = B+4+2*q := by simp [a,frameHead]
  have sub (j : ℕ) (hj : j < q) := surviving_sliceAt b q positive ⟨j,hj⟩
  refine ⟨h.total,h.widths,mem,mem,?_,fun _ _ _ => rfl⟩
  change Stored r.bank [b] ws mem mem
  constructor
  · intro i hi
    simp only [List.length_singleton] at hi ⊢
    have hz : i = 0 := by omega
    subst i
    simpa [nq] using h.oldStart
  · intro j hj
    rw [nq] at hj
    simpa [nq,start_eq b q j hj.le,ws] using h.newStarts ⟨j,hj⟩
  · intro j hj
    simp only [List.length_singleton,nq,one_mul] at hj ⊢
    rw [sub j hj]
    exact (h.frames ⟨j,hj⟩).2.2
  · intro j hj _
    simp only [List.length_singleton,nq,one_mul] at hj ⊢
    rw [sub j hj,start_eq b q j hj.le]
    exact ⟨(h.frames ⟨j,hj⟩).1,(h.frames ⟨j,hj⟩).2.1⟩
  · simp only [List.length_singleton,nq,one_mul]
    let bank := oldBank (adjacencyData r.bank 1 q)
    change bank.Represents mem (frameLength b q) (· / q) q
    intro v hv
    have size : bank.size.val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2^w)
    have hz : v.val = 0 := by have := Fin.lt_def.mp hv; omega
    have count : (bank.count v).val = B+2 := by
      change ((B+2) % 2^w + v.val) % 2^w = _
      rw [hz,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
    have row : (bank.row v).val = a+3*q := by
      have hr : bank.refHead.val = a+3*q := by
        change (a+3*(1*q)) % 2^w = _
        rw [one_mul,Nat.mod_eq_of_lt (by omega)]
      simp [AdjBank.row,Fin.val_add,Fin.val_mul,hz,hr,Nat.mod_eq_of_lt (by omega : a+3*q < 2^w)]
    rw [hz,sourcePrefix b q q le_rfl]
    constructor
    · rw [count,List.length_map,List.length_range]
      exact h.oldCount
    · intro i
      have hi : i.val < min b q := by simpa only [List.length_map,List.length_range] using i.isLt
      rw [row,List.getElem_map,List.getElem_range]
      apply Fin.ext
      exact (h.oldRefs ⟨i.val,by omega⟩).trans (Nat.mod_eq_of_lt (by omega)).symm
  · simp only [List.length_singleton,nq,one_mul]
    let bank := newBank (adjacencyData r.bank 1 q)
    change bank.Represents mem (frameLength b q) (· % q) q
    intro v hv
    have size : bank.size.val = q := Nat.mod_eq_of_lt (by omega : q < 2^w)
    have cap : bank.cap.val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2^w)
    have hlt : v.val < q := size ▸ Fin.lt_def.mp hv
    have count : (bank.count v).val = B+3+v.val := by
      change ((B+2+1) % 2^w + v.val) % 2^w = _
      rw [Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega)]
    have row : (bank.row v).val = a+4*q+v.val := by
      have hr : bank.refHead.val = a+4*q := by
        change (a+4*(1*q)) % 2^w = _
        rw [one_mul,Nat.mod_eq_of_lt (by omega)]
      rw [AdjBank.row,Fin.val_add,Fin.val_mul,cap,hr,Nat.mul_one,Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
    rw [targetPrefix b q v.val q le_rfl]
    have hc := h.newCounts ⟨v.val,hlt⟩
    by_cases hlive : v.val < min b q
    · rw [ite_eq_left hlive] at hc ⊢
      constructor
      · rw [count]; exact hc
      · intro i
        have hz : i.val = 0 := by have hi : i.val < 1 := i.isLt; omega
        simp only [row,hz,Nat.add_zero,List.getElem_cons_zero]
        apply Fin.ext
        exact (h.newRefs ⟨v.val,hlt⟩).trans (Nat.mod_eq_of_lt v.isLt).symm
    · rw [ite_eq_right hlive] at hc ⊢
      exact ⟨count ▸ hc,fun i => Fin.elim0 i⟩
  · exact fun _ _ => rfl

namespace SurvivingCells

/-- Reading the thirteen worker cells at every target yields the physical
interval table. One target suffices to read the source's shared cells. -/
theorem words_of_fields {r : Row w} {b : ℕ} {mem : Memory w}
    (h : ∀ j : Fin r.count.val, ∀ f, (mem (address r j.val f)).val = value b r.count.val j.val f)
    (hq : 0 < r.count.val) : SurvivingWords r b mem := by
  let first : Fin r.count.val := ⟨0,hq⟩
  have piece (j : Fin r.count.val) : b/r.count.val + (if j.val < b%r.count.val then 1 else 0) =
      splitWidth b r.count.val j := by
    unfold splitWidth
    split <;> simp [*]
  constructor
  · exact h first 0
  · intro j
    exact (h j 1).trans (piece j)
  · exact h first 6
  · intro j
    exact h j 7
  · intro j
    exact ⟨h j 8,h j 9,(h j 10).trans (piece j)⟩
  · exact h first 4
  · intro j
    exact h j 5
  · intro j
    exact h j 11
  · intro j
    exact h j 12

end SurvivingCells

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scans of surviving wire subdivisions

Each role has a rectangular pass indexed by the dense motif and the subdivision.
A call writes the cells of one subdivision, including shared fields of its row.
Shared cells receive the same value on every write. The terminal memory therefore
contains every slice of every motif, even for widths smaller than the number of
subdivisions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingPass

open BurstRAM Allocation

variable {w : ℕ} {C : Type*}

private theorem fill {N : ℕ} (P : Program w C) (fuel : ℕ) (site : Report w → Prop)
    (address value : Fin N → Fin 13 → ℕ) (ready : Memory w → Prop)
    (consistent : ∀ i j f g, address i f = address j g → value i f = value j g)
    (keep : ∀ i m out, ready m → (∀ x, (∀ f, x ≠ address i f) → out x = m x) → ready out)
    (one : ∀ (i : Fin N) m, ready m → ∃ es,
      let r : Report w := ⟨es,some (Fin.ofNat _ (i.val+1))⟩
      execute P fuel (P.start (Fin.ofNat _ i.val)) m [] = some r ∧ site r ∧
      (∀ f, (after m es (address i f)).val = value i f) ∧
      ∀ x, (∀ f, x ≠ address i f) → after m es x = m x)
    (initial : Memory w) (start : ready initial) (k : ℕ) (hk : k ≤ N) :
    ∃ rs, Segment P fuel k site initial rs ∧ ready (after initial (eventLog rs)) ∧
      (∀ (i : Fin N), i.val < k → ∀ f, (after initial (eventLog rs) (address i f)).val = value i f) ∧
      ∀ x, (∀ (i : Fin N), i.val < k → ∀ f, x ≠ address i f) → after initial (eventLog rs) x = initial x := by
  classical
  induction k with
  | zero => exact ⟨[],⟨rfl,rfl,rfl,by simp,by simp⟩,start,by simp,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨rs,run,input,previous,unchanged⟩ := ih (by omega)
    let i : Fin N := ⟨k,hk⟩
    let m := after initial (eventLog rs)
    obtain ⟨es,exec,legal,fields,frame⟩ := one i m input
    let r : Report w := ⟨es,some (Fin.ofNat _ (k+1))⟩
    have hm : after initial (eventLog (rs++[r])) = after m es := by
      simp only [eventLog,List.flatMap_append,List.flatMap_singleton,after,List.foldl_append,m,r]
    refine ⟨rs++[r],⟨?_,?_,by simp [run.length],?_,?_⟩,hm ▸ keep i m _ input frame,?_,?_⟩
    · rw [List.replicate_succ',PrimedSchedule.runSegment_append,run.executed]
      simp only [Option.bind_some,run.cursor,runSegment,Option.map_some]
      change (match execute P fuel (P.start (Fin.ofNat _ k)) m [] with
        | none => none | some a => some [a]).map (rs ++ ·) = some (rs ++ [r])
      rw [exec]; rfl
    · rw [endState_append]; rfl
    · intro j hj
      by_cases h : j < rs.length
      · rw [List.getElem_append_left h]; exact run.advance j h
      · rw [List.getElem_append_right (by omega)]
        have e : j = k := by simp only [List.length_append,List.length_singleton,run.length] at hj; rw [run.length] at h; omega
        subst j; simp [run.length,r]
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact run.sites _ hs
      · exact (List.mem_singleton.mp hs) ▸ legal
    · intro j hj f
      rw [hm]
      by_cases hit : ∃ g, address j f = address i g
      · obtain ⟨g,he⟩ := hit
        rw [he,fields,consistent j i f g he]
      · have hji : j ≠ i := fun he => hit ⟨f,he ▸ rfl⟩
        have hlt : j.val < k := by have hv : j.val ≠ k := fun e => hji (Fin.ext e); omega
        rw [frame _ (fun g he => hit ⟨g,he⟩)]
        exact previous j hlt f
    · intro x hx
      rw [hm,frame x (hx i (Nat.lt_succ_self _))]
      exact unchanged x (fun j hj => hx j (by omega))

variable {n A : ℕ}

variable {E : Fin 4 → Type*}

variable {T : Allocation w n A} {width : Id n → ℕ} {P : ∀ t, Program w (E t)}
variable {fuel : Fin 4 → ℕ} {site : Fin 4 → Report w → Prop} {ts : List (Fin 4)}
variable {m out : Memory w} {batches : List (List (Report w))}

theorem Roles.replay (h : Roles T width P fuel site ts m out batches) : after m (eventLog batches.flatten) = out := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.flatten_cons,eventLog,List.flatMap_append,after,List.foldl_append] at ih ⊢
    exact ih

theorem Roles.frame (h : Roles T width P fuel site ts m out batches) {x : ℕ}
    (outside : ∀ t ∈ ts, ∀ i, (T.row (i,t)).Outside x) : out x = m x := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    exact (ih fun _ ht => outside _ (List.mem_cons_of_mem _ ht)).trans (head.frame x (outside _ List.mem_cons_self))

theorem Roles.lengths (h : Roles T width P fuel site ts m out batches) :
    batches.map List.length = ts.map (fun t => n*T.subdiv t) := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp only [List.map_cons,head.length,ih]

theorem Roles.sites (h : Roles T width P fuel site ts m out batches) {r : Report w}
    (hr : r ∈ batches.flatten) : ∃ t ∈ ts, site t r := by
  induction h with
  | nil => simp at hr
  | @cons t ts m out rs tail head _ ih =>
    rcases List.mem_append.mp (show r ∈ rs ++ tail.flatten from hr) with hh | ht
    · exact ⟨t,List.mem_cons_self,head.sites r hh⟩
    · obtain ⟨v,hv,hsite⟩ := ih ht
      exact ⟨v,List.mem_cons_of_mem t hv,hsite⟩

theorem Roles.calls (h : Roles T width P fuel site (List.finRange 4) m out batches) :
    batches.flatten.length = n*T.stride := by
  rw [List.length_flatten,h.lengths,← List.ofFn_eq_map,List.sum_ofFn,Allocation.stride,Finset.mul_sum]

/-- The four role stages leave the complete endpoint tables of every motif
simultaneously readable. Their per-role traces have exactly `n * subdiv t` calls. -/
theorem four (fit : T.Fits) (ready : Memory w → Prop)
    (worker : ∀ t mem, ready mem → ∃ rs, RoleRun T width t (P t) (fuel t) (site t) mem rs ∧
      ready (after mem (eventLog rs))) (initial : Memory w) (input : ready initial) :
    ∃ out batches, Roles T width P fuel site (List.finRange 4) initial out batches ∧
      ready out ∧ (∀ i, Image (T.row i) (width i) out) ∧
      (∀ x, (∀ i, (T.row i).Outside x) → out x = initial x) ∧
      batches.map List.length = List.ofFn (fun t => n*T.subdiv t) := by
  have scan (ts : List (Fin 4)) (nd : ts.Nodup) (m : Memory w) (hm : ready m) :
      ∃ out batches, Roles T width P fuel site ts m out batches ∧ ready out ∧
        ∀ t ∈ ts, ∀ i, Image (T.row (i,t)) (width (i,t)) out := by
    induction ts generalizing m with
    | nil => exact ⟨m,[],.nil m,hm,by simp⟩
    | cons t ts ih =>
      obtain ⟨rs,head,next⟩ := worker t m hm
      obtain ⟨missing,unique⟩ := List.nodup_cons.mp nd
      obtain ⟨out,tail,run,last,rows⟩ := ih unique _ next
      refine ⟨out,rs::tail,.cons head run,last,fun s hs i => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · apply (head.images i).keep
        intro x hx
        apply run.frame
        intro v hv j
        apply T.separate fit (i := (i,s)) (j := (j,v)) _ x hx
        intro eqn
        have eqRole : s = v := congrArg Prod.snd eqn
        exact missing (eqRole.symm ▸ hv)
      · exact rows s hs i
  obtain ⟨out,bs,done,hr,rows⟩ := scan (List.finRange 4) (List.nodup_finRange _) initial input
  exact ⟨out,bs,done,hr,fun i => rows i.2 (List.mem_finRange i.2) i.1,
    fun x hx => done.frame (fun t _ i => hx (i,t)),by simpa only [List.ofFn_eq_map] using done.lengths⟩

/-- Run all subdivisions of a single role. Equal-address writes agree, whether
shared by two subdivisions or made at the last unfilled position. -/
theorem role {Q : Program w C} {cap : ℕ} {ok : Report w → Prop}
    (fit : T.Fits) (ready : Memory w → Prop) (t : Fin 4)
    (keep : ∀ i m out, ready m → (∀ x, (T.row i).Outside x → out x = m x) → ready out)
    (worker : One T width ready t Q cap ok) (initial : Memory w) (input : ready initial) :
    ∃ rs, RoleRun T width t Q cap ok initial rs ∧ ready (after initial (eventLog rs)) := by
  let pieces := T.subdiv t
  let decode : Fin (n*pieces) ≃ Fin n × Fin pieces := finProdFinEquiv.symm
  let row (k : Fin (n*pieces)) := ((decode k).1,t)
  let piece (k : Fin (n*pieces)) := (decode k).2.val
  let addr k := SurvivingCells.address (T.row (row k)) (piece k)
  let val k := SurvivingCells.value (width (row k)) pieces (piece k)
  have count (i : Fin n) : (T.row (i,t)).count.val = pieces := (T.row_vals fit (i,t)).2.2.2.2
  have bound (k : Fin (n*pieces)) : piece k < (T.row (row k)).count.val := by
    rw [show (T.row (row k)).count.val = pieces from count _]; exact (decode k).2.isLt
  have inside (k : Fin (n*pieces)) (f : Fin 13) : ¬ (T.row (row k)).Outside (addr k f) :=
    SurvivingCells.inside (bound k) f
  have consistent (i j : Fin (n*pieces)) (f g : Fin 13) (e : addr i f = addr j g) : val i f = val j g := by
    by_cases same : row i = row j
    · change SurvivingCells.address (T.row (row i)) (piece i) f = SurvivingCells.address (T.row (row j)) (piece j) g at e
      change SurvivingCells.value (width (row i)) pieces (piece i) f = SurvivingCells.value (width (row j)) pieces (piece j) g
      rw [same] at e ⊢
      rw [← count (decode j).1]
      exact SurvivingCells.same_value (T.space fit (row j)) (T.apart fit (row j)) (same ▸ bound i) (bound j) e
    · have outside := T.separate fit same (addr i f) (inside i f)
      exact False.elim (inside j g (e ▸ outside))
  have retain (k : Fin (n*pieces)) (m out : Memory w) (hm : ready m)
      (frame : ∀ x, (∀ f, x ≠ addr k f) → out x = m x) : ready out :=
    keep (row k) m out hm (fun x hx => frame x (fun f he => inside k f (he ▸ hx)))
  have calls (k : Fin (n*pieces)) (m : Memory w) (hm : ready m) := worker (decode k).1 (decode k).2 m hm
  have ordinal (k : Fin (n*pieces)) : (decode k).1.val*T.subdiv t+(decode k).2.val = k.val := by
    have e := congrArg Fin.val (finProdFinEquiv.apply_symm_apply k)
    change (decode k).2.val+pieces*(decode k).1.val = k.val at e
    change (decode k).1.val*pieces+(decode k).2.val = k.val
    rw [← e]; ac_rfl
  obtain ⟨rs,run,next,fields,frame⟩ := fill Q cap ok addr val ready consistent retain
    (fun k m hm => by simpa only [ordinal k] using calls k m hm) initial input (n*pieces) le_rfl
  refine ⟨rs,⟨run,?_,?_⟩,next⟩
  · intro i
    have positive : 0 < (T.row (i,t)).count.val := (count i).symm ▸ fit.positive t
    apply SurvivingWords.image _ positive (T.space fit (i,t)).fits
    apply SurvivingCells.words_of_fields _ positive
    intro j f
    let part : Fin pieces := ⟨j.val,(count i) ▸ j.isLt⟩
    let k := decode.symm (i,part)
    have he : (after initial (eventLog rs) (SurvivingCells.address (T.row (i,t)) j.val f)).val =
        SurvivingCells.value (width (i,t)) pieces j.val f := by
      simpa only [addr,val,row,piece,k,Equiv.apply_symm_apply,part] using fields k k.isLt f
    exact he.trans (congrArg (fun q => SurvivingCells.value (width (i,t)) q j.val f) (count i).symm)
  · intro x outside
    exact frame x (fun k _ f he => inside k f (he ▸ outside (decode k).1))

/-- Execute all four rectangular passes in role order. The frames of earlier
roles and the read-only directory survive, and every resulting interval image
has the chosen width. -/
theorem full (fit : T.Fits) (ready : Memory w → Prop)
    (keep : ∀ i m out, ready m → (∀ x, (T.row i).Outside x → out x = m x) → ready out)
    (workers : ∀ t, One T width ready t (P t) (fuel t) (site t))
    (initial : Memory w) (input : ready initial) :
    ∃ out batches, Roles T width P fuel site (List.finRange 4) initial out batches ∧
      ready out ∧ (∀ i, Image (T.row i) (width i) out) ∧
      (∀ x, (∀ i, (T.row i).Outside x) → out x = initial x) ∧
      batches.map List.length = List.ofFn (fun t => n*T.subdiv t) :=
  four fit ready (fun t m hm => role fit ready t keep (workers t) m hm) initial input

end CompressorRecords.ShrinkSliceSweep.SurvivingPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading a surviving width from its admitted term

The selected layout chooses one of two groups of four payload cells. The width
of its role is that cell plus one selector field per repetition, computed from
the repetition header of the same dense motif row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM Compression Compression.PackingData ShrinkSliceArrays
open MotifBlocks MotifGrid MotifConversion ShrinkMotif

variable {w d c n N J nL : ℕ} {V H Tag L : Type}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (site : Site V Tag L ≃ Fin n)
local notation "M" => (n*d)*pieceCount d c
variable (T : Allocation w ((n*d)*pieceCount d c) (Slots.oldBaseArcCount N J d c*nL))
variable {K : Type*} [_root_.Field K] {factor : ℝ}
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (old : Arc V H Tag L d c → ℕ) (choice : ∀ m : P.Motif, P.ShrinkChoice cd old F m)

/-- Reading the repetition and payload as naturals gives the selected role's
width, including all selector bits. -/
theorem selected_width_readback (fit : T.Fits) (selectors : T.selectors.val = F.selectorBits)
    {mem : Memory w} (terms : Terms P cd site T F old choice mem) (i : Fin M) (t : Fin 4) :
    (mem (T.termStart i+1)).val*T.selectors.val +
      (mem (T.termStart i+2+T.layout.toNat*4+t.val)).val = selected P cd site T F old choice (i,t) := by
  let motif := (ShrinkMotifOrder.number P cd site).symm i
  let j := supplyRoles.symm (T.layout,t)
  obtain ⟨_,rep,payload⟩ := terms i
  have base : (Fin.ofNat (2^w) (T.termStart i)).val = T.termStart i := (T.row_vals fit (i,t)).1
  have hj := payload j
  rw [base] at rep hj
  rw [supplyRoles_index, ← Nat.add_assoc] at hj
  change (mem (T.termStart i+2+T.layout.toNat*4+t.val)).val =
    (choice motif).val (supplyRoles (supplyRoles.symm (T.layout,t))) at hj
  rw [Equiv.apply_symm_apply] at hj
  rw [rep,selectors,hj,Nat.add_comm]
  rfl

/-- The machine's word multiply and add agree with the exact selected width
whenever that output fits in a word. -/
theorem selected_width_word (fit : T.Fits) (selectors : T.selectors.val = F.selectorBits)
    {mem : Memory w} (terms : Terms P cd site T F old choice mem) (i : Fin M) (t : Fin 4)
    (bound : selected P cd site T F old choice (i,t) < 2^w) :
    (mem (T.termStart i+1)*T.selectors + mem (T.termStart i+2+T.layout.toNat*4+t.val)).val =
      selected P cd site T F old choice (i,t) := by
  rw [Fin.val_add,Fin.val_mul,Nat.mod_add_mod,
    selected_width_readback P cd site T F old choice fit selectors terms i t,Nat.mod_eq_of_lt bound]

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingArithmetic
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer readback of the surviving subdivision instruction table

The native masks are division by the same word, yielding zero or one.
They compute both minima needed by a balanced subdivision, even when
the selected supply width is zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM BurstRAM.PrivateRAM SliceSchedule
open scoped Fin.CommRing

variable {w : ℕ}

private theorem div_cast {x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    BinaryOp.div.eval (wd (w := w) x) (wd y) = wd (x/y) := by
  simp only [BinaryOp.eval,wd,Fin.val_natCast,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]; rfl

private theorem remainder_cast {x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    BinaryOp.mod.eval (wd (w := w) x) (wd y) = wd (x%y) := by
  simp only [BinaryOp.eval,wd,Fin.val_natCast,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]; rfl

private theorem flag_cast {x : ℕ} (hx : x < 2^w) :
    BinaryOp.div.eval (wd (w := w) x) (wd x) = if x=0 then 0 else 1 := by
  rw [div_cast hx hx]
  split_ifs with h
  · subst x; rfl
  · rw [Nat.div_self (Nat.pos_of_ne_zero h)]; rfl

private theorem piece_pos {b q j : ℕ} (hj : j < q) :
    0 < b/q+(if j < b%q then 1 else 0) ↔ j < min b q := by
  by_cases small : b < q
  · simp only [Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,min_eq_left small.le,Nat.zero_add]
    split_ifs <;> omega
  · have h := Nat.div_pos (Nat.le_of_not_gt small) (Nat.zero_lt_of_lt hj)
    rw [min_eq_right (Nat.le_of_not_gt small)]; omega

theorem values_exact (r : Row w) (b j : ℕ) (hb : b < 2^w) (hj : j < r.count.val) :
    let d := Data.mk (wd j) r.count (wd b) r.total r.dst
    ∀ f, d.values f = wd (SurvivingCells.value b r.count.val j f) := by
  dsimp only
  let q := r.count.val
  let a := b/q
  let rem := b%q
  let u := if j < rem then 1 else 0
  let k := if b < q then 0 else 1
  let d := Data.mk (wd j) r.count (wd b) r.total r.dst
  have qfit : q < 2^w := r.count.isLt
  have qpos : 0 < q := Nat.zero_lt_of_lt hj
  have eqQ : r.count = wd q := (Fin.natCast_eq_mk ..).symm
  have small : rem < 2^w := (Nat.mod_lt b qpos).trans qfit
  have fitA : a < 2^w := (Nat.div_le_self ..).trans_lt hb
  have d₁ : BinaryOp.div.eval (wd b) r.count = wd a := eqQ ▸ div_cast hb qfit
  have d₂ : BinaryOp.mod.eval (wd b) r.count = wd rem := eqQ ▸ remainder_cast hb qfit
  have add : wd (w := w) j + 1 = wd (j+1) := by simp [wd]
  have quot : BinaryOp.div.eval (wd rem) (wd (w := w) j+1) = wd (rem/(j+1)) := by
    rw [add]; exact div_cast small (Nat.succ_le_of_lt hj |>.trans_lt qfit)
  have mask : BinaryOp.div.eval (wd (w := w) (rem/(j+1))) (wd (rem/(j+1))) = wd u := by
    rw [flag_cast ((Nat.div_le_self ..).trans_lt small)]
    by_cases h : j < rem
    · have hpos := Nat.div_pos (Nat.succ_le_of_lt h) (Nat.succ_pos j)
      simp [u,h,hpos.ne',wd]
    · have hz := Nat.div_eq_of_lt (show rem < j+1 by omega)
      simp [u,h,hz,wd]
  have maskA : BinaryOp.div.eval (wd (w := w) a) (wd a) = wd k := by
    rw [flag_cast fitA]
    by_cases h : b < q
    · simp [a,k,h,Nat.div_eq_of_lt h,wd]
    · have hp := Nat.div_pos (Nat.le_of_not_gt h) qpos
      simp [a,k,h,hp.ne',wd]
  have piece : d.piece = wd (a+u) := by
    change BinaryOp.div.eval (wd b) r.count +
      BinaryOp.div.eval (BinaryOp.div.eval (BinaryOp.mod.eval (wd b) r.count) (wd j+1))
        (BinaryOp.div.eval (BinaryOp.mod.eval (wd b) r.count) (wd j+1)) = _
    rw [d₁,d₂,quot,mask]; simp only [wd,Nat.cast_add]
  have offset : d.offset = wd (j*a + min j rem) := by
    change wd j * BinaryOp.div.eval (wd b) r.count +
      (BinaryOp.mod.eval (wd b) r.count+(wd j-BinaryOp.mod.eval (wd b) r.count)*
      BinaryOp.div.eval (BinaryOp.div.eval (BinaryOp.mod.eval (wd b) r.count) (wd j+1))
        (BinaryOp.div.eval (BinaryOp.mod.eval (wd b) r.count) (wd j+1))) = _
    rw [d₁,d₂,quot,mask]
    by_cases h : j < rem <;> simp [u,h,wd,min_eq_left_of_lt,show ¬ j < rem → rem ≤ j by omega]
  have live : d.live = wd (min b q) := by
    change wd b + (r.count-wd b)*BinaryOp.div.eval (BinaryOp.div.eval (wd b) r.count)
      (BinaryOp.div.eval (wd b) r.count) = _
    rw [d₁,maskA,eqQ]
    by_cases h : b < q <;> simp [k,h,wd,min_eq_left_of_lt,show ¬ b < q → q ≤ b by omega]
  have fitPiece : a+u < 2^w := SurvivingCells.value_fit hb qfit hj (1 : Fin 13)
  have indicator : BinaryOp.div.eval d.piece d.piece = wd (if j < min b q then 1 else 0) := by
    rw [piece,flag_cast fitPiece]
    have pos : 0 < a+u ↔ j < min b q := piece_pos hj
    by_cases hz : a+u=0
    · have hn : ¬ j < min b q := fun h => (Nat.ne_of_gt (pos.mpr h)) hz
      simp [hz,hn,wd]
    · have hp := pos.mp (Nat.pos_of_ne_zero hz)
      rw [ite_eq_right hz,ite_eq_left hp]; rfl
  intro f
  change d.values f = wd (SurvivingCells.value b q j f)
  fin_cases f <;> first | exact piece | exact live | exact indicator | exact offset | rfl

theorem addresses_exact (r : Row w) (b j : ℕ) (hbank : r.bank = r.total+1) :
    let d := Data.mk (wd j) r.count (wd b) r.total r.dst
    ∀ f, d.addresses f = wd (SurvivingCells.address r j f) := by
  intro d f
  have bank : r.total+1 = (r.bank.val : Word w) := hbank.symm.trans (by simp)
  fin_cases f <;> simp [d,Data.addresses,SurvivingCells.address,frameHead,wd,bank] <;> ring

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingEvents
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External footprint of one surviving subdivision call

The call reads its four input words before issuing the thirteen stores.
This identifies the physical addresses protected against scheduler writes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM RowRecipe
variable {w : ℕ}

set_option maxRecDepth 8192 in
private theorem events (p : Public w) (st : Word w) (m : Memory w) :
    (report p st m).events = inputLog (readAddresses p st m) m ++ ScatterCall.storeLog (stores (read p st m)) := rfl

private theorem readInputs (a : Fin 4 → Word w) (m : Memory w) :
    (inputLog a m).filterMap readCell = List.ofFn a := rfl

private theorem noWrites (a : Fin 4 → Word w) (m : Memory w) :
    (inputLog a m).filterMap writeCell = [] := rfl

private theorem storeCells (xs : List (Word w × Word w)) :
    (ScatterCall.storeLog xs).filterMap readCell = [] ∧
    (ScatterCall.storeLog xs).filterMap writeCell = xs.map Prod.fst := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simpa only [ScatterCall.storeLog,List.map_cons,List.filterMap_cons,readCell,writeCell] using
      And.intro ih.1 (congrArg (x.1 :: ·) ih.2)

theorem footprint (p : Public w) (st : Word w) (m : Memory w) :
    SourceTransport.Reads (fun x => ∃ f, (readAddresses p st m f).val = x) (report p st m).events ∧
    SourceTransport.Writes (fun x => ∃ f, ((read p st m).addresses f).val = x) (report p st m).events := by
  constructor <;> intro a v hv
  · have h : a ∈ (report p st m).events.filterMap readCell := List.mem_filterMap.mpr ⟨_,hv,rfl⟩
    rw [events,List.filterMap_append,readInputs,(storeCells _).1,List.append_nil] at h
    obtain ⟨f,hf⟩ := List.mem_ofFn.mp h
    exact ⟨f,congrArg Fin.val hf⟩
  · have h : a ∈ (report p st m).events.filterMap writeCell := List.mem_filterMap.mpr ⟨_,hv,rfl⟩
    rw [events,List.filterMap_append,noWrites,(storeCells _).2,List.nil_append] at h
    simp only [stores,List.map_ofFn,List.mem_ofFn,Function.comp_apply] at h
    obtain ⟨f,hf⟩ := h
    exact ⟨f,congrArg Fin.val hf⟩

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Address decoding for a surviving-subdivision visit

The quotient and remainder of the call's ordinal locate the dense motif and
its subdivision. The motif's absolute arc identifier addresses the width
table, while its dense number addresses the interval frame.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM BurstRAM.PrivateRAM Allocation
open scoped Fin.CommRing

variable {w n A : ℕ}

theorem Inputs.keep {T : Allocation w n A} {abs layout : Word w} {width : Id n → ℕ}
    {mem out : Memory w} (h : Inputs T abs layout width mem) (fit : T.Fits) (visited : Id n)
    (habs : ∀ i : Fin n, (T.row visited).Outside (abs.val+i.val))
    (hlayout : (T.row visited).Outside layout.val)
    (frame : ∀ x, (T.row visited).Outside x → out x = mem x) : Inputs T abs layout width out := by
  constructor
  · intro i
    rw [frame _ (habs i)]; exact h.absolute i
  · rw [frame _ hlayout]; exact h.side
  · intro i t
    have side : T.layout.toNat ≤ 1 := by cases T.layout <;> decide
    rw [frame _ (T.termOutside fit visited i _ (by omega)),
      frame _ (T.termOutside fit visited i _ (by have := t.isLt; omega))]
    exact h.width i t

/-- The ordinal at the end of a role's rectangular scan fits the state word. -/
theorem count_fit (T : Allocation w n A) (fit : T.Fits) (t : Fin 4) :
    n*T.subdiv t < 2^w := by
  have hs : T.subdiv t ≤ T.stride :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (T.subdiv j)) (Finset.mem_univ t)
  have hr : T.stride ≤ T.recordStride := by dsimp [recordStride]; omega
  have hn : n ≤ n*4 := by omega
  calc
    n*T.subdiv t ≤ (n*4)*T.recordStride := Nat.mul_le_mul hn (hs.trans hr)
    _ ≤ T.last := Nat.le_add_left ..
    _ < _ := fit.room

variable (T : Allocation w n A) (fit : T.Fits) (abs layout : Word w)
    (width : Id n → ℕ) (mem : Memory w) (absFit : abs.val+n ≤ 2^w)
    (inputs : Inputs T abs layout width mem) (i : Fin n) (t : Fin 4) (j : Fin (T.subdiv t))

include fit absFit inputs

private theorem geometry :
    read (params T t abs layout) (↑(i.val*T.subdiv t+j.val)) mem =
      ⟨↑j.val,(T.row (i,t)).count,↑(width (i,t)),(T.row (i,t)).total,(T.row (i,t)).dst⟩ ∧
    (fun f => (readAddresses (params T t abs layout) (↑(i.val*T.subdiv t+j.val)) mem f).val) =
      ![abs.val+i.val,layout.val,T.termStart i+1,T.termStart i+2+(T.layout.toNat*4+t.val)] := by
  let q := T.subdiv t
  let p := params T t abs layout
  let c : Word w := ↑(i.val*q+j.val)
  let ix := BinaryOp.div.eval c (p 0)
  let rank := BinaryOp.mod.eval c (p 0)
  let term := p 2 + ix * p 3
  let four : Word w := 2+2
  have qpos := fit.positive t
  have fitRows := count_fit T fit t
  have hbound : i.val*q+j.val < n*q := calc
    _ < i.val*q+q := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*q := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right q i.isLt
  have cc : c.val = i.val*q+j.val := Nat.mod_eq_of_lt (hbound.trans fitRows)
  have qc : (p 0).val = q := (T.row_vals fit (i,t)).2.2.2.2
  have ixv : ix.val = i.val := by
    change (c.val / (p 0).val) % 2^w = _
    rw [Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt c.isLt),cc,qc,
      Nat.mul_comm i.val,Nat.mul_add_div qpos,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have rankv : rank.val = j.val := by
    change (c.val % (p 0).val) % 2^w = _
    rw [Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt c.isLt),cc,qc,
      Nat.mul_add_mod_of_lt j.isLt]
  have ofVal (x : Word w) {v : ℕ} (hx : x.val = v) : x = ↑v := hx ▸ (Fin.cast_val_eq_self x).symm
  have ixe := ofVal ix ixv
  have rke := ofVal rank rankv
  have fourEq : four = ↑(4 : ℕ) := by norm_num [four]
  have termEq : term = ↑(T.termStart i) := by
    change (↑T.termBase : Word w) + ix * ↑T.termStride = _
    simp only [ixe,termStart,Nat.cast_add,Nat.cast_mul]
  have absRead : (p 4 + ix).val = abs.val+i.val := by
    rw [Fin.val_add,ixv,show p 4 = abs from rfl,Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  have absEq := ofVal _ (inputs.absolute i)
  have layoutEq := ofVal _ inputs.side
  have roleEq : mem (p 5).val*four + p 1 = ↑(T.layout.toNat*4+t.val) := by
    rw [show p 5 = layout from rfl,layoutEq,fourEq]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rfl
  have termFit : T.termStart i + 10 ≤ 2^w := by
    have hle : T.widthBase ≤ T.widthEnd := Nat.le_add_right ..
    have hle' : T.widthEnd ≤ T.last := Nat.le_add_right ..
    exact (T.term_stop fit i).trans (hle.trans (hle'.trans fit.room.le))
  have rep : (term+1).val = T.termStart i+1 := by
    rw [termEq,← Nat.cast_add_one,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have payload : (term+2+(mem (p 5).val*four+p 1)).val = T.termStart i+2+(T.layout.toNat*4+t.val) := by
    have hs : T.layout.toNat ≤ 1 := by cases T.layout <;> decide
    have eq : term+2+(mem (p 5).val*four+p 1) = ↑(T.termStart i+2+(T.layout.toNat*4+t.val)) := by
      simp only [roleEq,termEq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [eq,Fin.val_natCast,Nat.mod_eq_of_lt (by have := t.isLt; omega)]
  have absKey : (T.absoluteKey (i,t)).val = (T.absolute i).val*4+t.val := by
    change t.val+4*(T.absolute i).val = _; omega
  have denseKey : (Allocation.denseKey (i,t)).val = i.val*4+t.val := by
    change t.val+4*i.val = _; omega
  constructor
  · change Data.mk rank (p 0) (mem (term+1).val*(p 6) + mem (term+2+(mem (p 5).val*four+p 1)).val)
      (p 9+(ix*four+p 1)*p 10) (p 7+(mem (p 4+ix).val*four+p 1)*p 8) = _
    rw [rke,rep,payload,show p 6 = T.selectors from rfl,ofVal _ (inputs.width i t),absRead,absEq,ixe,fourEq]
    congr 1
    · change (↑T.widthEnd : Word w) + (↑i.val*↑(4 : ℕ)+↑t.val)*↑T.recordStride = ↑(T.recordStart (i,t))
      simp only [recordStart,denseKey,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    · change (↑T.widthBase : Word w) + (↑(T.absolute i).val*↑(4 : ℕ)+↑t.val)*↑T.stride = ↑(T.widthStart (i,t))
      simp only [widthStart,absKey,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  · funext f
    fin_cases f
    · exact absRead
    · rfl
    · exact rep
    · exact payload

/-- Decoding one native call gives the chosen width and the two physical row
heads used in the interval representation. -/
theorem read_geometry :
    read (params T t abs layout) (↑(i.val*T.subdiv t+j.val)) mem =
      ⟨↑j.val,(T.row (i,t)).count,↑(width (i,t)),(T.row (i,t)).total,(T.row (i,t)).dst⟩ :=
  (geometry T fit abs layout width mem absFit inputs i t j).1

/-- The reads use the absolute-directory, layout, repetition and payload
addresses of the selected dense motif. -/
theorem read_addresses :
    (fun f => (readAddresses (params T t abs layout) (↑(i.val*T.subdiv t+j.val)) mem f).val) =
      ![abs.val+i.val,layout.val,T.termStart i+1,T.termStart i+2+(T.layout.toNat*4+t.val)] :=
  (geometry T fit abs layout width mem absFit inputs i t j).2

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingVisit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A physical surviving subdivision call

The same table reads the four physical inputs on every ordinal. Its thirteen
stores write the width, the interval fields and the two compact references at
their exact addresses. All other external words retain their previous values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM Allocation
open scoped Fin.CommRing
variable {w n A : ℕ}

theorem one (T : Allocation w n A) (fit : T.Fits) (abs layout : Word w) (absFit : abs.val+n ≤ 2^w)
    (width : Id n → ℕ) (t : Fin 4) (cap : ℕ) (hc : ops.length < cap) :
    SurvivingPass.One T width (Inputs T abs layout width) t (program T t abs layout) cap (Site T t abs layout) := by
  intro i j m input
  let k := i.val*T.subdiv t + j.val
  let st : Word w := Fin.ofNat _ k
  let p := params T t abs layout
  let out := report p st m
  let d := read p st m
  let r := T.row (i,t)
  let b := width (i,t)
  let f := SurvivingCells.address r j.val
  let v := SurvivingCells.value b (T.subdiv t) j.val
  have ge := read_geometry T fit abs layout width m absFit input i t j
  change d = ⟨(j.val : Word w),r.count,(b : Word w),r.total,r.dst⟩ at ge
  obtain ⟨_,htotal,hbank,_,hcount⟩ := T.row_vals fit (i,t)
  change r.count.val = T.subdiv t at hcount
  have bank : r.bank = r.total+1 := by
    change (Fin.ofNat (2^w) (T.recordStart (i,t)+1)) = (Fin.ofNat (2^w) (T.recordStart (i,t))) + 1
    exact Nat.cast_add_one _
  have hpos : j.val < r.count.val := by rw [hcount]; exact j.isLt
  have hb : b < 2^w := by
    change width (i,t) < 2^w
    rw [← input.width i t]; exact Fin.isLt _
  have addr (e : Fin 13) : (d.addresses e).val = f e := by
    rw [ge,addresses_exact r b j.val bank,Fin.val_natCast]
    exact Nat.mod_eq_of_lt (SurvivingCells.address_fit (T.space fit (i,t)) hpos e)
  have val (e : Fin 13) : (d.values e).val = v e := by
    rw [ge,values_exact r b j.val hb hpos,Fin.val_natCast,hcount]
    exact Nat.mod_eq_of_lt (SurvivingCells.value_fit hb (hcount ▸ r.count.isLt) j.isLt e)
  obtain ⟨he,ret,afterCall,probes,len,bits⟩ := native p st m
  change execute (program T t abs layout) (1+ops.length) ((program T t abs layout).start st) m [] = some out at he
  have inc : out.result = some (Fin.ofNat (2^w) (k+1)) := ret.trans (congrArg some (Nat.cast_add_one k).symm)
  have reportEq : out = ⟨out.events,some (Fin.ofNat _ (k+1))⟩ := congrArg (Report.mk out.events) inc
  refine ⟨out.events,?_,?_,?_,?_⟩
  · rw [← reportEq]
    have run := execute_extend he (cap-(1+ops.length))
    rwa [show 1+ops.length+(cap-(1+ops.length)) = cap by omega] at run
  · change Site T t abs layout ⟨out.events,some (Fin.ofNat _ (k+1))⟩
    rw [← reportEq]
    obtain ⟨hr,hw⟩ := footprint p st m
    refine ⟨probes,len,bits,fun a z h => ?_,fun a z h => ?_⟩
    · obtain ⟨e,readEq⟩ := hr a z h
      have hread := congrFun (read_addresses T fit abs layout width m absFit input i t j) e
      change (readAddresses p st m e).val = _ at hread
      rw [← readEq,hread]
      have side : T.layout.toNat ≤ 1 := by cases T.layout <;> decide
      have hrole := t.isLt
      have hi := i.isLt
      fin_cases e
      · exact Or.inr (Or.inl ⟨by simp,by simp [hi]⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨i,by simp,by simp⟩)
      · refine Or.inr (Or.inr ⟨i,?_,?_⟩)
        · change T.termStart i ≤ T.termStart i+2+(T.layout.toNat*4+t.val); omega
        · change T.termStart i+2+(T.layout.toNat*4+t.val) < T.termStart i+10; omega
    · obtain ⟨e,ea⟩ := hw a z h
      exact ⟨i,ea ▸ addr e ▸ SurvivingCells.inside hpos e⟩
  · intro e
    change (after m out.events (f e)).val = _
    rw [afterCall]
    let xs := stores d
    have live : ∃ av ∈ xs, av.1.val = f e :=
      ⟨(d.addresses e,d.values e),(by unfold xs stores; exact List.mem_ofFn.mpr ⟨e,rfl⟩),addr e⟩
    have agree (av) (hav : av ∈ xs) (hh : av.1.val = f e) : av.2 = d.values e := by
      obtain ⟨g,rfl⟩ := List.mem_ofFn.mp hav
      have eq : f g = f e := (addr g).symm.trans hh
      exact congrArg d.values (SurvivingCells.address_injective (T.space fit _) (T.apart fit _) hpos eq)
    change (ScatterCall.applyStores m xs (f e)).val = _
    rw [ScatterCall.stored xs m live agree]
    exact val e
  · intro x hx
    rw [afterCall]
    apply ScatterCall.outside
    intro av hav
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hav
    exact (addr e ▸ (hx e).symm)

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingSweep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chosen surviving intervals in one native shrinking step

The role programs read the same dense motif table but publish split widths
by absolute source arc. Their outputs also provide both endpoint directories
for every surviving role. The native reports retain the physical input and
output addresses for use by the online dispatcher.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingSweep

open BurstRAM Compression Compression.PackingData Allocation SurvivingNative
open ShrinkSliceArrays SliceSchedule MotifBlocks MotifGrid MotifConversion MotifDemandPadding ShrinkMotif

variable {w : ℕ}

private theorem cost {rs : List (Report w)} (all : ∀ r ∈ rs, r.probes = 17) :
    RAMBuckets.cost Report.probes rs = 18*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [RAMBuckets.cost,all r List.mem_cons_self,ih (fun s hs => all s (List.mem_cons_of_mem r hs)),
      List.length_cons,Nat.mul_succ]; omega

variable {d c n N J nL : ℕ} {V H Tag L : Type}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (site : Compression.Site V Tag L ≃ Fin n)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

local notation "M" => (n*d)*pieceCount d c
local notation "order" => ShrinkMotifOrder.number P cd site
local notation "arc" => Slots.oldArcIndex P vertices tags lanes

variable (T : Allocation w ((n*d)*pieceCount d c) (Slots.oldBaseArcCount N J d c * nL))
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable {K : Type*} [_root_.Field K] {factor : ℝ}
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (old : Arc V H Tag L d c → ℕ) (choice : ∀ m : P.Motif, P.ShrinkChoice cd old F m)
local notation "chosen" => selected P cd site T F old choice

/-- Decode the next incidence pass's absolute-arc width addresses in the
same memory as the dense interval records. -/
theorem sparse_widths (habs : T.absolute = absolute P cd site vertices tags lanes) (fit : T.Fits)
    (out : Memory w) (images : ∀ i, Image (T.row i) (chosen i) out)
    (m : P.Motif) (t : Fin 4) (j : Fin (T.subdiv t)) :
    (out (T.widthBase+((arc m.val).val*4+t.val)*T.stride+j.val)).val =
      splitWidth (P.termWidths F cd old choice m T.layout t) (T.subdiv t) j := by
  let i : Id M := (order m,t)
  obtain ⟨_,_,_,hd,hc⟩ := T.row_vals fit i
  have key : (T.absoluteKey i).val = (T.absolute i.1).val*4+i.2.val := by
    change i.2.val+4*(T.absolute i.1).val = _; omega
  have hpos : j.val < (T.row i).count.val := lt_of_lt_of_eq j.isLt hc.symm
  have read := (images i).widths ⟨j.val,hpos⟩
  rw [hd,widthStart,key,habs] at read
  simpa only [i,absolute,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,selected,splitWidth,hc] using read

/-- Native execution of the four fixed role visits, including the absolute
width rectangle used by the slot compiler. Every call performs four reads
and thirteen writes. With its call charge the total cost is exactly eighteen
times the number of motif subdivisions. -/
theorem graph (habs : T.absolute = absolute P cd site vertices tags lanes)
    (fit : T.Fits) (selectors : T.selectors.val = F.selectorBits) (bound : ∀ i, chosen i < 2^w)
    (abs layout : Word w) (absFit : abs.val+M ≤ 2^w)
    (absOutside : ∀ i (j : Fin M), (T.row i).Outside (abs.val+j.val))
    (layoutOutside : ∀ i, (T.row i).Outside layout.val)
    (cap : ℕ) (fuel : ops.length < cap) (initial : Memory w)
    (directory : ∀ j, (initial (abs.val+j.val)).val = (T.absolute j).val)
    (side : (initial layout.val).val = T.layout.toNat) (terms : Terms P cd site T F old choice initial) :
    ∃ out batches,
      SurvivingPass.Roles T chosen (fun t => program T t abs layout) (fun _ => cap)
        (fun t => SurvivingNative.Site T t abs layout) (List.finRange 4) initial out batches ∧
      Inputs T abs layout chosen out ∧ Terms P cd site T F old choice out ∧
      (∀ i, Image (T.row i) (chosen i) out) ∧
      (∀ (m : P.Motif) (t : Fin 4) (j : Fin (T.subdiv t)),
        (out (T.widthBase+((arc m.val).val*4+t.val)*T.stride+j.val)).val =
          splitWidth (P.termWidths F cd old choice m T.layout t) (T.subdiv t) j) ∧
      (∀ x, x < T.widthBase ∨ T.last ≤ x → out x = initial x) ∧
      batches.map List.length = List.ofFn (fun t => M*T.subdiv t) ∧
      batches.flatten.length = M*T.stride ∧ RAMBuckets.cost Report.probes batches.flatten = 18*(M*T.stride) := by
  have inputs : Inputs T abs layout chosen initial := by
    refine ⟨directory,side,fun i t => ?_⟩
    simpa only [Nat.add_assoc] using selected_width_word P cd site T F old choice fit selectors terms i t (bound (i,t))
  let ready (m : Memory w) := Inputs T abs layout chosen m ∧ Terms P cd site T F old choice m
  have keep (i : Id M) (m out : Memory w) (hm : ready m)
      (frame : ∀ x, (T.row i).Outside x → out x = m x) : ready out :=
    ⟨hm.1.keep fit i (absOutside i) (layoutOutside i) frame,
      keep_terms P cd site T F old choice fit i m out hm.2 frame⟩
  obtain ⟨out,batches,runs,next,images,frame,lengths⟩ := SurvivingPass.full fit ready keep
    (fun t i j m hm => one T fit abs layout absFit chosen t cap fuel i j m hm.1) initial ⟨inputs,terms⟩
  have stable (x : ℕ) (hx : x < T.widthBase ∨ T.last ≤ x) := frame x (fun i => T.rowOutside fit i x hx)
  have work := cost (rs := batches.flatten) (fun r hr => by
    obtain ⟨t,_,s⟩ := runs.sites hr
    exact s.probes)
  rw [runs.calls] at work
  exact ⟨out,batches,runs,next.1,next.2,images,
    sparse_widths P cd site vertices tags lanes T F old choice habs fit out images,
    stable,lengths,runs.calls,work⟩

end CompressorRecords.ShrinkSliceSweep.SurvivingSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed output workers after a selected shrinking pass

The four role programs read the layout bit, dense-to-absolute motif table,
and selected term fields from one post-selection memory. The slot passes
consume their absolute width rectangle. Their complete trace preserves
the preimage directory and gives the next state's six incidence columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif MotifBlocks MotifGrid
open BurstRAM SlotLevel ShrinkSlots ShrinkSliceSweep SurvivingNative
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {a b g w : ℕ} {δ : ℝ}
variable (B : S.Templates) (X : State a (packingLaneBits a g))
variable (ready : Ready (2^a) (Shrink.colors a) (2^b) δ) (sel : SelectedScore.Selection B X)
variable (term stride abs : Word w)

local notation "sh" => levelShape (b := b) X
local notation "role" => SelectedArena.roleBase X term stride
local notation "keepEnd" => SelectedFinish.stop X term stride
local notation "side" => SelectedFinish.chosen B X sel

local notation "bankAt" => splitBank (b := b) X B.shrink sel term stride.val role

set_option maxHeartbeats 1800000 in
/-- Execute the same fixed controls at the width-table and slot-table heads
chosen by the block calendar. A gap between the two tables is permitted. -/
theorem build_at (input : Memory w) (floor slotStart : ℕ) (keepBefore : keepEnd ≤ floor)
    (wide : 10 ≤ stride.val) (hw : FitsWords (b := b) X B.shrink term stride.val role floor)
    (slotAfter : (bankAt floor).last ≤ slotStart) (slotRoom : finish sh (heads sh role slotStart) < 2^w)
    (absBefore : abs.val+motifCount X ≤ keepEnd)
    (directory : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber abs input)
    (terms : Terms X.packingData X.shrinkNumber (Shrink.packedIndex X.baseIndex) (bankAt floor) B.shrink X.packingWidth sel input)
    (roles : DemandRAM.RoleColumns X side role input)
    (sideWord : input (SelectedArena.origin X term stride+2) = ((side).toNat : Word w))
    (preimages : ShrinkPreimages.Directory X side (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) input)
    (cap : ℕ) (fuel : SurvivingNative.ops.length < cap) :
    ∃ result : Passes w, Complete B X ready sel term stride abs cap input result floor slotStart := by
  let fit := fits X B.shrink sel term stride.val role floor ready wide hw.room
  have lower := keepBefore.trans (retained_room X term stride.val role floor)
  have upper := (width_le_slots (b := b) X term stride.val role floor).trans (slots_le_stop X term stride.val role floor)
  have idFit := absBefore.trans (lower.trans (upper.trans hw.room.le))
  have idLo (j : Fin (motifCount X)) : abs.val+j.val < widthBase X term.val stride.val role floor := (Nat.add_lt_add_left j.isLt _).trans_le (absBefore.trans lower)
  have sideLo : SelectedArena.origin X term stride+2 < keepEnd := by
    unfold SelectedFinish.stop SelectedFinish.rowStart SelectedFinish.countStart SelectedArena.endAddr
      SelectedArena.roleBase SelectedArena.placementBase
    omega
  have sideEq : (layoutWord X term stride).val = SelectedArena.origin X term stride+2 :=
    Nat.mod_eq_of_lt (sideLo.trans_le (lower.trans (upper.trans hw.room.le)))
  have chosenWord : (input (layoutWord X term stride).val).val = (bankAt floor).layout.toNat := by
    rw [sideEq]
    have hsmall : (side).toNat ≤ 1 := by cases side <;> decide
    have bitFit : (side).toNat < 2^w := hsmall.trans_lt (by have := fit.roles; omega)
    exact (congrArg Fin.val sideWord).trans (Nat.mod_eq_of_lt bitFit)
  have absolute := directory_for_selected B.shrink X term abs stride.val (widthBase X term.val stride.val role floor) (sh).subdivisions sel input directory
  obtain ⟨out,rows,walk,_,_,images,values,frame,lengths,_,cost⟩ :=
    SurvivingSweep.graph X.packingData X.shrinkNumber (Shrink.packedIndex X.baseIndex) X.baseIndex
      (bitWordFinEquiv (Shrink.J a)) (bitWordFinEquiv g) (bankAt floor) B.shrink X.packingWidth sel
      rfl fit (Nat.mod_eq_of_lt hw.selector) (supply_fit X B.shrink sel term stride.val role floor hw)
      abs (layoutWord X term stride) idFit (fun i j => (bankAt floor).rowOutside fit i _ (.inl (idLo j)))
      (fun i => (bankAt floor).rowOutside fit i _ (.inl (sideEq ▸ sideLo.trans_le lower))) cap fuel input absolute chosenWord terms
  obtain ⟨slot,constructed⟩ := finish_after_sweep_at X B.shrink ready sel term stride.val role floor slotStart slotAfter slotRoom wide hw input out
    roles images values frame
  let result : Passes w := ⟨rows,out,slot⟩
  refine ⟨result,⟨walk,constructed,?_,?_,?_,?_,lengths⟩⟩
  · exact preimages_retained X term stride preimages (fun j hj => constructed.frame j (.inl (hj.trans_le lower)))
  · intro j
    exact (congrArg Fin.val (constructed.frame _ (.inl (idLo j)))).trans (directory j)
  · change after input (eventLog (rows.flatten++slot.all)) = slot.final out
    rw [show after input (eventLog (rows.flatten++slot.all)) = after (after input (eventLog rows.flatten)) (eventLog slot.all) by
      simp only [after,eventLog,List.flatMap_append,List.foldl_append],walk.replay,slot.final_eq]
  · exact (RAMBuckets.cost_append Report.probes rows.flatten slot.all).trans (congrArg₂ (·+·) cost constructed.probes)

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A shrinking pass on the represented RAM wire graph

The deterministic prefix ends at the actual term-chooser entry. Every admissible
term stream induces one chosen layout, its role and child lists, and a subsequent
width and slot construction. The last memory represents the precise next
compression state on the same branch. The computation retains the immediate
old-site preimages used by the backward history evaluator.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBranch

open Compression BurstRAM ShrinkMotif
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a b g w : ℕ} {δ : ℝ} (X : State a (packingLaneBits a g))
variable (ready : ShrinkMotif.Ready (2^a) (Shrink.colors a) (2^b) δ)
variable (T : IncidenceDirectory w) (start : ℕ) (stride selectors : Word w) (cap : ℕ)

local notation "Z" => ShrinkInput.plan X start
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X start) w
local notation "keepEnd" => SelectedFinish.stop X (ShrinkInput.termHead (w := w) X start) stride

private theorem absolute_room (room : ShrinkInput.termEnd X start stride.val < 2^w) :
    (ids).val + ShrinkOutput.motifCount X ≤ keepEnd := by
  have h₀ : (ids).val ≤ (Z).gathered+(Z).B*(Z).Q := Nat.mod_le ..
  have hr : (Z).gathered + (Z).B*(Z).Q + (Z).B*(Z).Q = (Z).ranks := by
    change _ = (Z).gathered+(2*(Z).B)*(Z).Q
    ring
  have hc : ShrinkOutput.motifCount X = (Z).B*(Z).Q := rfl
  have h₁ : (Z).ranks ≤ ShrinkInput.stop X start := by
    change (Z).ranks ≤ (Z).ranks+(Z).A + _ + _
    omega
  have h₂ : ShrinkInput.stop X start ≤ (term).val := by
    unfold ShrinkInput.termEnd at room
    change _ ≤ (_+_ : ℕ) % 2^w
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h₃ : (term).val ≤ keepEnd := by
    unfold SelectedFinish.stop SelectedFinish.rowStart SelectedFinish.countStart SelectedArena.endAddr
      SelectedArena.roleBase SelectedArena.placementBase SelectedArena.origin
    omega
  rw [hc]
  omega

end CompressorRecords.ShrinkBranch

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkAllocatedTables
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separate AB, surviving-width and ordered-slot tables in the physical block

The block calendar builds the AB intersections before its four surviving
role scans. Each table has its own advised base address. The incidence
directory, endpoint lists, and both kinds of interval descriptors are
readable in the same final memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif MotifBlocks MotifGrid
open BurstRAM PhaseRecipe ShrinkSliceSweep ShrinkBlockInputs SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} {δ : ℝ} (X : State (a i) (packingLaneBits (a i) g))
variable (ready : Ready (2^(a i)) (Shrink.colors (a i)) (2^(b i)) δ) (sel : SelectedScore.Selection B X)
variable (term stride abs : Word w) (T : IncidenceDirectory w) (start : ℕ)

local notation "sh" => levelShape (b := b i) X
local notation "role" => SelectedArena.roleBase X term stride
local notation "keepEnd" => SelectedFinish.stop X term stride
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)
local notation "z" => ShrinkInput.plan X start
local notation "sitesOrd" => Shrink.packedIndex (a := a i) (g := g) X.baseIndex
local notation "thick" => ShrinkInput.thickBank X T start
local notation "pieces" => ShrinkInput.piecesBank X T start
local notation "chosenSide" => SelectedFinish.chosen B X sel
local notation "bankAt" => splitBank (b := b i) X B.shrink sel term stride.val role

variable {F : DescriptorSpace.Shape} {origin abArena : Expr} {pub : Fin 5 → Word w} {state : Word w} {ref : Memory w}

set_option maxHeartbeats 2400000 in
/-- Run the actual AB source visits, then the native surviving-role and slot
workers. The source memory may already contain the hidden history records.
Only established readbacks of its existing columns and selected terms are
needed. All three output tables are built from those inputs. -/
theorem withAB (first width slotStart cap : ℕ) (mem : Memory w)
    (level : ShrinkBundlePlan.Reads X F i.val origin pub state ref start T)
    (arena : abArena.eval pub state ref = (first : Word w))
    (termRoom : ShrinkInput.termEnd X start stride.val < 2^w) (fresh : ShrinkInput.stop X start ≤ first)
    (widthRoom : nt*X.maxWireWidth < 2^w)
    (abAfter : keepEnd ≤ first) (widthAfter : first+(z).B*IndexedStarts.capacity ns nt ≤ width)
    (slotAfter : (bankAt width).last ≤ slotStart) (slotRoom : finish sh (heads sh role slotStart) < 2^w)
    (wide : 10 ≤ stride.val) (hw : FitsWords (b := b i) X B.shrink term stride.val role width)
    (absBefore : abs.val+motifCount X ≤ keepEnd)
    (resident : Resident B i X sel term stride abs T start width mem)
    (abFuel : 95 ≤ cap) (sweepFuel : SurvivingNative.ops.length < cap) :
    ∃ r, CompleteTables B i X ready sel term stride abs start (BlockSlices.abInputs i origin abArena) pub state ref
      first width slotStart cap mem r := by
  have lower : keepEnd ≤ width := abAfter.trans ((Nat.le_add_right first _).trans widthAfter)
  have we := width_at_eq i X term stride width lower
  have fit := fits X B.shrink sel term stride.val role width ready wide hw.room
  have widthFit : width < 2^w := we ▸ (width_le_slots (b := b i) X term stride.val role width).trans_lt
    ((slots_le_stop X term stride.val role width).trans_lt hw.room)
  let abEnd := first+(z).B*IndexedStarts.capacity ns nt
  have abRoom : abEnd < 2^w := widthAfter.trans_lt widthFit
  obtain ⟨rows,walk,abFields,frame⟩ := BlockSlices.ab_run i X T start mem resident.demand level arena termRoom fresh abRoom widthRoom cap abFuel
  let mid := after mem (eventLog rows)
  have old (x : ℕ) (hx : x < keepEnd) : mid x = mem x := frame x (.inl (hx.trans_le abAfter))
  have hb := old_bounds i X term stride
  have roleCopy : DemandRAM.RoleColumns X chosenSide role mid := by
    have keep (arc) (j : ℕ) (hj : j < 4) : mid (role+4*(DemandRAM.absoluteIndex X arc).val+j) = mem (role+4*(DemandRAM.absoluteIndex X arc).val+j) := by
      apply old
      have hi := (DemandRAM.absoluteIndex X arc).isLt
      change (DemandRAM.absoluteIndex X arc).val < absoluteCount X at hi
      omega
    constructor
    · intro arc; rw [keep arc 3 (by decide)]; exact resident.roles.cd arc
    · intro arc r; rw [keep arc (SlotOwners.roleOffset r) (by cases r <;> decide)]; exact resident.roles.packed arc r
  have termsCopy : Terms X.packingData X.shrinkNumber sitesOrd (bankAt width) B.shrink X.packingWidth sel mid := by
    apply terms_after B.shrink X term stride.val _ (sh).subdivisions sel mem mid resident.terms
    intro j q hq b
    have hd : b.val ≤ term.val+j.val*stride.val := Nat.mod_le ..
    have hi := Nat.mul_le_mul_right stride.val j.isLt
    rw [Nat.succ_mul] at hi
    change j.val*stride.val+stride.val ≤ motifCount X*stride.val at hi
    exact old _ ((show b.val+q < term.val+motifCount X*stride.val by omega).trans_le hb.1)
  have ids : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber abs mid := by
    intro j
    exact (congrArg Fin.val (old _ ((Nat.add_lt_add_left j.isLt _).trans_le absBefore))).trans (resident.directory j)
  obtain ⟨passes,done⟩ := build_at B X ready sel term stride abs mid width slotStart lower wide hw slotAfter slotRoom
    absBefore ids termsCopy roleCopy ((old _ hb.2.2).trans resident.chosen) (preimages_retained X term stride resident.preimages old) cap sweepFuel
  let r : TablesRun w := ⟨rows,passes⟩
  refine ⟨r,⟨walk,frame,done,?_,?_⟩⟩
  · intro bundle
    let ix := BundleLists.portIndex sitesOrd bundle
    let A := BlockSlices.ab_layout i X T start termRoom fresh abRoom
    let oldRow := ShrinkSliceArrays.thickWidths X.packingData X.shrinkOrder X.packingWidth bundle
    let newRow := ShrinkSliceArrays.abWidths X.packingData X.shrinkNumber X.packingWidth bundle
    have olen : oldRow.length = ns := List.length_ofFn
    have nlen : newRow.length = nt := List.length_ofFn
    have room := ShrinkABSliceTable.space A ix
    have stored := abFields bundle
    apply stored.transfer (input := ShrinkABSliceTable.columns thick pieces ix.val)
    · rwa [olen,nlen]
    · intro x _ hx
      have hv := ShrinkABSliceTable.bank_val A ix
      have hi := Nat.mul_le_mul_right (IndexedStarts.capacity ns nt) ix.isLt
      rw [Nat.succ_mul] at hi
      change ix.val*IndexedStarts.capacity ns nt+IndexedStarts.capacity ns nt ≤ (z).B*IndexedStarts.capacity ns nt at hi
      change x < (ShrinkABSliceTable.bank first ns nt ix.val : Word w).val+IndexedStarts.capacity oldRow.length newRow.length at hx
      rw [olen,nlen,hv] at hx
      apply done.construction.frame x (.inl ?_)
      rw [we]
      omega
  · exact (show after mem (eventLog (rows++passes.reports)) = after mid (eventLog passes.reports) by
      simp only [mid,after,eventLog,List.flatMap_append,List.foldl_append]).trans done.replay

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTablesPhysical
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocated tables for the AB, surviving-width and ordered-slot passes

At a live shrinking level the selected rows end in table zero. The interval
records and widths fit in the following two tables, and the native slot passes
end in table three. The calendar reads their starting addresses from the same
published header as the prefix. Scalar bounds hold uniformly on the selected
states once the input length reaches the word-capacity threshold.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open BurstRAM Compression BlockPlanner DescriptorSpace ShrinkBlockInputs Schedule
open ShrinkSliceSweep CursorBounds Filter
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch (absolute_room)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (base : Word w) (positions blocks round : ℕ)

local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "ports" => Workspace.ports (arity (Script.catalog (BlockProgram.script B))) base
local notation "pub" => Ports.data ports
local notation "blockStart" => (S.steps+1)*round
local notation "cur" => blockStart+i.val
local notation "st" => (levelStart L blockStart : Word w)
local notation "cut" => tableBase L cur (0 : Fin 6)
local notation "first" => tableBase L cur (1 : Fin 6)
local notation "width" => tableBase L cur (2 : Fin 6)
local notation "slots" => tableBase L cur (3 : Fin 6)
local notation "term" => ShrinkInput.termHead (w := w) X cut
local notation "step" => (10 : Word w)
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X cut) w
local notation "role" => SelectedArena.roleBase X term step
local notation "abInputs" => BlockSlices.abInputs i (BlockProgram.arena B i.val 0) (BlockProgram.arena B i.val 1)

set_option maxHeartbeats 1600000 in
/-- The post-hidden memory drives the actual three-table workers. The AB operand
readbacks refer to that memory and therefore also describe its source trace. -/
theorem withAB_physical_oai (inc : IncidenceDirectory w) (mem : Memory w) {δ : ℝ}
    (ready : ShrinkMotif.Ready (2^(a i)) (Shrink.colors (a i)) (2^(b i)) δ)
    (sel : SelectedScore.Selection B X) (live : round < blocks) (sites : X.positions ≤ positions)
    (room : endAddress L < 2^w) (arithmetic : TableArithmetic B i X w)
    (header : ShrinkHeaderReads.Header i X inc cut L blockStart mem)
    (pitch : mem ((ports).directory-1).val = (levelWords L : Word w))
    (abHead : mem (tableHead L cur (1 : Fin 6)) = (first : Word w))
    (resident : Resident B i X sel term step ids inc cut width mem)
    (cap : ℕ) (abFuel : 95 ≤ cap) (sweepFuel : SurvivingNative.ops.length < cap) :
    ∃ r, CompleteTables B i X ready sel term step ids cut abInputs pub st mem first width slots cap mem r ∧
      ShrinkABSliceRecipe.Describes abInputs pub st mem (ShrinkInput.thickBank X inc cut)
        (ShrinkInput.piecesBank X inc cut) (ShrinkInput.plan X cut).B first := by
  have h := table_space B i X base positions blocks round live sites room
  have ten : 10 < 2^w := by have hh := header.room; omega
  have stepVal : (step).val = 10 := Nat.mod_eq_of_lt ten
  have tr : ShrinkInput.termEnd X cut (step).val < 2^w := stepVal ▸ h.termRoom
  have entry : LevelFields.Entry L blockStart pub st mem := ⟨rfl,pitch⟩
  have level := header.reads B entry
  have headFit : tableHead L cur (1 : Fin 6) < 2^w := by
    have below : tableHead L cur (1 : Fin 6) < cut := by
      change levelStart L cur+54+6+1 < levelStart L cur+66+_+_; omega
    obtain ⟨g₀,g₁,g₂,g₃⟩ := ShrinkInput.range_bounds X cut
    have tr₀ := h.termRoom
    unfold ShrinkInput.termEnd at tr₀
    omega
  let : Nontrivial (Word w) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have arena := (LevelFields.eval_table entry i.val (1 : Fin 6) headFit).trans abHead
  have hw := arithmetic.fields term (step).val role width h.packedRoom
  obtain ⟨r,run⟩ := withAB B i X ready sel term step ids inc cut first width slots cap mem level arena tr h.fresh
    arithmetic.widthRoom h.abAfter h.widthAfter h.slotAfter h.slotRoom stepVal.ge hw
    (absolute_room X cut step tr) resident abFuel sweepFuel
  have rankFit : (ShrinkInput.plan X cut).stop < 2^w := by
    change ShrinkInput.widthBase X cut < _
    change ShrinkInput.widthBase X cut+_+_+_+_ < _ at tr
    omega
  exact ⟨r,run,BlockSlices.ab_describes i X inc cut level rankFit arena⟩

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.withAB_physical_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.withAB_physical_oai.{u_1}
