-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledGeometry.run
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:05:38.859164+00:00
-- url     : https://prove2.me/submissions/1c28ee82-6640-4a04-a7cb-fbdc4c38d9ce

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
import Definitions.hex_e8.hex_7d.Def_OAIQ684E022
import Theorems.hex_b0.hex_65.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockProgram_directory_rows
import Theorems.hex_4d.hex_e6.Thm_OAI_Computability_VPVNP_CompressorRecords_SelectedTailPackets_selected_group
import Theorems.hex_6b.hex_1f.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkBranch_selected_geometry_fit
import Theorems.hex_ab.hex_1c.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkBundlePackets_group
import Theorems.hex_aa.hex_4e.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkGeometryHeadBanks_beforeOutput_frame
import Theorems.hex_8a.hex_a6.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkGeometryHeadBanks_beforeOutput_heads
import Theorems.hex_14.hex_b5.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkHeaderGreedyPackets_group
import Theorems.hex_00.hex_11.Thm_OAI_Computability_VPVNP_CompressorRecords_SourceOnline_Group_append

section
-- module Solutions.OAIQ684.VPVNP_RAMBuckets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Partitioning RAM calls by cumulative cost

In Lemma 10.1 of *VP and VNP differ over every field*, the site of a call is
determined by its starting cost. A call costs one plus its number of external
probes. The construction below preserves the full sequence of calls, so calls
with identical costs but different nondeterministic choices remain distinct.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBuckets

variable {Call : Type*}

theorem cost_eq_length_add_probes (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = xs.length + probeCount probes xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [cost, ih, List.length_cons, probeCount]; omega

end RAMBuckets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMFinite
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite path counts for burst RAMs

The fuel bound makes the event history of an individual call finite. The
charge for starting a call also bounds the number of calls in an accepting
execution. These two bounds suffice even when the set of private machine
configurations is infinite. Fixing all shared bits leaves an independent
choice of a valid report list at each site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- Every locally replayed call obeys its own instruction bound. -/
theorem localSegment_event_bound {P : Program w C} {fuel s rs}
    (h : LocalSegment P fuel s rs) : ∀ r ∈ rs, r.events.length < fuel := by
  induction rs generalizing s with
  | nil => simp
  | cons a rs ih =>
    cases s with
    | none => contradiction
    | some s =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact h.1.length_lt
      · exact ih h.2 _ hmem

end BurstRAM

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOrdinalFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses of complete ordinal scans

Read and write bounds verified on individual source calls are preserved
when the calls run consecutively. The resulting bounds allow the online
dispatcher to replay a pass after changing its own control words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OrdinalRun

open BurstRAM SourceTransport

variable {w : ℕ} {Q : Type*}

/-- The report list records every successor cursor in visit order. -/
theorem successors (P : BurstRAM.Program w Q) (fuel : ℕ) (cursor : ℕ → Word w) (N : ℕ)
    (advance : ∀ j < N, ∀ m bits rep, execute P fuel (P.start (cursor j)) m bits = some rep →
      rep.result = some (cursor (j+1)))
    (j : ℕ) (bs : List (List Bool)) (m : Memory w) (rs : List (Report w))
    (size : j+bs.length ≤ N) (run : runSegment P fuel (some (cursor j)) m bs = some rs) :
    rs.map Report.result = (List.range' (j+1) bs.length).map (fun l => some (cursor l)) := by
  induction bs generalizing j m rs with
  | nil => change some [] = some rs at run; cases Option.some.inj run; rfl
  | cons b bs ih =>
    cases h : execute P fuel (P.start (cursor j)) m b with
    | none => simp [runSegment,h] at run
    | some rep =>
      have hj : j<N := by rw [List.length_cons] at size; omega
      have inc := advance j hj m b rep h
      simp only [runSegment,h,inc,Option.map_eq_some_iff] at run
      obtain ⟨tail,rt,rfl⟩ := run
      have last := ih (j+1) _ tail (by rw [List.length_cons] at size; omega) rt
      simp only [List.map_cons,List.length_cons,List.range'_succ,inc,last]

end CompressorRecords.OrdinalRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandGather
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gathering the two rectangular shrink demands in motif order

The AB and CD rectangles may use different strides. Each visit reads one
cell of each rectangle and writes both values into the next dense demand
row. The output is disjoint from both sources. Source padding is never read.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandGather

open BurstRAM BurstRAM.PrivateRAM

variable {w B Q : ℕ} {p : Fin 6 → Word w}

/-- Each physical read address belongs to its live input rectangle. -/
theorem source_range (L : Layout B Q p) {i : ℕ} (hi : i < B*Q) (s a : Fin 6)
    (stride : Q ≤ (p s).val) (fit : (p a).val+B*(p s).val ≤ 2^w)
    (apart : (p a).val+B*(p s).val ≤ (p 5).val ∨ (p 5).val+2*(B*Q) ≤ (p a).val) :
    (p a).val ≤ (src p (word i) s a).val ∧ (src p (word i) s a).val < (p a).val+B*(p s).val := by
  rw [(source_bounds L hi s a stride fit apart).1]
  have hq : 0 < Q := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hi
  have h := packed_lt ((Nat.div_lt_iff_lt_mul hq).mpr hi) ((Nat.mod_lt i hq).trans_le stride)
  unfold sourceCell
  omega

end CompressorRecords.ShrinkDemandGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed planner operands for the motif worker

The four physical address formulas are supplied by the level planner. Every
remaining operand is the reduction of a fixed natural coefficient. The word
reader determines the width by doubling a one-bit mask until it vanishes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM PhaseRecipe MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n t w : ℕ}

private theorem evalDemand (order : Fin d ≃ D) (p : D → ℚ) (scale : ℕ) (pub : Fin 5 → BurstRAM.Word w)
    (state : BurstRAM.Word w) (m : Memory w) (i : Fin (d+1)) :
    (demandLiterals order p scale i).eval pub state m = DemandPreparation.publicWords order p scale w i := by
  cases i using Fin.lastCases <;> simp [demandLiterals,DemandPreparation.publicWords,Expr.eval]

private theorem evalGrid (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ)
    (pub : Fin 5 → BurstRAM.Word w) (state : BurstRAM.Word w) (m : Memory w) (i : Fin (t*d*3)) :
    (gridLiterals order p rows i).eval pub state m = GridRAM.coefficients order p rows i := by
  unfold gridLiterals GridRAM.coefficients
  dsimp only [Expr.eval]
  split <;> first | rfl | (split <;> rfl)

theorem eval_motifExprs (order : Fin d ≃ D) (supply : Fin n ≃ S) (head : Fin 4 → Expr)
    (pub : Fin 5 → BurstRAM.Word w) (state : BurstRAM.Word w) (m : Memory w) :
    (fun i => (motifExprs B order supply head i).eval pub state m) =
      motifData B order supply w (fun j => (head j).eval pub state m) := by
  funext i
  change ((Fin.append head (Fin.append (Fin.append (demandLiterals order p 1)
    (gridLiterals order p (DemandGridRAM.fixedRows B))) (Fin.append (demandLiterals order p B.scale)
      (fun i => Expr.lit (MotifAdmission.weight q (supply i) * B.radius.den^2))))) i).eval pub state m =
    (Fin.append (fun j => (head j).eval pub state m)
      (Fin.append (Fin.append (DemandPreparation.publicWords order p 1 w)
        (GridRAM.coefficients order p (DemandGridRAM.fixedRows B)))
        (Fin.append (DemandPreparation.publicWords order p B.scale w)
          (fun j => Fin.ofNat (2^w) (MotifAdmission.weight q (supply j) * B.radius.den^2))))) i
  cases i using Fin.addCases with
  | left i => simp
  | right i =>
    simp only [Fin.append_right]
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      cases i using Fin.addCases <;> simp [evalDemand,evalGrid]
    | right i =>
      simp only [Fin.append_right]
      cases i using Fin.addCases <;> simp [evalDemand,Expr.eval]

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online row planners for the shrinking motif gather and selection

Both phases visit one row per CD occurrence. The packed AB width and offset
rectangles precede the dense pair array, followed by the selected term rows.
The sorted CD widths occupy the second half of the sorted-width rectangle.
The planner obtains its shape scalars and allocation heads from level expressions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermRecipe

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe Compression Compression.PackingData MotifConversion MotifGrid MotifBlocks
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.Compression.PackingData (pieces_arithmetic)

variable (a stride : ℕ) (I : Inputs)

variable {k : Type*} [_root_.Field k] {H' : ℝ} (F : FixedBlock k ShrinkMotif.demandSource ShrinkMotif.demandTarget
  ShrinkMotif.supply (realWidths ShrinkMotif.demandMass) (realWidths ShrinkMotif.supplyMass) (31/16) H')
variable (supply : Fin 8 ≃ Bool × Fin 4)

variable {a} {g w : ℕ} (X : State a (packingLaneBits a g))

variable (pub : Fin 5 → BurstRAM.Word w) (state : BurstRAM.Word w) (mem : Memory w)

variable {sorted : Fin 5 → BurstRAM.Word w} {abStart : ℕ} (h : Describes I X pub state mem sorted abStart)
local notation "ev" => Expr.eval pub state mem

include h in
theorem gather_bank (prefixHead : ℕ) (total : BurstRAM.Word w) :
    (fun i => ev (gatherOperands a I i)) = ShrinkTermInputs.operands
      (BundlePrefixGraph.prefixPublic sorted (B X) (2^a) (Shrink.colors a) prefixHead true)
      (DemandWidths.packedPublic total (B X) (ranks a) abStart)
      ((abStart+2*M X : ℕ) : BurstRAM.Word w) := by
  have cd : ev (cdStart a I) = (((sorted 4).val+B X*(sorted 3).val : ℕ) : BurstRAM.Word w) := by
    change ev I.sortedWidth + ev (bundles a I)*ev I.sortedStride = _
    simp [h.sortedWidth,h.sortedStride,eval_bundles I X pub state mem h]
  funext i
  fin_cases i <;> first | exact cd | exact eval_dense I X pub state mem h | exact h.sortedStride | exact h.abHead | rfl

include h in
theorem term_bank :
    (fun i => ev (TermWorker.motifExprs F finTwoEquiv supply (termHeads a stride I) i)) =
      TermWorker.motifData F finTwoEquiv supply w
        ![((abStart+2*M X : ℕ) : BurstRAM.Word w),2,((abStart+2*M X+2*M X : ℕ) : BurstRAM.Word w),stride] := by
  rw [TermWorker.eval_motifExprs]
  congr 1
  funext i
  fin_cases i <;> first | exact eval_dense I X pub state mem h | exact eval_term I X pub state mem h | rfl

end CompressorRecords.ShrinkTermRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological publication of selected compressor level headers

The input header of each substep begins in terminal format. The first visit
relabels it in place using the selected pass. The second visit computes the
output state's terminal scalars. The third visits the new header and writes
its incidence and table pointers using the initial level's capacities.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockHeaderRun

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe DescriptorSpace LevelFields
open scoped Fin.CommRing

variable {w a b : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

variable (v : SelectedLevel B f hf)

/-- All completed earlier levels and the schedule directory keep their exact
word values throughout this three-visit substep. -/
theorem Substep.before {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    {m : Memory w} (run : Substep v L i j six m) (next : i.val+1 = j.val) (x : ℕ)
    (hx : x < levelStart L i) : finalMemory v L i j m x = m x := by
  have le := levelStart_mono L (show i.val ≤ j.val by omega)
  exact run.outside x (.inl hx) (.inl (by omega)) (.inl (by omega))

end CompressorRecords.BlockHeaderRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScriptWindow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Embedding a contiguous native substep in the fixed block program

A window identifies each occurrence by its ordinal inside the complete
static block. Equal worker tables can occur many times. An indexed map
of a chronological source walk retains this distinction while keeping
the original input memories, tapes and reports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule

namespace BlockPlanner

namespace Window

variable {A : Script} {visits : List Visit} (W : Window A visits)

theorem index_val (i : Fin visits.length) : (W.index i).val = A.initial.length + W.before.length + i.val := by
  change A.initial.length+(W.before.length+i.val) = _; omega

end Window
end BlockPlanner

namespace SourceOnline.Visit

variable {A : BlockPlanner.Script} {w : ℕ}

theorem ofWorker_runs (j : Fin A.size) (W : Pass) (hw : A.catalog j = W) (fuel : ℕ) (start stop : Word w)
    (params : Fin W.params → Word w) (choices : List (List Bool)) (m : Memory w) (rs : List (Report w)) :
    (ofWorker j W hw fuel start stop params choices).Runs m rs ↔
      runSegment (W.table.instantiate w params).program fuel (some start) m choices = some rs := by
  subst W; rfl

end SourceOnline.Visit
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
-- module Solutions.OAIQ684.VPVNP_CompressorOrdinalProgress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guard progress and work of a native packet

An ordered list of successful cursor returns determines the guard
progress needed to replay that packet in the online dispatcher. The
same report list also determines its calls-plus-probes charge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem Progress.ofOrdinals (stop start count : ℕ) (fits : stop < 2^w) (endAt : start+count = stop)
    (rs : List (Report w))
    (returns : rs.map Report.result = (List.range' (start+1) count).map (fun j : ℕ => some (j : Word w))) :
    Progress (stop : Word w) (start : Word w) rs := by
  induction count generalizing start rs with
  | zero =>
    have hz : rs = [] := List.map_eq_nil_iff.mp returns
    rw [hz]
    apply Progress.done
    rw [show start = stop by omega]
  | succ n ih =>
    cases rs with
    | nil => simp [List.range'_succ] at returns
    | cons r rs =>
      simp only [List.map_cons,List.range'_succ,List.cons.injEq] at returns
      have hs : start < stop := by omega
      refine Progress.next ?_ returns.1 (ih (start+1) (by omega) rs returns.2)
      change start % (2^w) < stop % (2^w)
      rwa [Nat.mod_eq_of_lt (hs.trans fits),Nat.mod_eq_of_lt fits]

theorem packet_cost (rs : List (Report w)) :
    RAMBuckets.cost Report.probes rs = rs.length+countProbes (eventLog rs) := by
  rw [RAMBuckets.cost_eq_length_add_probes]
  congr 1
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change r.probes + RAMBuckets.probeCount Report.probes rs = countProbes (r.events ++ eventLog rs)
    rw [ih]
    rw [Greedy.probes_append]; rfl

end CompressorRecords.SourceOnline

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
-- module Solutions.OAIQ684.VPVNP_CompressorSourceGroups
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joining contiguous groups of online descriptor packets

Each group retains the actual execution on the raw memory, the event footprint and
clock bounds, and the recipe evaluation at the packet's live ordinal. Groups are
joined at the exact post-memory of their predecessors, shifting the ordinal by the
number of preceding visits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM BlockPlanner DescriptorSpace

variable {w : ℕ}

namespace Group

variable {A : Script} {L : Layout} {base : Word w} {cap ordinal total : ℕ}
variable {m : Memory w} {ps qs : List (Packet A w)}

theorem singleton (p : Packet A w) (hin : p.input=m) (run : p.stage.Runs p.input p.reports)
    (checked : Checked A L cap p) (prepared : Prepared A L base ordinal total p) :
    Group A L base cap ordinal total m [p] := by
  refine ⟨⟨hin,run,trivial⟩,by simpa using checked,?_⟩
  intro i
  fin_cases i
  simpa using prepared

end Group
end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWindowPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem ordinal_index (j : Fin visits.length) : ordinal (A:=A) t (W.index j) =
    A.initial.length+t*A.block.length+(W.position j).val := by
  simp only [ordinal,index,Fin.val_natAdd,Nat.add_sub_cancel_left]

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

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
-- module Solutions.OAIQ684.VPVNP_CompressorSourceCalendarEntry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The level header seen by a repeated online recipe

At a live calendar ordinal the row counter and pitch identify the first
level of the current block. Writing the recipe tag preserves that pitch
and all source data in the level arena.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM BlockPlanner Schedule DescriptorSpace SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "g" => arity A.catalog
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0

theorem calendar_entry (arityFit : g = L.shape.arity) (baseFit : base.val = L.base) (fit : H < 2^w)
    (m : Memory w) (j : Fin A.size) (block : ℕ)
    (level : (Online.calendar A.plan).level (m (pt).ordinal.val).val = block)
    (total : (m (pt).rows.val).val = directoryRows L)
    (pitch : m ((pt).directory-1).val = (levelWords L : Word w)) :
    let pre := Online.calendarMemory (d := A.size) pt m j
    LevelFields.Entry L (A.levelsPerBlock*block) (pt).data (A.recipeState base m) pre ∧ Agree (H ≤ ·) m pre := by
  intro pre
  have top : H = base.val+(11+g)+directoryRows L*(g+3) := by
    simp only [levelStart,levelsBase,directoryBase,plannerTag,frameBase,Nat.zero_mul,Nat.add_zero,baseFit,arityFit]
    omega
  have dirRoom : base.val+(11+g) < 2^w := by omega
  obtain ⟨tagAt,_,_,dirAt,_⟩ := field_addresses g base dirRoom
  have dir : (pt).data 1 = (directoryBase L : Word w) := by
    apply Fin.ext
    change (pt).directory.val = (directoryBase L)%(2^w)
    have head : directoryBase L = base.val+(11+g) := by unfold directoryBase plannerTag frameBase; omega
    rw [dirAt,head,Nat.mod_eq_of_lt dirRoom]
  have rows : m ((pt).data 3).val = (directoryRows L : Word w) := by
    apply Fin.ext
    rw [Fin.val_natCast,← total,Nat.mod_eq_of_lt (m (pt).rows.val).isLt]; rfl
  have original := LevelFields.eval_calendar_entry (Online.calendar A.plan) (pt).data m L dir
    (show (Online.calendar A.plan).rowPitch = L.shape.arity+3 from congrArg (·+3) arityFit) rows pitch
  have first : (Online.calendar A.plan).levelsPerBlock * (Online.calendar A.plan).level (m ((pt).data 2).val).val =
      A.levelsPerBlock*block := congrArg (A.levelsPerBlock*·) level
  rw [first] at original
  have gapVal : ((pt).directory-1).val = base.val+(10+g) := by
    have one : (1 : Word w).val = 1 := by
      change 1 % (2^w) = 1
      exact Nat.mod_eq_of_lt (show 1 < 2^w by omega)
    have le : (1 : Word w) ≤ (pt).directory := Fin.le_def.mpr (by rw [one,dirAt]; omega)
    rw [Fin.sub_val_of_le le,dirAt,one]; omega
  have tagNe : ((pt).directory-1).val ≠ (pt).tag.val := by omega
  refine ⟨⟨original.pointer,?_⟩,fun x hx => ?_⟩
  · change writeMemory m (pt).tag _ ((pt).directory-1).val = _
    rw [writeMemory,ite_eq_right tagNe]; exact pitch
  · change m x = writeMemory m (pt).tag _ x
    rw [writeMemory,ite_eq_right (by omega : x ≠ (pt).tag.val)]

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHeaderReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Published level fields read by the shrinking calendar recipes

The old site, degree and residual-lane counts, the six incidence heads
and the first scratch pointer are read from the actual level header.
Agreement on the shared data region transports these values through the
scheduler's launch.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHeaderReads

open BurstRAM BlockPlanner Compression DescriptorSpace ShrinkBlockInputs SourceTransport
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (L : Layout) (first : ℕ)

local notation "here" => levelStart L (first+i.val)

variable {i X T start L first}

theorem Header.keep {before after : Memory w} (h : Header i X T start L first before)
    (same : Agree (levelStart L 0 ≤ ·) before after) : Header i X T start L first after := by
  have lo : levelStart L 0 ≤ here := levelStart_mono L (Nat.zero_le _)
  have field (n : ℕ) : after (here+n) = before (here+n) := (same _ (by omega)).symm
  exact ⟨h.room,(field 0).trans h.vertices,(field 1).trans h.degree,(field 2).trans h.lanes,
    (field 3).trans h.residual,fun c => (field _).trans (h.incidence c),(field 60).trans h.scratch⟩

end CompressorRecords.ShrinkHeaderReads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGreedyHeaderValues
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The greedy workers' physical input header after a shrinking substep

The three header calls publish the selected input scalars, initialize_ the
next level and publish its array heads. The old incidence heads, table-zero
pointer and pitch lie outside those writes. All fields used by the shrinking
planner lie strictly below its first scratch address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkGreedyHeaderValues

open BurstRAM Compression DescriptorSpace BlockHeaderRun ShrinkBlockInputs
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
  (B : S.Templates) (i : Fin S.steps) {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g))
  (T : IncidenceDirectory w)

variable {i X T} {L : Layout} {first start : ℕ} {pub : Fin 5 → Word w} {st : Word w}
  {m m' : Memory w}

theorem Header.keep_below (h : Header i X T L first start pub st m)
    (same : ∀ x < start, m' x = m x) : Header i X T L first start pub st m' :=
  ⟨h.raw.keep_below h.fieldsBelow same, ⟨h.entry.pointer,(same _ h.pitchBelow).trans h.entry.pitch⟩,
    h.fieldsBelow,h.pitchBelow,h.strideFits⟩

variable (f : B.Entry → R) (hf : B.IsSolution f) (i X) (sel : SelectedScore.Selection B X)
  (tape : List Bool) (base : Word w) (positions blocks : ℕ)
local notation "lay" => BlockProgram.layout B base.val positions blocks
local notation "v" => PairSimulation.TraversalRows.shrinkLevel B f hf i X sel tape

/-- Read the actual old heads through the relabel/advance/publication call
sequence, using its published input fields and its three write intervals. -/
theorem post_header (T : IncidenceDirectory w) (first : ℕ) (old new : Fin (lay).levels)
    (hOld : old.val = first+i.val) (hNew : new.val = old.val+1) (m : Memory w)
    (run : Substep v lay old new (by change 6 ≤ 54; decide) m)
    (fit : endAddress lay < 2^w) (pub : Fin 5 → Word w) (st : Word w)
    (entry : LevelFields.Entry lay first pub st m) (pitch : (pub 1-1).val < levelStart lay old)
    (heads : ∀ c : Fin 6, m (incidenceHead lay old c) = T.column c)
    (scratch : m (tableHead lay old (0 : Fin 6)) = (tableBase lay old (0 : Fin 6) : Word w)) :
    Header i X T lay first (tableBase lay old (0 : Fin 6)) pub st (finalMemory v lay old new m) := by
  let here := levelStart lay old
  let next := levelStart lay new
  let post := finalMemory v lay old new m
  have sz : (lay).shape.scalarFields = 54 := rfl
  have ts : (lay).shape.tables = 6 := rfl
  have words : 66 ≤ levelWords lay := by simp only [levelWords,levelHeaderWords,sz,ts]; omega
  have step : next = here+levelWords lay := by simp [here,next,hNew,levelStart,Nat.succ_mul,Nat.add_assoc]
  have fitNext : next < 2^w := by
    change levelStart lay new < _; rw [hNew]; exact level_room lay fit old
  have room : here+60 < 2^w := by omega
  have fieldBelow : here+60 < tableBase lay old (0 : Fin 6) := by
    simp only [tableBase,arrayBase,incidenceStart,levelHeaderWords,sz,ts,Fin.val_zero,Nat.zero_mul,Nat.add_zero]
    change here+60 < here+66+6*slotCapacity lay
    omega
  have keep (j : ℕ) (lo : 6 ≤ j) (hi : j ≤ 60) : post (here+j) = m (here+j) := by
    apply run.outside
    · right; change here+6 ≤ here+j; omega
    · left; change here+j < next; omega
    · left; change here+j < next+(lay).shape.scalarFields; omega
  have hpitch : post (pub 1-1).val = m (pub 1-1).val := by
    change (pub 1-1).val < here at pitch
    apply run.outside
    · exact .inl pitch
    · left; change (pub 1-1).val < next; omega
    · left; change (pub 1-1).val < next+(lay).shape.scalarFields; omega
  refine ⟨?_,⟨entry.pointer,hpitch.trans entry.pitch⟩,hOld ▸ fieldBelow,?_,by omega⟩
  · have now := run.input
    refine ⟨hOld ▸ room,hOld ▸ now.vertices,hOld ▸ now.degree,hOld ▸ now.lanes,
      hOld ▸ now.residual,?_,?_⟩
    · intro c
      rw [← hOld]
      apply (keep (54+c.val) (by omega) (by have := c.isLt; omega)).trans
      simpa only [incidenceHead,sz,here,Nat.add_assoc] using heads c
    · rw [← hOld]
      apply (keep 60 (by decide) le_rfl).trans
      simpa only [tableHead,sz,Fin.val_zero,Nat.add_zero,Nat.add_assoc] using scratch
  · change (pub 1-1).val < here at pitch
    omega

end CompressorRecords.ShrinkGreedyHeaderValues

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePrepared
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the eleven dense shrinking visits in the repeated block

The level header and table-zero pointer are read in each packet's actual
input memory. The greedy pass and preceding dense workers preserve these
cells, the scheduler row count, and the pitch below the scratch allocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBundlePackets

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (exponent i) (packingLaneBits (exponent i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (base : Word w) (positions blocks t : ℕ)
local notation "script₀" => BlockProgram.script B

theorem startOrdinal_eq : startOrdinal B i t =
    (script₀).initial.length+t*(script₀).block.length+(BlockIndex.earlier B i).length+9 := by
  simp only [startOrdinal,window,List.length_append,Nat.add_assoc]
  rfl

end CompressorRecords.ShrinkBundlePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGatherDispatch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dispatching the shrinking width gather

The finite width worker reads only its two sorted rectangles. Its
writes stay within the dense demand pairs. The same reports can thus
be replayed after the online scheduler has prepared the active frame.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandGather

open BurstRAM Schedule OrdinalRun SourceTransport
open scoped Fin.CommRing

variable {B Q w : ℕ} (p : Fin 6 → Word w) (L : Layout B Q p)

include L in
private theorem row_footprint {j : ℕ} (hj : j < B*Q) (mem : Memory w) :
    Reads (ReadRegion B p) (visits p (j : Word w) mem).events ∧
      Writes (WriteRegion B Q p) (visits p (j : Word w) mem).events := by
  obtain ⟨dst,dst'⟩ := dest_bounds L hj
  change (ShrinkDemandGather.dst p (j : Word w)).val = _ at dst
  change (ShrinkDemandGather.dst p (j : Word w)+1).val = _ at dst'
  have ab := source_range L hj 1 3 L.abStride L.abFit L.abApart
  have cd := source_range L hj 2 4 L.cdStride L.cdFit L.cdApart
  constructor
  · intro a v h
    simp [visits] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl ab
    · exact .inr cd
  · intro a v h
    simp [visits] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · unfold WriteRegion; rw [dst]; omega
    · unfold WriteRegion; rw [dst']; omega

variable {cap : ℕ} (hcap : cost < cap) (mem : Memory w) (rs : List (Report w))
variable (run : runSegment (program p) cap (some 0) mem (List.replicate (B*Q) []) = some rs)

include L hcap run

/-- All reads can be transported across control-memory changes. All writes
are confined to the dense output even for the last pair. -/
theorem footprints : Reads (ReadRegion B p) (eventLog rs) ∧ Writes (WriteRegion B Q p) (eventLog rs) := by
  let cursor (i : ℕ) : Word w := i
  apply OrdinalRun.footprint (program p) cap cursor (B*Q) (fun _ _ => True) _ _ _ 0 _ mem rs (by simp) trivial run
  intro j hj m _ bits r h
  have eqn := (execute_prefix_unique (visit_run p (j : Word w) m hcap)
    (show execute (program p) cap ((program p).start (j : Word w)) m ([] ++ bits) = some r from h)).2
  subst r
  obtain ⟨rd,wr⟩ := row_footprint p L hj m
  exact ⟨by simp [cursor,visits_result],trivial,rd,wr⟩

end CompressorRecords.ShrinkDemandGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHeaderGreedyTapes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Branch tapes in the shrinking header and greedy visits

For a successful native call the supplied branch tape equals the choice
bits in its report. The three header visits and six greedy visits all
produce empty tapes, including the indirect operand readers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkHeaderGreedyPackets

open BurstRAM Compression BlockHeaderRun SourceOnline DescriptorSpace BlockPlanner

variable {w : ℕ}

private theorem segment_empty {C : Type*} {P : BurstRAM.Program w C} {fuel count : ℕ} {s : Option (Word w)}
    {m : Memory w} {rs : List (Report w)}
    (run : runSegment P fuel s m (List.replicate count []) = some rs) (r : Report w) (hr : r ∈ rs) :
    choiceBits r.events = [] := by
  have h : choiceBits r.events ∈ branchPaths rs := List.mem_map_of_mem hr
  rw [(runSegment_iff ..).mp run |>.2.2] at h
  exact (List.mem_replicate.mp h).2

/-- All reports of the six native greedy visits have empty branch paths. -/
theorem greedy_reports_empty {a g origin : ℕ} {X : GreedyArena.ShrinkingState a g}
    {T : IncidenceDirectory w} {m : Memory w} (run : GreedyArena.Run X T origin m)
    (r : Report w) (hr : r ∈ run.reports) : choiceBits r.events = [] := by
  simp only [GreedyArena.Run.reports,List.mem_append] at hr
  rcases hr with (((proj|prep)|read)|off)|tag
  · exact (run.projection.work r proj).2.2
  · exact segment_empty run.color.prepRun r prep
  · exact segment_empty run.color.readRun r read
  · exact segment_empty run.offsets.prepRun r off
  · exact segment_empty run.offsets.readRun r tag

private theorem packet_runs {A : Script} {m : Memory w} {ps : List (SourceOnline.Packet A w)}
    (chron : SourceWalk.Chronological Visit.Runs m ps) {p : SourceOnline.Packet A w} (hp : p ∈ ps) :
    p.stage.Runs p.input p.reports := by
  induction ps generalizing m with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact chron.2.1
    · exact ih chron.2.2 hp

/-- In any chronological packetization of these actual source reports, every
individual call consumes an empty branch tape. -/
theorem empty_choices {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
    {B : S.Templates} {f : B.Entry → R} {hf : B.IsSolution f} (v : SelectedLevel B f hf)
    {L : Layout} {old new : Fin L.levels} {m : Memory w} {six : 6 ≤ L.shape.scalarFields}
    (sub : Substep v L old new six m)
    {a g origin : ℕ} {X : GreedyArena.ShrinkingState a g} {T : IncidenceDirectory w} {start : Memory w}
    (run : GreedyArena.Run X T origin start) {A : Script} {ps : List (SourceOnline.Packet A w)}
    (chron : SourceWalk.Chronological Visit.Runs m ps)
    (logs : ps.flatMap SourceWalk.Packet.reports = reports v L old new m ++ run.reports) :
    ∀ p ∈ ps, ∀ b ∈ p.stage.choices, b = [] := by
  intro p hp b hb
  have actual := packet_runs chron hp
  rw [← ((runSegment_iff ..).mp actual).2.2] at hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  have mem : r ∈ ps.flatMap SourceWalk.Packet.reports := List.mem_flatMap.mpr ⟨p,hp,hr⟩
  rw [logs] at mem
  rcases List.mem_append.mp mem with head|tail
  · simp only [reports,List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl|rfl|rfl
    · exact (execute_spec sub.relabel.1).2.2
    · exact (execute_spec sub.advance.1).2.2
    · exact sub.heads.cost.2.2
  · exact greedy_reports_empty run r tail

end CompressorRecords.ShrinkHeaderGreedyPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHeaderGreedyWindow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The nine initial visits in each shrinking substep

The three header workers and six greedy workers occupy a contiguous window
of the full native block. The static phase and the repeated calendar ordinal
are recovered from the lengths of the actual preceding substeps.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHeaderGreedyPackets

open Compression BlockPlanner DescriptorSpace

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

theorem visits_length : (visits B i).length = 9 := rfl

end CompressorRecords.ShrinkHeaderGreedyPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses accessed by a native term-worker pass

The two demand scans use the current input row. The payload reader probes the
repetition count just stored in the second descriptor header. All stores land
in the current descriptor. These event-level bounds let the same choices run
after a change to the scheduler's control memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker.Footprint

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM PrimedCounter SourceTransport
open MotifGrid MotifBlocks MotifConversion MotifSelector TermRecordScan
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (addr_words)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (grid_words)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (rep_words)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (payload_words)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (prelude_exec)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (fixedPrefix)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (head_left)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (head_rep)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (payload_head)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (outRange)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (gridCode)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (gridWords)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (payloadCode)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (payloadWords)

variable {w d n g r k : ℕ}

variable {K : Type*}
  [_root_.Field K]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock K a b P (realWidths p) (realWidths q) H H')
variable (order : Fin d ≃ D) (supply : Fin n ≃ S)

variable {m : ℕ}

/-- With the paper's strided layout, every successful segment reads between
the first demand cell and the end of the descriptor arena. Its writes are
confined to that arena, including for a partial pass starting at a later row. -/
theorem strided_segment (src dst srcStride termStride : ℕ) (hd : d ≤ srcStride) (hn : 2+n ≤ termStride)
    (sep : src+m*srcStride ≤ dst) (fit : dst+m*termStride < 2^w)
    (start cap : ℕ) (mem : Memory w) (bs : List (List Bool)) (rs : List (Report w))
    (size : start+bs.length ≤ m)
    (run : runSegment (program B order supply ![src,srcStride,dst,termStride]) cap
      (some (start : BurstRAM.Word w)) mem bs = some rs) :
    Reads (fun x => src ≤ x ∧ x < dst+m*termStride) (eventLog rs) ∧
      Writes (fun x => dst ≤ x ∧ x < dst+m*termStride) (eventLog rs) := by
  let L := strided m d n w src dst srcStride termStride hd hn sep fit
  have stops (i : Fin m) (stride : ℕ) : i.val*stride+stride ≤ m*stride := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right stride (Nat.succ_le_of_lt i.isLt)
  have s (i : Fin m) : (L.source i).val = src+i.val*srcStride := by
    exact Nat.mod_eq_of_lt (by have := stops i srcStride; omega)
  have t (i : Fin m) : (L.base i).val = dst+i.val*termStride := by
    exact Nat.mod_eq_of_lt (by have := stops i termStride; omega)
  apply segment B order supply L _ (addresses_strided src dst srcStride termStride hd hn sep fit)
    _ _ _ _ _ start cap mem bs rs size run
  · intro i x lo hi
    rw [s] at lo hi
    have := stops i srcStride
    exact ⟨by omega,by omega⟩
  · intro i
    rw [t]
    have := stops i termStride
    exact ⟨by omega,by omega⟩
  · intro i x lo hi
    rw [t] at lo hi
    have := stops i termStride
    exact ⟨by omega,by omega⟩

end CompressorRecords.TermWorker.Footprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two term-selection packets in the shrinking block calendar

The ordered packets correspond to the actual gather and selection visits
of the block planner. Each packet records the source program, complete
branch tapes, successor ordinals, and external read and write bounds.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermPackets

open BurstRAM BlockPlanner Compression ShrinkBlockInputs ShrinkInput PhaseRecipe SourceTransport
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps) (origin : Expr)

variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (s : X.ShrinkSelection B.shrink)
local notation "N" => ShrinkTermInputs.motifCount X
local notation "H" => ShrinkTermSelection.bundles X
local notation "Q" => ShrinkTermSelection.ranks (a i)
local notation "src" => demandHead (w := w) X start
local notation "dst" => termHead (w := w) X start

theorem gathered_packet (cap : ℕ) (hcap : ShrinkDemandGather.cost < cap) (room : termEnd X start 10 < 2^w)
    (mem : Memory w) (rs : List (Report w)) (hg : ShrinkDemandGather.Gathered H Q (pairBank X T start) cap mem rs) :
    PacketRun B i origin X T start s cap .gather mem rs := by
  have layout := (termLayout X T start 10 room).1
  let P := ShrinkDemandGather.program (pairBank X T start)
  let cursor (j : ℕ) : Word w := j
  have inc (j : ℕ) (_ : j < H*Q) (m : Memory w) (bits : List Bool) (r : Report w)
      (h : execute P cap (P.start (cursor j)) m bits = some r) : r.result = some (cursor (j+1)) := by
    have he := (execute_prefix_unique (suffix := bits) (ShrinkDemandGather.visit_run (pairBank X T start) (cursor j) m hcap) h).2
    rw [← he,ShrinkDemandGather.visits_result]; simp [cursor]
  have ord := OrdinalRun.successors P cap cursor (H*Q) inc 0 (List.replicate (H*Q) []) mem rs (by simp) hg.run
  obtain ⟨rd,wr⟩ := ShrinkDemandGather.footprints _ layout hcap mem rs hg.run
  exact ⟨hg.run,rd,wr,by simpa only [List.length_replicate,ShrinkTermSelection.motifCount_eq] using ord,
    ((runSegment_iff ..).mp hg.run).2.2,hg.count.trans (ShrinkTermSelection.motifCount_eq X).symm,
    by rw [hg.probes,ShrinkTermSelection.motifCount_eq]; change 4*(H*Q) ≤ (H*Q)*4; omega⟩

set_option maxHeartbeats 1200000 in
theorem selected_packet (cap : ℕ) (room : termEnd X start 10 < 2^w)
    (mem : Memory w) (rs : List (Report w))
    (h : ShrinkTermSelection.Written B.shrink X src dst 10 cap s mem rs) :
    PacketRun B i origin X T start s cap .select mem rs := by
  obtain ⟨_,_,sep,fit⟩ := termLayout X T start 10 room
  let L := ShrinkTermInputs.termRows X src dst 10 le_rfl sep fit
  let addr := ShrinkTermSelection.addr src dst 10
  let P := ShrinkTermSelection.termProgram B.shrink src dst 10
  let cursor (j : ℕ) : Word w := j
  let bits := List.ofFn (ShrinkTermSelection.tapes B.shrink X s w)
  have hw : TermWorker.Addresses L addr := TermWorker.addresses_strided (n := 8) _ _ _ _ le_rfl le_rfl sep fit
  have inc (j : ℕ) (hj : j<N) (m : Memory w) (bs : List Bool) (r : Report w)
      (hr : execute P cap (P.start (cursor j)) m bs = some r) : r.result = some (cursor (j+1)) := by
    let l : Fin N := ⟨j,hj⟩
    have hs := (hw l).1.symm ▸ L.sourceFits l
    have hd := (hw l).2.symm ▸ L.termFits l
    have hh := (TermWorker.Footprint.call B.shrink finTwoEquiv SelectedScore.supplyOrder.entries addr
      (cursor j) m cap bs r hs hd hr).1
    simpa only [cursor,Nat.cast_add,Nat.cast_one] using hh
  have len : bits.length = N := List.length_ofFn
  have ord := OrdinalRun.successors P cap cursor N inc 0 bits mem rs (by omega) h.run
  obtain ⟨rd,wr⟩ := TermWorker.Footprint.strided_segment B.shrink finTwoEquiv SelectedScore.supplyOrder.entries
    (src).val (dst).val 2 10 le_rfl le_rfl sep fit 0 cap mem bits rs (by omega) h.run
  exact ⟨h.run,rd,wr,by simpa only [len] using ord,h.branches,h.count,h.probes⟩

end CompressorRecords.ShrinkTermPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermPacketBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Work and data-arena bounds of the shrinking term packets

Both packets can be replayed under the online calendar. Every cursor
increment occurs before the exclusive motif stop. Their reads and
writes stay within the current shrinking arena, and each report obeys
the source instruction cap.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermPackets

open BurstRAM BlockPlanner Compression ShrinkBlockInputs ShrinkInput SourceOnline SourceTransport
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates} {i : Fin S.steps} {origin : PhaseRecipe.Expr}
variable {g w : ℕ} {X : State (a i) (packingLaneBits (a i) g)} {T : IncidenceDirectory w} {start cap : ℕ}
variable {s : X.ShrinkSelection B.shrink} {j : Stage} {m : Memory w} {rs : List (Report w)}

local notation "N" => ShrinkTermInputs.motifCount X
local notation "Z" => ShrinkInput.plan X start
local notation "q" => ShrinkRankSpace.Shape.collectBank (ShrinkInput.plan X start) w
local notation "W" => widthBase X start
local notation "K" => ShrinkTermSelection.bundles X*ShrinkTermSelection.ranks (a i)

/-- The two source rows already have the cursor progress, private cap and
external charge needed to construct their linked online rows. -/
theorem PacketRun.bounds (h : PacketRun B i origin X T start s cap j m rs) (stopFits : N < 2^w) :
    Progress (N : Word w) 0 rs ∧ (∀ r ∈ rs, r.events.length < cap) ∧
      RAMBuckets.cost Report.probes rs ≤ N * (1+probeRate B j) := by
  have he := Progress.ofOrdinals N 0 N stopFits (Nat.zero_add _) rs h.cursors
  have work := localSegment_event_bound ((runSegment_iff ..).mp h.run).1
  refine ⟨he,work,?_⟩
  rw [packet_cost,h.count,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_left h.probes N

/-- A data replay needs agreement only inside the allocated shrinking
level. In particular all locations before the level's start are excluded. -/
theorem PacketRun.arena (h : PacketRun B i origin X T start s cap j m rs)
    (room : termEnd X start 10 < 2^w) :
    Reads (fun x => start ≤ x ∧ x < termEnd X start 10) (eventLog rs) ∧
      Writes (fun x => start ≤ x ∧ x < termEnd X start 10) (eventLog rs) := by
  have count := ShrinkTermSelection.motifCount_eq X
  have endSpace : termEnd X start 10 = ShrinkInput.stop X start + 2*K+K*10 := rfl
  have stopEq : ShrinkInput.stop X start = W+6*K+2*(Z).B := rfl
  have hrank : (Z).stop < 2^w := by change W < _; omega
  have v := (Z).values T (placementBank X T start) Fintype.card_pos hrank
  have begin := ShrinkInput.range_bounds X start
  have first : start ≤ W := begin.1.trans (begin.2.1.trans begin.2.2.1)
  have dense : (demandHead (w := w) X start).val = ShrinkInput.stop X start := Nat.mod_eq_of_lt (by omega)
  have term : (termHead (w := w) X start).val = ShrinkInput.stop X start+2*K := Nat.mod_eq_of_lt (by omega)
  let bank := pairBank X T start
  have ab : (bank 3).val = W+4*K+2*(Z).B := by
    change (W+2*((Z).B*(q 4).val)+2*((Z).B*(q 4).val)+2*(Z).B)%(2^w) = _
    rw [v.stride]
    change (W+2*K+2*K+2*(Z).B)%(2^w) = _
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have cd : (bank 4).val = W+K := by
    have word : (ShrinkRAM.word w W).val = W := Nat.mod_eq_of_lt hrank
    change ((ShrinkRAM.word w W).val+(Z).B*(q 4).val)%(2^w) = _
    rw [word,v.stride]; change (W+K)%(2^w) = W+K; apply Nat.mod_eq_of_lt; omega
  have ⟨_,earlier,_,_⟩ := termLayout X T start 10 room
  have topAB : (bank 3).val+(Z).B*(bank 1).val ≤ (demandHead (w := w) X start).val := earlier.abWidths
  have topCD : (bank 4).val+(Z).B*(bank 2).val ≤ (demandHead (w := w) X start).val := earlier.cdWidths
  cases j with
  | gather =>
    refine ⟨fun a v mem => ?_,fun a v mem => ?_⟩
    · rcases h.reads a v mem with hab|hcd
      · change (bank 3).val ≤ a.val ∧ a.val < (bank 3).val+(Z).B*(bank 1).val at hab
        omega
      · change (bank 4).val ≤ a.val ∧ a.val < (bank 4).val+(Z).B*(bank 2).val at hcd
        omega
    · have wr := h.writes a v mem
      change (demandHead (w := w) X start).val ≤ a.val ∧ a.val < (demandHead (w := w) X start).val+2*K at wr
      omega
  | select =>
    refine ⟨fun a v mem => ?_,fun a v mem => ?_⟩
    · have rd := h.reads a v mem
      change (demandHead (w := w) X start).val ≤ a.val ∧ a.val < (termHead (w := w) X start).val+N*10 at rd
      omega
    · have wr := h.writes a v mem
      change (termHead (w := w) X start).val ≤ a.val ∧ a.val < (termHead (w := w) X start).val+N*10 at wr
      omega

end CompressorRecords.ShrinkTermPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermVisitReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operand readback of the two actual shrinking term visits

The planner expressions read the published shrinking level and allocator
origin. Their evaluated operands, initial cursors and exclusive stops are
the ones used by the chronological native packets.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermPackets

open BurstRAM BlockPlanner Compression PhaseRecipe ShrinkBlockInputs ShrinkInput
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps) (origin : Expr)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)

local notation "Z" => plan X start
local notation "q" => ShrinkRankSpace.Shape.collectBank (plan X start) w
local notation "W" => widthBase X start
local notation "AB" => ShrinkWidthArena.abBase X q W
local notation "M" => ShrinkTermRecipe.M X
local notation "N" => ShrinkTermInputs.motifCount X

set_option maxHeartbeats 900000 in
theorem visit_readback (shape : DescriptorSpace.Shape) (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
    (reads : ShrinkBundlePlan.Reads X shape i.val origin pub state mem start T)
    (room : termEnd X start 10 < 2^w) (j : Stage) :
    let v := visit B i origin j
    v.initial.eval pub state mem = 0 ∧ v.stop.eval pub state mem = (N : Word w) ∧
      (fun u => (v.params u).eval pub state mem) = bank B i origin X T start j := by
  let I := ShrinkBundlePlan.termInputs i.val (a i) origin
  have stopEq : ShrinkInput.stop X start = W+6*M+2*(Z).B := rfl
  change ShrinkInput.stop X start+2*M+M*10 < 2^w at room
  have fit : (Z).stop < 2^w := by change W < _; omega
  have hv := (Z).values T (placementBank X T start) Fintype.card_pos fit
  have hd : AB + 2*M = ShrinkInput.stop X start := by
    rw [stopEq]
    change W+2*((Z).B*(q 4).val)+2*((Z).B*(q 4).val)+2*(Z).B+2*M = _
    rw [hv.stride]
    change W+2*M+2*M+2*(Z).B+2*M = _
    omega
  have ready := ShrinkBundlePlan.term_input X reads fit
  have hc := (ShrinkTermRecipe.eval_count I X pub state mem ready).trans
    (congrArg (fun n : ℕ => (n : Word w)) (ShrinkTermRecipe.count_card X))
  cases j with
  | gather =>
    have data := ShrinkTermRecipe.gather_bank I X pub state mem ready (ShrinkWidthArena.prefixBase X q W)
      (thickBank X T start 4)
    change _ = ShrinkTermInputs.operands (cdBank X T start) (piecesBank X T start) ((AB+2*M : ℕ) : Word w) at data
    rw [hd] at data
    exact ⟨rfl,hc,data⟩
  | select =>
    have data := ShrinkTermRecipe.term_bank 10 I B.shrink SelectedScore.supplyOrder.entries X pub state mem ready
    change _ = TermWorker.motifData B.shrink finTwoEquiv SelectedScore.supplyOrder.entries w
      ![((AB+2*M : ℕ) : Word w),2,((AB+2*M+2*M : ℕ) : Word w),10] at data
    rw [hd] at data
    refine ⟨rfl,hc,data.trans ?_⟩
    change TermWorker.motifData B.shrink _ _ w _ = TermWorker.motifData B.shrink _ _ w _
    congr 1
    funext t
    fin_cases t <;> first | rfl | apply Fin.ext; exact (Nat.mod_mod _ _).symm

end CompressorRecords.ShrinkTermPackets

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
local notation "A" => BlockProgram.script B
local notation "O" => BlockProgram.arena B i.val 0

theorem prior_length : (prior B i).length = 20 := by
  simp only [prior,List.length_append,BlockHeaderPlan.substep_length,GreedyLevelPlan.visits_length,ShrinkBundlePlan.visits_length]

theorem calendar (iteration : ℕ) (j : Stage) :
    (Online.calendar (A).plan).phase (ordinal B i iteration j) = (index B i j).val ∧
      (Online.calendar (A).plan).level (ordinal B i iteration j) = iteration := by
  let n := (window B i).position (localIndex B i j)
  have offset : n.val = (BlockIndex.earlier B i).length+20+(localIndex B i j).val := by
    change ((BlockIndex.earlier B i ++ prior B i).length+(localIndex B i j).val) = _
    rw [List.length_append,prior_length]
  have h := (A).block_phase iteration n
  have e : ordinal B i iteration j = (A).initial.length+iteration*(A).block.length+n.val := by rw [offset,ordinal]; omega
  rw [e]; exact h

variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (s : X.ShrinkSelection B.shrink) (fuel : ℕ)

theorem runs (j : Stage) (mem : Memory w) (rs : List (Report w))
    (packet : PacketRun B i O X T start s fuel j mem rs) :
    (globalVisit B i X T start s fuel j).Runs mem rs := (SourceOnline.Visit.ofWorker_runs ..).mpr packet.run

theorem checked (L : DescriptorSpace.Layout) (cap : ℕ) (j : Stage) (mem : Memory w) (rs : List (Report w))
    (packet : PacketRun B i O X T start s fuel j mem rs)
    (hpos : 0 < fuel) (room : ShrinkInput.termEnd X start 10 < 2^w) (dataStart : levelStart L 0 ≤ start)
    (recipeClock : ((A).plan.recipes (index B i j)).2.code.length+1+2*Online.N (A).size (A).size+5 ≤ cap)
    (dataClock : fuel+3+4*(((A).catalog (index B i j)).params+1)+2*Online.N (A).size (A).size+5 ≤ cap) :
    SourceOnline.Checked A L cap ⟨globalVisit B i X T start s fuel j,mem,rs⟩ := by
  have hn := ShrinkTermSelection.motifCount_eq X
  have fits : ShrinkTermInputs.motifCount X < 2^w := by
    rw [hn]; unfold ShrinkInput.termEnd at room; omega
  obtain ⟨rd,wr⟩ := packet.arena room
  exact ⟨hpos,recipeClock,dataClock,(packet.bounds fits).1,
    fun a v h => dataStart.trans (rd a v h).1, fun a v h => dataStart.trans (wr a v h).1⟩

end CompressorRecords.ShrinkTermOnline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermLaunch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Launching the shrinking term visits from the repeated calendar

At the packet's global ordinal the live scheduler computes the first
level of the block and uses the published scalar, incidence and scratch
cells of its shrinking substep. Evaluating the two concrete visit recipes
therefore launches the exact worker, start, stop and bank of the original
source packet.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkTermOnline

open BurstRAM Schedule BlockPlanner DescriptorSpace Compression ShrinkBlockInputs SourceOnline SourceTransport
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (s : X.ShrinkSelection B.shrink) (fuel : ℕ)
local notation "A" => BlockProgram.script B
local notation "F" => BlockProgram.geometry B
local notation "O" => BlockProgram.arena B i.val 0

private theorem transfer {u v : BlockPlanner.Visit} (e : u=v) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w)
    (bank : Fin v.worker.params → Word w) (h : (fun j => (v.params j).eval pub state m) = bank) :
    ∀ j, (u.params j).eval pub state m = bank (j.cast (congrArg (fun z : BlockPlanner.Visit => z.worker.params) e)) := by
  subst u
  exact fun j => congrFun h j

set_option maxHeartbeats 1200000 in
theorem prepared (L : DescriptorSpace.Layout) (base : Word w) (iteration total : ℕ) (j : ShrinkTermPackets.Stage)
    (raw : Memory w) (rs : List (Report w))
    (fields : ShrinkHeaderReads.Header i X T start L ((S.steps+1)*iteration) raw)
    (room : ShrinkInput.termEnd X start 10 < 2^w)
    (arityFit : arity (A).catalog = L.shape.arity) (baseFit : base.val = L.base) (fit : levelStart L 0 < 2^w)
    (totalRows : total = directoryRows L) (live : ordinal B i iteration j < total) :
    Prepared A L base (ordinal B i iteration j) total ⟨globalVisit B i X T start s fuel j,raw,rs⟩ := by
  intro m agree ord rows _ pitch
  let pt := Workspace.ports (arity (A).catalog) base
  let phase := index B i j
  let pre := Online.calendarMemory (d := (A).size) pt m phase
  let st := (A).recipeState base m
  have hcal := calendar B i iteration j
  have hlevel : (Online.calendar (A).plan).level (m pt.ordinal.val).val = iteration := by
    rw [ord]; exact hcal.2
  obtain ⟨entry,kept⟩ := SourceOnline.calendar_entry A L base arityFit baseFit fit m phase iteration hlevel
    (rows.trans totalRows) pitch
  have header : ShrinkHeaderReads.Header i X T start L ((S.steps+1)*iteration) pre :=
    (fields.keep agree).keep kept
  have read := ShrinkTermPackets.visit_readback B i O X T start F pt.data st pre (header.reads B entry) room j
  refine ⟨hcal.1,SourceOnline.launch_of_evaluation A base L arityFit baseFit fit m _ ?_ ?_ ?_ ?_ ?_⟩
  · rw [ord,← totalRows]; exact live
  · apply Fin.lt_def.mpr; rw [ord,rows]; exact live
  · change (((A).visit phase).initial).eval pt.data st pre = 0
    rw [index_visit]; exact read.1
  · change (((A).visit phase).stop).eval pt.data st pre = (ShrinkTermInputs.motifCount X : Word w)
    rw [index_visit]; exact read.2.1
  · exact transfer (index_visit B i j) pt.data st pre _ read.2.2

end CompressorRecords.ShrinkTermOnline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermForward
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The certified term interval of the complete shrinking script

The raw reports of the actual gather and term verifier are retained as
two chronological packets. Both satisfy the online replay and clock
conditions. The selector's recipe reads the same published level header
after the gather writes its dense demand pairs.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkTermOnline

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule ShrinkBlockInputs ShrinkInput ShrinkTermPackets
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (s : X.ShrinkSelection B.shrink) (fuel : ℕ)
local notation "A" => BlockProgram.script B
local notation "O" => BlockProgram.arena B i.val 0
local notation "H" => ShrinkTermSelection.bundles X
local notation "Q" => ShrinkTermSelection.ranks (a i)
local notation "D" => Online.N (BlockPlanner.Script.size (BlockProgram.script B)) (BlockPlanner.Script.size (BlockProgram.script B))


private theorem pair_group {U : Script} {L : DescriptorSpace.Layout} {base : Word w} {cap ordinal total : ℕ}
    (m : Memory w) (p q : SourceOnline.Packet U w)
    (first : p.input = m) (next : q.input = p.output)
    (rp : p.stage.Runs p.input p.reports) (rq : q.stage.Runs q.input q.reports)
    (hp : SourceOnline.Checked U L cap p) (hq : SourceOnline.Checked U L cap q)
    (ep : SourceOnline.Prepared U L base ordinal total p) (eq : SourceOnline.Prepared U L base (ordinal+1) total q) :
    SourceOnline.Group U L base cap ordinal total m [p,q] := by
  refine ⟨⟨first,rp,next,rq,trivial⟩,fun x h => ?_,fun n => ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> assumption
  · change Fin 2 at n
    fin_cases n <;> assumption

set_option maxHeartbeats 1200000 in
theorem certify (L : DescriptorSpace.Layout) (base : Word w) (iteration total cap : ℕ)
    (before : Memory w) (gs ts : List (Report w))
    (hg : ShrinkDemandGather.Gathered H Q (pairBank X T start) fuel before gs)
    (ht : ShrinkTermSelection.Written B.shrink X (demandHead X start) (termHead X start)
      10 fuel s (after before (eventLog gs)) ts)
    (hcap : ShrinkDemandGather.cost < fuel) (space : ShrinkInput.termEnd X start 10 < 2^w)
    (header : ShrinkHeaderReads.Header i X T start L ((S.steps+1)*iteration) before)
    (headerBefore : levelStart L ((S.steps+1)*iteration+i.val) + 60 < start)
    (arityFit : arity (A).catalog = L.shape.arity) (baseFit : base.val = L.base)
    (totalRows : total = directoryRows L) (live : ordinal B i iteration .select < total)
    (recipeClock : ∀ j, ((A).plan.recipes (index B i j)).2.code.length+1+2*D+5 ≤ cap)
    (dataClock : ∀ j, fuel+3+4*(((A).catalog (index B i j)).params+1)+2*D+5 ≤ cap) :
    SourceOnline.Group A L base cap (ordinal B i iteration .gather) total before
      (packetList B i X T start s fuel before gs ts) := by
  let mid := after before (eventLog gs)
  have ga := gathered_packet B i O X T start s fuel hcap space before gs hg
  have te := selected_packet B i O X T start s fuel space mid ts ht
  have first : levelStart L 0 ≤ levelStart L ((S.steps+1)*iteration+i.val) := levelStart_mono L (Nat.zero_le _)
  have startData : levelStart L 0 ≤ start := by omega
  have fits : levelStart L 0 < 2^w := first.trans_lt ((Nat.le_add_right ..).trans_lt header.room)
  have hd : (demandHead (w := w) X start).val = ShrinkInput.stop X start :=
    Nat.mod_eq_of_lt (by unfold termEnd at space; omega)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := range_bounds X start
  have keep (x : ℕ) (hx : x < start) : mid x = before x :=
    hg.frame x (.inl (show x < (demandHead (w := w) X start).val by rw [hd]; omega))
  have header' := header.keep_below headerBefore keep
  have succ : ordinal B i iteration .gather + 1 = ordinal B i iteration .select := by
    unfold ordinal
    rw [show (localIndex B i .gather).val = 0 from rfl,show (localIndex B i .select).val = 1 from rfl,Nat.add_zero]
  have hp : 0 < fuel := (Nat.zero_le _).trans_lt hcap
  have gp := prepared B i X T start s fuel L base iteration total .gather before gs header space arityFit baseFit fits
    totalRows (by omega)
  have tp := prepared B i X T start s fuel L base iteration total .select mid ts header' space arityFit baseFit fits
    totalRows live
  let gPacket := packet B i X T start s fuel .gather before gs
  let tPacket := packet B i X T start s fuel .select mid ts
  have tp' : SourceOnline.Prepared A L base (ordinal B i iteration .gather+1) total tPacket :=
    Eq.mp (congrArg (fun n => SourceOnline.Prepared A L base n total tPacket) succ.symm) tp
  exact pair_group before gPacket tPacket rfl rfl
    (runs B i X T start s fuel .gather _ _ ga) (runs B i X T start s fuel .select _ _ te)
    (checked B i X T start s fuel L cap .gather before gs ga hp space startData (recipeClock _) (dataClock _))
    (checked B i X T start s fuel L cap .select mid ts te hp space startData (recipeClock _) (dataClock _))
    gp tp'

end CompressorRecords.ShrinkTermOnline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Term selection in the chronological shrinking branch

The physical deterministic prefix preserves the level header through the
absolute-ID scatter. The two following packets use the same source logs
and selector tapes as the chosen branch, at the corresponding ordinals of
the tight directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkTermOnline

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule ShrinkBlockInputs ShrinkTermPackets
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (s : X.ShrinkSelection B.shrink) (fuel : ℕ) (base : Word w) (positions blocks t : ℕ)
local notation "A" => BlockProgram.script B
local notation "W" => window B i
local notation "L" => BlockProgram.layout B (Fin.val base) positions blocks
local notation "head" => levelStart L ((S.steps+1)*t+i.val)
local notation "Z" => ShrinkInput.plan X start
local notation "N" => ShrinkTermInputs.motifCount X

private theorem afterAbsolute {raw : Memory w} (p : ShrinkBranch.Prefix X T start fuel raw)
    (header : ShrinkHeaderReads.Header i X T start L ((S.steps+1)*t) raw) (before : head+60 < start) :
    ShrinkHeaderReads.Header i X T start L ((S.steps+1)*t) (after p.input.post (eventLog p.absolute)) := by
  have hr := ShrinkInput.range_bounds X start
  have leRank : start ≤ ShrinkInput.rankBase X start := hr.1.trans hr.2.1
  have leGather : ShrinkInput.rankBase X start ≤ (Z).gathered := by
    change ShrinkInput.rankBase X start ≤ ((ShrinkInput.rankBase X start+2*(Z).A)+2*(Z).B)+(Z).rectangleSize
    omega
  exact header.keep_below before fun x hx =>
    (p.absoluteRun.frame _ (.inl (hx.trans_le (leRank.trans leGather)))).trans (p.input.below _ hx)

theorem live (active : t < blocks) (j : Stage) : ordinal B i t j < directoryRows L := by
  have h := PublishedHeads.windowLive B base positions blocks t W active (localIndex B i j)
  rw [(W).ordinal_index] at h
  have before : (W).before.length = (BlockIndex.earlier B i).length+20 := by
    change (BlockIndex.earlier B i ++ prior B i).length = _
    rw [List.length_append,prior_length]
  change (A).initial.length+t*(A).block.length+((W).before.length+(localIndex B i j).val) < directoryRows L at h
  rw [before] at h
  unfold ordinal
  omega

theorem packet_views (m : Memory w) (gs ts : List (Report w)) :
    let ps := packetList B i X T start s fuel m gs ts
    ps.map (fun p => p.stage.phase) = (W).indices ∧
    ps.flatMap SourceWalk.Packet.reports = gs++ts ∧
    ps.flatMap (fun p => p.stage.choices) =
      List.replicate N [] ++ List.ofFn (ShrinkTermSelection.tapes B.shrink X s w) := by
  intro ps
  have phase : ps.map (fun p => p.stage.phase) = [index B i .gather,index B i .select] := rfl
  refine ⟨phase.trans ?_,?_,?_⟩
  · change _ = List.ofFn (fun j : Fin 2 => (W).index j)
    simp only [List.ofFn_succ,List.ofFn_zero]
    rfl
  · change gs++(ts++[]) = _
    rw [List.append_nil]
  · change List.replicate (ShrinkTermSelection.bundles X*ShrinkTermSelection.ranks (a i)) [] ++
      (List.ofFn (ShrinkTermSelection.tapes B.shrink X s w) ++ []) = _
    rw [List.append_nil]
    exact congrArg (fun n => List.replicate n [] ++ List.ofFn (ShrinkTermSelection.tapes B.shrink X s w))
      (ShrinkTermSelection.motifCount_eq X).symm

theorem part_before : (partWindow B i).before.length = (BlockIndex.earlier B i).length+20 := by
  rw [partWindow,BlockGroups.shrink_offset]
  change _ + ([BlockHeaderPlan.substep (BlockProgram.geometry B) i.val (.shrink (a i) (b i)),
    GreedyLevelPlan.visits (BlockProgram.geometry B) i.val (a i) (BlockProgram.arena B i.val 0),
    ShrinkBundlePlan.visits (BlockProgram.geometry B) i.val (a i) (BlockProgram.arena B i.val 0)] : List _).flatten.length = _
  simp only [List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil,BlockHeaderPlan.substep_length,
    GreedyLevelPlan.visits_length,ShrinkBundlePlan.visits_length]

theorem part_indices : (W).indices = (partWindow B i).indices := by
  unfold Window.indices
  apply congrArg List.ofFn
  funext j
  apply Fin.ext
  rw [(W).index_val,(partWindow B i).index_val,part_before]
  change _ + (BlockIndex.earlier B i ++ prior B i).length + j.val = _
  rw [List.length_append,prior_length]

/-- The third zero-based group of the fixed shrinking substep. Its input
memory is the actual post-memory of the ranked absolute-ID scatter. -/
theorem branch_group (cap : ℕ) (raw : Memory w) (p : ShrinkBranch.Prefix X T start fuel raw)
    (selected : ShrinkBranch.Selected B X T start (10 : Word w) (B.shrink.selectorBits : Word w) fuel raw p s)
    (gatherClock : ShrinkDemandGather.cost < fuel) (space : ShrinkInput.termEnd X start 10 < 2^w)
    (header : ShrinkHeaderReads.Header i X T start L ((S.steps+1)*t) raw)
    (headerBefore : head+60 < start) (active : t < blocks) (clock : SourceOnline.scanCap A fuel ≤ cap) :
    let m := after p.input.post (eventLog p.absolute)
    let ps := packetList B i X T start s fuel m p.gather selected.terms
    SourceOnline.Group A L base cap ((A).initial.length+t*(A).block.length+(BlockIndex.earlier B i).length+20)
      (directoryRows L) m ps ∧ ps.map (fun q => q.stage.phase) = (partWindow B i).indices ∧
    ps.flatMap SourceWalk.Packet.reports = p.gather++selected.terms ∧
    ps.flatMap (fun q => q.stage.choices) =
      List.replicate N [] ++ List.ofFn (ShrinkTermSelection.tapes B.shrink X s w) := by
  intro m ps
  have hhead := afterAbsolute B i X T start fuel base positions blocks t p header headerBefore
  have ten : 10 < 2^w := by have h := header.room; omega
  have hten : (10 : Word w).val = 10 := Nat.mod_eq_of_lt ten
  have terms := selected.termRun
  rw [hten] at terms
  have clocks (j : Stage) := SourceOnline.scanCap_clocks (p := packet B i X T start s fuel j m []) fuel le_rfl clock
  have group := certify B i X T start s fuel L base t (directoryRows L) cap m p.gather selected.terms p.gatherRun
    terms gatherClock space hhead headerBefore rfl rfl rfl (live B i base positions blocks t active .select)
    (fun j => (clocks j).1) (fun j => (clocks j).2)
  have first : ordinal B i t .gather =
      (A).initial.length+t*(A).block.length+(BlockIndex.earlier B i).length+20 := by
    unfold ordinal; rw [show (localIndex B i .gather).val = 0 from rfl,Nat.add_zero]
  rw [first] at group
  have views := packet_views B i X T start s fuel m p.gather selected.terms
  exact ⟨group,views.1.trans (part_indices B i),views.2⟩

end CompressorRecords.ShrinkTermOnline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledPrefix
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual shrinking calendar up to the selected term rows

The same memory that receives the three header publications feeds the greedy,
placement, bundle, and absolute-ID workers. The gather and the term selection
then use the demand widths computed by those workers. The complete prefix
has twenty-two visits at their concrete global ordinals.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledPrefix

open BurstRAM BlockPlanner DescriptorSpace Compression BlockHeaderRun SourceOnline
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps)
variable {g w : ℕ} (X : GreedyArena.ShrinkingState (ShrinkBlockInputs.a i) g)
variable (sel : SelectedScore.Selection B X) (tape : List Bool) (base : Word w)
variable (positions blocks t : ℕ)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B (Fin.val base) positions blocks
local notation "pt" => Workspace.ports (Schedule.arity (Script.catalog (BlockProgram.script B))) base
local notation "H" => levelStart L 0
local notation "first" => (S.steps+1)*t
local notation "v" => PairSimulation.TraversalRows.shrinkLevel B f hf i X sel tape
local notation "atStart" => List.length (Script.initial scr)+t*List.length (Script.block scr)+List.length (BlockIndex.earlier B i)

variable (old new : Fin (BlockProgram.layout B (Fin.val base) positions blocks).levels) (m : Memory w) (T : IncidenceDirectory w)
local notation "start" => tableBase L old (0 : Fin 6)
local notation "headPost" => finalMemory v L old new m
local notation "hdr" => ShrinkGreedyHeaderValues.Header i X T L first start (Schedule.Ports.data pt) (levelStart L first : Word w)
local notation "Pkt" => SourceOnline.Packet scr w

set_option maxHeartbeats 1200000 in
/-- The physical reports and memory before the first gather, together with the
published fields the term planner will read in that memory. -/
theorem before_gather (oldAt : first+i.val=old.val) (next : old.val+1=new.val)
    (sub : Substep v L old new (by change 6 ≤ 54; decide) m) (fuel : ℕ)
    (p : ShrinkBranch.Prefix X T start fuel headPost)
    (heads : ∀ c : Fin 6, m (incidenceHead L old c)=T.column c)
    (scratch : m (tableHead L old (0 : Fin 6))=(start : Word w))
    (low : ∀ c, H ≤ (T.column c).val)
    (fit : endAddress L < 2^w) (room : ShrinkInput.stop X start < 2^w)
    (rows : m (pt).rows.val=(directoryRows L : Word w))
    (pitch : m ((pt).directory-1).val=(levelWords L : Word w))
    (within : t < blocks) (cap : ℕ) (headClock : ShrinkHeaderGreedyPackets.clock B i ≤ cap)
    (denseClock : scanCap scr (ShrinkBundlePackets.maxFuel B i) ≤ cap) :
    ∃ ps : List Pkt, Group scr L base cap atStart (directoryRows L) m ps ∧ ps.length=20 ∧
      ps.flatMap SourceWalk.Packet.reports =
        (BlockHeaderRun.reports v L old new m ++ p.input.reports) ++ p.absolute ∧
      post m ps = after p.input.post (eventLog p.absolute) ∧
      hdr headPost ∧ hdr (after p.input.post (eventLog p.absolute)) ∧
      (∀ q ∈ ps, ∀ bs ∈ q.stage.choices, bs = []) := by
  let absMem := after p.input.post (eventLog p.absolute)
  have hH : H < 2^w := (levelStart_mono L (Nat.zero_le (L).levels)).trans_lt fit
  have cells := Window.lowCells (A:=scr) L base (BlockProgram.layout_arity B ..).symm rfl hH
  have here := levelStart_mono L (Nat.zero_le old.val)
  have entry : LevelFields.Entry L first (pt).data (levelStart L first : Word w) m := ⟨rfl,pitch⟩
  have header : hdr headPost := ShrinkGreedyHeaderValues.post_header B i X f hf sel tape base positions blocks
    T first old new oldAt.symm next.symm m sub fit _ _ entry (cells.2.trans_le here) heads scratch
  have postRows := (sub.before v next (pt).rows.val (cells.1.trans_le here)).trans rows
  obtain ⟨hs,hg,phases,hlogs,hpost⟩ := ShrinkHeaderGreedyPackets.group B f hf i X sel tape base
    positions blocks t old new oldAt next m sub T p.input.greedy heads scratch low fit rows pitch within cap headClock
  obtain ⟨ds,dg,labels,dlogs,dpost⟩ := ShrinkBundlePackets.group B i X T start base positions blocks t
    p.input p.absolute p.absoluteRun room low within header postRows cap denseClock
  have hlen : hs.length=9 := by
    calc
      hs.length = (ShrinkHeaderGreedyPackets.window B i).indices.length := by
        simpa only [List.length_map] using congrArg List.length phases
      _ = (ShrinkHeaderGreedyPackets.visits B i).length := List.length_ofFn
      _ = 9 := ShrinkHeaderGreedyPackets.visits_length B i
  have dlen : ds.length=11 := by
    calc
      ds.length = ShrinkBundlePackets.stages.length := by
        simpa only [List.length_map,List.length_ofFn] using congrArg List.length labels
      _ = 11 := by decide
  rw [ShrinkBundlePackets.startOrdinal_eq] at dg
  have together := hg.append (by rw [hpost,hlen]; exact dg)
  have floor : start ≤ (ShrinkInput.plan X start).gathered := by
    have pre := (ShrinkInput.range_bounds X start).1.trans (ShrinkInput.range_bounds X start).2.1
    apply pre.trans
    change ShrinkInput.rankBase X start ≤ ((ShrinkInput.rankBase X start + 2*(ShrinkInput.plan X start).A) +
      2*(ShrinkInput.plan X start).B) + (ShrinkInput.plan X start).rectangleSize
    omega
  have keep (x : ℕ) (hx : x < start) : absMem x = headPost x :=
    (p.absoluteRun.frame x (.inl (hx.trans_le floor))).trans (p.input.below x hx)
  have hempty := ShrinkHeaderGreedyPackets.empty_choices v sub p.input.greedy hg.chronological hlogs
  have dempty (q : Pkt) (hq : q ∈ ds) (bits : List Bool) (hb : bits ∈ q.stage.choices) : bits = [] := by
    have mem : q.stage ∈ ds.map SourceWalk.Packet.stage := List.mem_map_of_mem hq
    rw [labels,List.mem_ofFn] at mem
    obtain ⟨j,hj⟩ := mem
    rw [← hj] at hb
    exact (List.mem_replicate.mp hb).2
  refine ⟨hs++ds,together,by rw [List.length_append,hlen,dlen],?_,?_,header,header.keep_below keep,?_⟩
  · rw [List.flatMap_append,hlogs,dlogs]
    simp only [ShrinkInput.Run.reports,ShrinkBundlePlan.Scheduled.preparationReports,List.append_assoc]
  · rw [post_append,hpost,dpost]
  · intro q hq bs hb
    exact (List.mem_append.mp hq).elim (fun h => hempty q h bs hb) (fun h => dempty q h bs hb)

set_option maxHeartbeats 1200000 in
/-- The first twenty-one visits are deterministic. The final packet runs the
true term worker on the memory built by the preceding gather, and its tapes
are the ordered words of the prescribed shrinking selection. -/
theorem through_selection (oldAt : first+i.val=old.val) (next : old.val+1=new.val)
    (sub : Substep v L old new (by change 6 ≤ 54; decide) m) (fuel : ℕ)
    (p : ShrinkBranch.Prefix X T start fuel headPost)
    (chosen : ShrinkBranch.Selected B X T start (10 : Word w) (B.shrink.selectorBits : Word w)
      fuel headPost p sel)
    (heads : ∀ c : Fin 6, m (incidenceHead L old c)=T.column c)
    (scratch : m (tableHead L old (0 : Fin 6))=(start : Word w)) (low : ∀ c, H ≤ (T.column c).val)
    (fit : endAddress L < 2^w) (room : ShrinkInput.termEnd X start 10 < 2^w)
    (rows : m (pt).rows.val=(directoryRows L : Word w)) (pitch : m ((pt).directory-1).val=(levelWords L : Word w))
    (within : t < blocks) (cap : ℕ) (headClock : ShrinkHeaderGreedyPackets.clock B i ≤ cap)
    (denseClock : scanCap scr (ShrinkBundlePackets.maxFuel B i) ≤ cap)
    (gatherClock : ShrinkDemandGather.cost < fuel) (termClock : scanCap scr fuel ≤ cap) :
    ∃ pre : List Pkt, ∃ last : Pkt,
      Group scr L base cap atStart (directoryRows L) m pre ∧ pre.length=21 ∧
      (∀ q ∈ pre, ∀ bs ∈ q.stage.choices, bs = []) ∧
      pre.flatMap SourceWalk.Packet.reports = BlockHeaderRun.reports v L old new m ++ p.reports ∧
      post m pre = p.beforeTerm ∧ last.input = p.beforeTerm ∧
      last.stage = ShrinkTermOnline.globalVisit B i X T start sel fuel .select ∧
      last.stage.choices = List.ofFn (ShrinkTermSelection.tapes B.shrink X sel w) ∧ last.reports=chosen.terms ∧
      Group scr L base cap atStart (directoryRows L) m (pre++[last]) ∧
      post m (pre++[last]) = after p.beforeTerm (eventLog chosen.terms) ∧
      hdr p.beforeTerm := by
  have stopFit : ShrinkInput.stop X start < 2^w := by unfold ShrinkInput.termEnd at room; omega
  obtain ⟨ps,gp,nps,reports,post₀,hbefore,habs,empty⟩ := before_gather B f hf i X sel tape base
    positions blocks t old new m T oldAt next sub fuel p heads scratch low fit stopFit rows pitch within cap headClock denseClock
  let absMem := after p.input.post (eventLog p.absolute)
  let ga := ShrinkTermOnline.packet B i X T start sel fuel .gather absMem p.gather
  let te := ShrinkTermOnline.packet B i X T start sel fuel .select p.beforeTerm chosen.terms
  have cert := ShrinkTermOnline.branch_group B i X T start sel fuel base positions blocks t cap headPost p chosen
    gatherClock room hbefore.raw hbefore.fieldsBelow within termClock
  have two : Group scr L base cap (atStart+20) (directoryRows L) absMem [ga,te] := cert.1
  have g := Group.singleton ga rfl two.chronological.2.1 (two.checked ga (by simp))
    (show Prepared scr L base (atStart+20) (directoryRows L) ga by simpa using two.prepared 0)
  have before := gp.append (by rw [post₀,nps]; exact g)
  have all := gp.append (by rw [post₀,nps]; exact two)
  have preg : post m (ps++[ga]) = p.beforeTerm := by
    rw [post_append,post₀]
    simp only [post,List.flatMap_cons,List.flatMap_nil,List.append_nil,ga,ShrinkTermOnline.packet,
      ShrinkBranch.Prefix.beforeTerm,absMem]
  have daddr : (ShrinkInput.demandHead (w:=w) X start).val = ShrinkInput.stop X start :=
    Nat.mod_eq_of_lt stopFit
  have stLe := ShrinkInput.range_bounds X start
  have keep (x : ℕ) (hx : x < start) : p.beforeTerm x = absMem x :=
    p.gatherRun.frame x (.inl (by
      change x < (ShrinkInput.demandHead (w:=w) X start).val
      rw [daddr]; exact hx.trans_le (stLe.1.trans (stLe.2.1.trans (stLe.2.2.1.trans stLe.2.2.2)))))
  refine ⟨ps++[ga],te,before,by simp only [List.length_append,List.length_cons,List.length_nil,nps],?_,?_,
    preg,rfl,rfl,rfl,rfl,?_,?_,habs.keep_below keep⟩
  · intro q hq bs hb
    rcases List.mem_append.mp hq with hq|hq
    · exact empty q hq bs hb
    · rcases List.mem_singleton.mp hq with rfl
      exact (List.mem_replicate.mp hb).2
  · simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,reports,ga,
      ShrinkTermOnline.packet,ShrinkBranch.Prefix.reports,List.append_assoc]
  · simpa only [List.append_assoc,List.singleton_append] using all
  · rw [post_append,preg]
    simp only [post,List.flatMap_cons,List.flatMap_nil,List.append_nil,te,ShrinkTermOnline.packet]

end CompressorRecords.ShrinkScheduledPrefix

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceGroupSplit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Splitting a chronological group at a selected source row

The tail starts in the actual memory returned by the preceding packets,
and the native row ordinal advances by their number. In particular the
packet following a selector sees the selector's own output memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline.Group

open BurstRAM BlockPlanner DescriptorSpace

variable {w : ℕ} {A : Script} {L : Layout} {base : Word w} {cap ordinal total : ℕ}
variable {m : Memory w} {xs ys : List (Packet A w)}

private theorem chronological_split (h : SourceWalk.Chronological Visit.Runs m (xs++ys)) :
    SourceWalk.Chronological Visit.Runs m xs ∧ SourceWalk.Chronological Visit.Runs (post m xs) ys := by
  induction xs generalizing m with
  | nil => exact ⟨trivial,h⟩
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := ih h.2.2
    refine ⟨⟨h.1,h.2.1,head⟩,?_⟩
    have same : post m (p::ps) = post p.output ps := by
      rw [← h.1]
      simp only [post,List.flatMap_cons,SourceWalk.Packet.output,SourceWalk.after_append]
    exact same.symm ▸ tail

/-- Split without choosing new executions or resetting the ordinal. -/
theorem split (h : Group A L base cap ordinal total m (xs++ys)) :
    Group A L base cap ordinal total m xs ∧
      Group A L base cap (ordinal+xs.length) total (post m xs) ys := by
  obtain ⟨first,second⟩ := chronological_split h.chronological
  constructor
  · refine ⟨first,fun p hp => h.checked p (List.mem_append_left _ hp),?_⟩
    intro i
    have bound : i.val < (xs++ys).length := by simp; omega
    have hv := h.prepared ⟨i.val,bound⟩
    simpa only [List.getElem_append_left i.isLt] using hv
  · refine ⟨second,fun p hp => h.checked p (List.mem_append_right _ hp),?_⟩
    intro i
    have bound : xs.length+i.val < (xs++ys).length := by simpa only [List.length_append] using Nat.add_lt_add_left i.isLt xs.length
    have hv := h.prepared ⟨xs.length+i.val,bound⟩
    simpa only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,← Nat.add_assoc] using hv

end CompressorRecords.SourceOnline.Group

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The shrinking calendar through the selected geometry

The first twenty-one visits prepare the physical selector input. One visit
runs the prescribed selection. The following fourteen visits score its
terms and build the selected placement, role, and child directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledGeometry

open BurstRAM BlockPlanner DescriptorSpace Compression BlockHeaderRun SourceOnline SourceTransport
open ShrinkSlots SlotLevel
open scoped Fin.CommRing

variable {w : ℕ}

private theorem below_data {A : Script} {L : Layout} {base : Word w} {cap ord total : ℕ}
    {m : Memory w} {ps : List (Packet A w)} (run : Group A L base cap ord total m ps)
    {x : ℕ} (hx : x < levelStart L 0) : post m ps x = m x := by
  apply after_outside m (data := (levelStart L 0 ≤ ·)) _ (Nat.not_le_of_gt hx)
  intro a value ha
  change Event.write a value ∈ (ps.flatMap SourceWalk.Packet.reports).flatMap Report.events at ha
  obtain ⟨r,hr,ev⟩ := List.mem_flatMap.mp ha
  obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp hr
  exact (run.checked q hq).write a value (List.mem_flatMap.mpr ⟨r,hr,ev⟩)

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps)
variable {g w : ℕ} (X : GreedyArena.ShrinkingState (ShrinkBlockInputs.a i) g)
variable (sel : SelectedScore.Selection B X) (tape : List Bool) (base : Word w) (positions blocks t : ℕ)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (Schedule.arity (Script.catalog (BlockProgram.script B))) base
local notation "first" => (S.steps+1)*t
local notation "level" => PairSimulation.TraversalRows.shrinkLevel B f hf i X sel tape
local notation "offset" => List.length (Script.initial prog)+t*List.length (Script.block prog)+List.length (BlockIndex.earlier B i)
local notation "total" => directoryRows L
local notation "H" => levelStart L 0
variable (old new : Fin (BlockProgram.layout B base.val positions blocks).levels) (m : Memory w)
local notation "start" => tableBase L old (0 : Fin 6)
local notation "T" => packedIncidence L w old (DemandRAM.oldCount X)
local notation "initial" => finalMemory level L old new m
local notation "headBank" => PortRefresh.TraversalHeaders.HeadBank L

set_option maxHeartbeats 1800000

/-- Join the deterministic prefix, prescribed selector and deterministic
geometry at their exact calendar ordinals and machine memories. -/
theorem run_oai (fuel : ℕ) (p : ShrinkBranch.Prefix X T start fuel initial)
    (v : ShrinkBranch.Selected B X T start (10 : Word w) (B.shrink.selectorBits : Word w) fuel initial p sel) (oldAt : first+i.val=old.val) (next : old.val+1=new.val)
    (sub : Substep level L old new (by change 6 ≤ 54; decide) m)
    (fits : ShrinkBranch.PrefixFits B X T start (10 : Word w) fuel)
    (oldHeads : headBank old (DemandRAM.oldCount X) m)
    (low : ∀ c, H ≤ ((T).column c).val) (room : endAddress L < 2^w)
    (sitesFit : X.positions ≤ positions) (within : t < blocks)
    (rows : m (pt).rows.val = (total : Word w)) (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (cap : ℕ) (headerClock : ShrinkHeaderGreedyPackets.clock B i ≤ cap)
    (denseClock : scanCap prog (ShrinkBundlePackets.maxFuel B i) ≤ cap)
    (termClock : scanCap prog fuel ≤ cap) (geometryClock : scanCap prog 65 ≤ cap) :
    ∃ pre selector tail, Result B f hf i X sel tape base positions blocks t old new m fuel p v cap pre selector tail := by
  have stride : (10 : Word w).val = 10 := Nat.le_antisymm (Nat.mod_le ..) fits.wide
  have termRoom := fits.termRoom
  rw [stride] at termRoom
  have heads (c : Fin 6) : m (incidenceHead L old c) = (T).column c := by
    rw [packed_column]; exact oldHeads.incidence c
  obtain ⟨pre,selector,gp,npre,empty,plogs,ppost,hin,stage,choices,logs,gs,spost,before⟩ :=
    ShrinkScheduledPrefix.through_selection B f hf i X sel tape base positions blocks t old new m T
      oldAt next sub fuel p v heads (oldHeads.tables (0 : Fin 6)) low room termRoom rows pitch within cap headerClock
      denseClock fits.gatherClock termClock
  have hH := (levelStart_mono L (Nat.zero_le (L).levels)).trans_lt room
  have cells := Window.lowCells (A := prog) L base rfl rfl hH
  have beforeRows : p.beforeTerm (pt).rows.val = (total : Word w) := by
    exact (congrFun ppost _).symm.trans ((below_data gp cells.1).trans rows)
  have beforePitch := before.entry.pitch
  have geomRoom := ShrinkBranch.selected_geometry_fit B i X base.val positions blocks old sitesFit room
  obtain ⟨tail,gt,ntail,tailEvents,tailPost,tailChoices⟩ :=
    SelectedTailPackets.selected_group B i X T start base positions blocks t sel initial fuel cap
      p v fits geomRoom before.raw before.fieldsBelow low beforeRows beforePitch within room geometryClock
  have selectGroup := gs.split.2
  rw [npre,ppost] at selectGroup
  have selectOut : selector.output = after p.beforeTerm (eventLog v.terms) := by
    simp only [SourceWalk.Packet.output,hin,logs]
  have full := gs.append (by
    rw [spost,List.length_append,List.length_singleton,npre]; exact gt)
  have postFull : post m (pre++selector::tail) = v.beforeOutput := by
    have joined := (post_append m (pre++[selector]) tail).trans
      ((congrArg (fun z => post z tail) spost).trans tailPost)
    simpa only [List.append_assoc,List.singleton_append] using joined
  have gfull : Group prog L base cap offset total m (pre++selector::tail) := by
    simpa only [List.append_assoc,List.singleton_append] using full
  have keep (x : ℕ) (hx : x < start) : v.beforeOutput x = p.beforeTerm x := by
    have ranges := ShrinkInput.range_bounds X start
    have oldLimit := hx.trans_le (ranges.1.trans (ranges.2.1.trans (ranges.2.2.1.trans ranges.2.2.2)))
    have stopFit : ShrinkInput.stop X start < 2^w := by unfold ShrinkInput.termEnd at termRoom; omega
    have daddr : (ShrinkInput.demandHead (w := w) X start).val = ShrinkInput.stop X start := Nat.mod_eq_of_lt stopFit
    exact (v.lowerFrame x oldLimit).trans (p.gatherRun.frame x (.inl (by
      change x < (ShrinkInput.demandHead (w := w) X start).val; rwa [daddr]))).symm
  have afterHeader := before.keep_below keep
  have banks := ShrinkGeometryHeadBanks.beforeOutput_heads B i X sel base.val positions blocks old new
    f hf tape next m sub p v oldHeads sitesFit room
  have frame := ShrinkGeometryHeadBanks.beforeOutput_frame B i X sel base.val positions blocks old new
    next p v sitesFit room
  refine ⟨pre,selector,tail,gp,npre,empty,plogs,ppost,selectGroup,hin,stage,choices,logs,selectOut,
    selectOut.symm ▸ gt,ntail,?_,tailChoices,tailEvents,gfull,?_,?_,postFull,before.raw,beforeRows,beforePitch,
    afterHeader.raw,?_,afterHeader.entry.pitch,banks.1,banks.2,frame⟩
  · intro q hq bs hb
    have hmem : bs ∈ tail.flatMap (fun q => q.stage.choices) := List.mem_flatMap.mpr ⟨q,hq,hb⟩
    rw [tailChoices] at hmem
    exact (List.mem_replicate.mp hmem).2
  · rw [List.length_append,List.length_cons,npre,ntail]
  · simp only [List.flatMap_append,List.flatMap_cons,plogs,logs,ShrinkBranch.Selected.reports,
      eventLog,List.append_assoc] at tailEvents ⊢
    rw [tailEvents]
  · rw [← postFull]; exact (below_data gfull cells.1).trans rows

end CompressorRecords.ShrinkScheduledGeometry

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledGeometry.run_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledGeometry.run_oai.{u_1, u_2}
