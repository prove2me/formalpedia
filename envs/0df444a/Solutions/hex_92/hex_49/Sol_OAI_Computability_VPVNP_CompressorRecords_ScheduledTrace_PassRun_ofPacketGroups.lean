-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun.ofPacketGroups
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:03:24.124496+00:00
-- url     : https://prove2.me/submissions/2f5063cf-bd77-4d3e-8208-3889ce6e1e0e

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
import Definitions.hex_bd.hex_93.Def_OAIQ684E021
import Definitions.hex_e8.hex_7d.Def_OAIQ684E022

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native online descriptor program

Stage zero launches the freshly constructed row. The data workers come
next, followed by the calendar and the row recipes. A data worker's
closing call returns to the calendar. A recipe's accepting call returns
to stage zero, which snapshots its actual output row. The calendar is the
only accepting terminal stage of the scheduled path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {d initial phases w : ℕ} {C : Catalog d}

variable (plan : Config C initial phases)

local notation "q₀" => initial+phases

private theorem workerRows_cost (ports : Ports w) (i : Fin d) (pub : Fin (C i).params → Word w)
    (bound st : Word w) (m : Memory w) (rs : List (Report w))
    (h : ValidTrace C i ports pub bound st m rs) :
    RAMBuckets.cost Report.probes (workerRows C q₀ ports i m rs) =
      RAMBuckets.cost Report.probes rs + rs.length*((C i).params+2) := by
  induction rs generalizing m st with
  | nil => simp [workerRows,RAMBuckets.cost]
  | cons rep rs ih =>
    obtain ⟨_,_,s,hn,hv⟩ := h
    rw [workerRows,RAMBuckets.cost,RAMBuckets.cost,
      (active_effect (initial := initial) (phases := phases) ports i m rep hn (C := C)).2.2.1,
      ih s _ hv,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Total calls plus probes for one online phase, charged against the raw
worker calls and the native row expression's metadata reads. -/
theorem row_cost (ports : Ports w) (m : Memory w) (j : Fin q₀) (row : Directory.Row d w)
    (v : row.Valid C ports) :
    RAMBuckets.cost Report.probes (rowLog plan ports m j row) =
      RAMBuckets.cost Report.probes row.reports + row.reports.length*((C row.worker).params+2) +
        (plan.recipes j).2.reads + 3*arity C + (C row.worker).params + 26 := by
  have hp := workerRows_cost (initial := initial) (phases := phases) ports row.worker _ _ _ _ _ v.frame
  rw [rowLog, RAMBuckets.cost_append, RAMBuckets.cost_append,hp,preparation]
  simp only [RAMBuckets.cost, (calendar_effect plan ports m j).2.2.1,
    (recipe_effect plan ports j _ _).2.2.1, (launch_effect (C := C) (initial := initial) (phases := phases) ports _).2.2.1,
    (stop_effect (C := C) (initial := initial) (phases := phases) ports row.worker _).2.2.1]
  omega

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnlineRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological execution of the online descriptor program

Each selected phase contributes the actual branch stream of its worker.
The row input is computed by the recipe in the memory left by the
preceding phase. One final empty-choice calendar call accepts at the
exclusive ordinal bound. The total work bound uses the maximum number
of metadata reads among the fixed recipes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM

variable {d initial phases w : ℕ} {C : Catalog d}
variable (plan : Config C initial phases) (ports : Ports w)
local notation "q₀" => initial+phases

theorem reads_le (j : Fin q₀) : (plan.recipes j).2.reads ≤ maxReads plan :=
  Finset.le_sup (f := fun i ↦ (plan.recipes i).2.reads) (Finset.mem_univ j)

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineBranchCut
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native branch cuts of the fixed online descriptor table

The data bursts of a term row occur between three empty entering control
calls and one empty returning call. Every valid source tape selects a term,
and all terms use the same number of motifs. These facts distinguish the
terms even in the presence of arbitrary later native calls. The ordinary
descriptor rows are executed from the memory produced by each preceding row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM BranchSegments

variable {w d initial phases : ℕ} {C : Catalog d} (plan : Config C initial phases) (ports : Ports w)
local notation "q" => initial + phases
local notation "tag" => LiveStageLink.tagWord w (calendarIndex d q)

variable {cap : ℕ} {m : Memory w} {state : Word w}

theorem oneRow_memory (bounds : ControlBounds plan cap (w := w)) (htag : m ports.tag.val = tag)
    (s : Step d q w) (h : s.Valid plan ports cap m) :
    (oneRow plan ports (state := state) bounds htag s h).memory = post C q ports s.row :=
  (row_effect plan ports m s.phase s.row h.input h.source state).1

theorem interval_memory (bounds : ControlBounds plan cap (w := w)) (htag : m ports.tag.val = tag)
    (steps : List (Step d q w)) (h : Interval plan ports cap m steps) :
    (intervalSegment plan ports (state := state) bounds htag steps h).memory =
      finalMemory (C := C) ports m steps := by
  change after m (eventLog (intervalLog plan ports m steps)) = _
  induction steps generalizing m with
  | nil => rfl
  | cons s rest ih =>
    rw [intervalLog,SourceWalk.after_append,(row_effect plan ports m s.phase s.row h.1.input h.1.source state).1]
    exact ih (by simp [post,writeMemory]) h.2

theorem interval_state_zero (bounds : ControlBounds plan cap (w := w)) (htag : m ports.tag.val = tag)
    (steps : List (Step d q w)) (h : Interval plan ports cap m steps) :
    (intervalSegment plan ports (state := 0) bounds htag steps h).state = some 0 := by
  change endState (some 0) (intervalLog plan ports m steps) = _
  induction steps generalizing m with
  | nil => rfl
  | cons s rest ih =>
    rw [intervalLog,endState_append,(row_effect plan ports m s.phase s.row h.1.input h.1.source 0).2]
    exact ih (by simp [post,writeMemory]) h.2

/-- The entire native interval, including each row's control calls, uses
empty tapes whenever every scheduled source burst does. -/
theorem quietInterval (steps : List (Step d q w))
    (quiet : ∀ s ∈ steps, s.row.choices = List.replicate s.row.choices.length []) :
    intervalBits steps = List.replicate (intervalBits steps).length [] := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    have eq := quiet s List.mem_cons_self
    have tail := ih (fun r hr => quiet r (List.mem_cons_of_mem _ hr))
    change rowChoices s.row ++ intervalBits rest = List.replicate (rowChoices s.row ++ intervalBits rest).length []
    rw [List.length_append,List.replicate_add]
    have hr : rowChoices s.row = List.replicate (rowChoices s.row).length [] := by
      change [] :: [] :: [] :: (s.row.choices ++ [[]]) = _
      simp only [rowChoices,List.length_cons,List.length_append,List.replicate_succ]
      rw [List.replicate_add,← eq]
      rfl
    exact congrArg₂ List.append hr tail

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorIntervalCost
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Probe costs of online descriptor intervals

Each row contributes its source worker reports and its share of the
calendar, recipe and launch costs. An interval ends at the boundary
immediately after its last row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM

variable {d initial phases w : ℕ} {C : Catalog d}
local notation "q" => initial + phases

/-- Summing the source workers' costs gives the cost of their concatenated reports. -/
theorem sourceCost_eq_flatMap (steps : List (Step d q w)) :
    sourceCost steps = RAMBuckets.cost Report.probes (steps.flatMap fun s => s.row.reports) := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    rw [List.flatMap_cons, RAMBuckets.cost_append, ← ih]
    rfl

/-- The dispatcher charges a fixed overhead per scheduled row of the interval. -/
theorem interval_cost_bound (plan : Config C initial phases) (ports : Ports w)
    (steps : List (Step d q w)) (m : Memory w) {cap : ℕ}
    (valid : Interval plan ports cap m steps) :
    RAMBuckets.cost Report.probes (intervalLog plan ports m steps) ≤
      sourceCost steps * (arity C + 3) + steps.length * (maxReads plan + 4 * arity C + 26) := by
  induction steps generalizing m with
  | nil => simp [intervalLog, RAMBuckets.cost, sourceCost]
  | cons s rest ih =>
    obtain ⟨row, tail⟩ := valid
    have tailCost := ih _ tail
    have count : s.row.reports.length ≤ RAMBuckets.cost Report.probes s.row.reports := by
      rw [RAMBuckets.cost_eq_length_add_probes]
      omega
    have params := params_le_arity C s.row.worker
    have overhead := Nat.mul_le_mul count (Nat.add_le_add_right params 2)
    have reads := reads_le plan s.phase
    rw [intervalLog, RAMBuckets.cost_append, row_cost plan ports m s.phase s.row row.source]
    change _ ≤ (RAMBuckets.cost Report.probes s.row.reports + sourceCost rest) * _ +
      (rest.length + 1) * _
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have workerCost : RAMBuckets.cost Report.probes s.row.reports * (arity C + 3) =
        RAMBuckets.cost Report.probes s.row.reports * (arity C + 2) +
          RAMBuckets.cost Report.probes s.row.reports := Nat.mul_succ ..
    omega

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceTransport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transporting native source runs across scheduler writes

The online calendar changes its control cells between calls. If the
original reports read only data cells, the same worker produces exactly
the same reports in any memory agreeing on those cells. Every prefix of
the run preserves the data agreement. A separate write condition preserves
the scheduler's control cells throughout the source scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceTransport

open BurstRAM
variable {w : ℕ}

theorem Agree.update {data : ℕ → Prop} {m m' : Memory w} (h : Agree data m m') (e : Event w) :
    Agree data (update m e) (update m' e) := by
  intro i hi
  cases e <;> simp only [BurstRAM.update,writeMemory]
  all_goals first | exact h i hi | split <;> first | rfl | exact h i hi

theorem Agree.after {data : ℕ → Prop} {m m' : Memory w} (h : Agree data m m') (es : List (Event w)) :
    Agree data (after m es) (after m' es) := by
  induction es generalizing m m' with
  | nil => exact h
  | cons e es ih => exact ih (h.update e)

theorem Reads.tail {data : ℕ → Prop} {e : Event w} {es : List (Event w)} (h : Reads data (e::es)) :
    Reads data es := fun a v hv ↦ h a v (List.mem_cons_of_mem e hv)

theorem correct {data : ℕ → Prop} {m m' : Memory w} {es : List (Event w)}
    (agree : Agree data m m') (reads : Reads data es) (ok : Correct m es) : Correct m' es := by
  induction es generalizing m m' with
  | nil => trivial
  | cons e es ih =>
    have tail := reads.tail
    cases e with
    | read a v => exact ⟨ok.1.trans (agree _ (reads a v (List.mem_cons_self))), ih agree tail ok.2⟩
    | tick => exact ih (agree.update .tick) tail ok
    | choice b => exact ih (agree.update (.choice b)) tail ok
    | write a v => exact ih (agree.update (.write a v)) tail ok

/-- The sequence of native calls is identical under any changes to addresses
outside its read region. Private state resets and branch choices are included. -/
theorem segment {C : Type*} {P : Program w C} {fuel s m m' bs rs} {data : ℕ → Prop}
    (run : runSegment P fuel s m bs = some rs) (agree : Agree data m m') (reads : Reads data (eventLog rs)) :
    runSegment P fuel s m' bs = some rs ∧ Agree data (after m (eventLog rs)) (after m' (eventLog rs)) := by
  obtain ⟨calls,ok,choices⟩ := (runSegment_iff ..).mp run
  exact ⟨(runSegment_iff ..).mpr ⟨calls,correct agree reads ok,choices⟩,agree.after _⟩

end CompressorRecords.SourceTransport

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory agreement across online descriptor calls

The calendar, row recipe, launcher and closing worker call access the same
memory as the native source scans. Their writes end before the first level
header. In particular, a script can replay a source scan on the prepared
memory and carry its output into the next phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OnlineFootprint

open BurstRAM DescriptorSpace BlockPlanner Schedule SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "P₀" => Workspace.ports (arity (Script.catalog A)) base
local notation "H" => levelStart L 0

variable (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : levelStart L 0 < 2^w)

include hg hb fit in
theorem worker_close (i : Fin A.size) (m : Memory w) :
    Agree (H ≤ ·) m (after m (Online.stopReport A.catalog A.size P₀ i m).events) := by
  rw [(Online.stop_effect (C := A.catalog) (initial := A.initial.length)
    (phases := A.block.length) P₀ i m).2.1]
  intro a ha
  have hn := ne_of_gt ((tag_before A L base hg hb fit).trans_le ha)
  simp [writeMemory,hn]

include hg hb fit in
/-- The worker's closing transfer passes its data output to the next calendar. -/
theorem post (row : Directory.Row A.size w) :
    Agree (H ≤ ·) (row.endMemory A.catalog P₀) (Online.post A.catalog A.size P₀ row) := by
  have h := worker_close A L base hg hb fit row.worker (row.endMemory A.catalog P₀)
  rw [(Online.stop_effect (C := A.catalog) (initial := A.initial.length)
    (phases := A.block.length) P₀ row.worker _).2.1] at h
  exact h

include hg hb fit in
/-- A source packet computed on its own input replays on the launched
worker's memory. Its output agrees with the memory of the next calendar. -/
theorem replay (raw m : Memory w) (j : Fin A.size) (row : Directory.Row A.size w)
    (active : (m (P₀).ordinal.val).val < directoryRows L)
    (input : row.input = Online.rowInput A.plan P₀ m j)
    (agree : Agree (H ≤ ·) raw m) (reads : Reads (H ≤ ·) (eventLog row.reports))
    (run : runSegment ((A.catalog row.worker).table.instantiate w
      (Directory.words A.catalog P₀ row.worker row.input)).program row.fuel
      (some (Directory.start A.catalog P₀ row.input)) raw row.choices = some row.reports) :
    runSegment ((A.catalog row.worker).table.instantiate w
      (Directory.words A.catalog P₀ row.worker row.input)).program row.fuel
      (some (Directory.start A.catalog P₀ row.input)) (row.dataMemory A.catalog P₀)
      row.choices = some row.reports ∧
      Agree (H ≤ ·) (after raw (eventLog row.reports)) (Online.post A.catalog A.size P₀ row) := by
  have entry : Agree (H ≤ ·) raw (row.dataMemory A.catalog P₀) := by
    rw [Directory.Row.dataMemory,input]
    exact fun a ha => (agree a ha).trans (prepared A L base hg hb fit m j active a ha)
  obtain ⟨run',out⟩ := SourceTransport.segment run entry reads
  exact ⟨run', fun a ha => (out a ha).trans (post A L base hg hb fit row a ha)⟩

end CompressorRecords.OnlineFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifting a physical source scan into the online block program

A visit identifies an occurrence of an actual finite worker, its operand
bank, initial and final cursors, and the complete branch tape. The launch
certificate reads those operands from the online recipe. The source trace
then replays on the prepared RAM. The scheduler's ordinal advances once
and the shared data for the next worker agrees with the raw source memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM Schedule BlockPlanner SourceTransport DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

theorem Progress.guarded {d : ℕ} {C : Catalog d} {i : Fin d} {ports : Ports w}
    {pub : Fin (C i).params → Word w} {stop cursor : Word w} {m : Memory w} {rs : List (Report w)}
    {data : ℕ → Prop} (h : Progress stop cursor rs) (ready : Ready C i ports pub stop m)
    (writes : Writes data (eventLog rs)) (apart : ∀ x, OrdinalRun.ControlCell (C i).params ports x → ¬ data x) :
    ValidTrace C i ports pub stop cursor m rs := by
  induction h generalizing m with
  | done closed => exact ⟨ready,closed⟩
  | @next cursor next r rs active ret _ ih =>
    have wh : Writes data r.events := fun a v hv ↦ writes a v (List.mem_append_left _ hv)
    have wt : Writes data (eventLog rs) := fun a v hv ↦ writes a v (List.mem_append_right _ hv)
    have stable : OrdinalRun.Preserved (C i).params ports m (after m r.events) :=
      fun x hx ↦ after_outside m wh (apart x hx)
    exact ⟨ready,active,next,ret,ih (OrdinalRun.ready_of_preserved C i ports ready stable) wt⟩

variable (A : Script) (L : Layout) (base : Word w)
local notation "ports" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0
local notation "D" => Online.N A.size A.size

open _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineFootprint (port_bounds)

/-- Replay one genuine source packet into the live script, producing the
actual online step and the data and ordinal needed by the next packet. -/
theorem packet (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (v : Visit A w) (raw m : Memory w) (rs : List (Report w)) (cap : ℕ)
    (agree : Agree (H ≤ ·) raw m) (phase : (Online.calendar A.plan).phase (m (ports).ordinal.val).val = v.phase.val)
    (active : m (ports).ordinal.val < m (ports).rows.val) (room : (m (ports).ordinal.val).val < directoryRows L)
    (launch : v.Launch ports m) (fuel : 0 < v.fuel)
    (recipeClock : (A.plan.recipes v.phase).2.code.length+1+2*D+5 ≤ cap)
    (dataClock : v.fuel+3+4*((A.catalog v.phase).params+1)+2*D+5 ≤ cap)
    (run : v.Runs raw rs) (progress : Progress v.stop v.start rs)
    (read : Reads (H ≤ ·) (eventLog rs)) (write : Writes (H ≤ ·) (eventLog rs)) :
    let r := v.row ports m rs
    let post := Online.post A.catalog A.size ports r
    Online.Run.Step.Valid A.plan ports cap m ⟨v.phase,r⟩ ∧
      Agree (H ≤ ·) (after raw (eventLog rs)) post ∧
      (post (ports).ordinal.val).val = (m (ports).ordinal.val).val+1 ∧
      post (ports).rows.val = m (ports).rows.val := by
  intro r post
  have run' : runSegment ((A.catalog r.worker).table.instantiate w (Directory.words A.catalog ports r.worker r.input)).program
      r.fuel (some (Directory.start A.catalog ports r.input)) raw r.choices = some r.reports := by
    change runSegment ((A.catalog v.phase).table.instantiate w
      (Directory.words A.catalog ports v.phase (Online.rowInput A.plan ports m v.phase))).program v.fuel
      (some (Directory.start A.catalog ports (Online.rowInput A.plan ports m v.phase))) raw v.choices = some rs
    rw [launch.params,launch.start]; exact run
  obtain ⟨on,same⟩ := OnlineFootprint.replay A L base hg hb fit raw m v.phase r room rfl agree read run'
  have apart := fun x h ↦ not_le_of_gt (control_below A L base hg hb fit v.phase x h)
  have trace := progress.guarded launch.ready write apart
  have valid : r.Valid A.catalog ports := by
    refine ⟨launch.tag,?_,fuel,on,?_⟩
    · change (Online.rowInput A.plan ports m v.phase) (ports).ordinal.val < (Online.rowInput A.plan ports m v.phase) (ports).rows.val
      rw [launch.ordinal,launch.rows]; exact active
    · change ValidTrace A.catalog v.phase ports (Directory.words A.catalog ports v.phase (Online.rowInput A.plan ports m v.phase))
        (Directory.bound A.catalog ports (Online.rowInput A.plan ports m v.phase))
        (Directory.start A.catalog ports (Online.rowInput A.plan ports m v.phase)) _ rs
      rw [launch.params,launch.stop,launch.start]; exact trace
  have hout (x : ℕ) (hx : OrdinalRun.ControlCell (A.catalog v.phase).params ports x) :
      r.endMemory A.catalog ports x = r.dataMemory A.catalog ports x :=
    after_outside _ write (apart x hx)
  obtain ⟨_,ho,ht,_⟩ := port_bounds A L base hg hb fit
  have hOrd : (ports).ordinal.val ≠ (ports).tag.val := by omega
  have hRows : (ports).rows.val ≠ (ports).tag.val := by
    change (base+8).val ≠ (base+6).val
    have hpre : L.base+9 ≤ H := by
      simp only [levelStart,levelsBase,Nat.zero_mul,Nat.add_zero,directoryBase,plannerTag,frameBase]; omega
    have hs : L.base+8 < 2^w := (by omega : L.base+8 < H).trans fit
    change (base.val+(8 : Word w).val)%2^w ≠ (base.val+(6 : Word w).val)%2^w
    change (base.val+(8 % 2^w))%2^w ≠ (base.val+(6 % 2^w))%2^w
    rw [hb,Nat.mod_eq_of_lt (by omega : 8<2^w),Nat.mod_eq_of_lt (by omega : 6<2^w),
      Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨⟨phase,active,rfl,valid,recipeClock,dataClock⟩,same,?_,?_⟩
  · change (writeMemory _ _ _ (ports).ordinal.val).val = _
    rw [writeMemory,ite_eq_right hOrd,hout _ (Or.inr (Or.inl rfl))]
    exact launch.nextOrdinal
  · change writeMemory _ _ _ (ports).rows.val = _
    rw [writeMemory,ite_eq_right hRows,hout _ (Or.inr (Or.inr (Or.inl rfl)))]
    exact launch.sameRows

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourcePitch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preservation of the online calendar's level stride -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM DescriptorSpace BlockPlanner Schedule SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "g" => arity A.catalog
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0

/-- The pitch word is strictly above the complete active frame and below
every directory row. A source packet writing in the data suffix also leaves
it untouched. All five parts of the actual packet preserve its value. -/
theorem pitch_packet (hg : g = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (v : Visit A w) (m : Memory w) (rs : List (Report w))
    (room : (m (pt).ordinal.val).val < directoryRows L) (writes : Writes (H ≤ ·) (eventLog rs)) :
    (Online.post A.catalog A.size pt (v.row pt m rs)) ((pt).directory-1).val = m ((pt).directory-1).val := by
  let gap := ((pt).directory-1).val
  have top : H = L.base+(11+g)+directoryRows L*(g+3) := by
    rw [hg]
    simp only [levelStart,levelsBase,directoryBase,plannerTag,frameBase,Nat.zero_mul,Nat.add_zero]
    omega
  have dirRoom : base.val+(11+g) < 2^w := by omega
  obtain ⟨tagAddr,ordAddr,_,dirAddr,frameAddr⟩ := field_addresses g base dirRoom
  have gapVal : gap = base.val+(10+g) := by
    have one : (1 : Word w).val = 1 := by
      change 1 % 2^w = 1
      exact Nat.mod_eq_of_lt (by omega)
    have lo : (1 : Word w) ≤ (pt).directory := Fin.le_def.mpr (by rw [one,dirAddr]; omega)
    rw [show gap = ((pt).directory-1).val from rfl, Fin.sub_val_of_le lo,dirAddr,one]
    omega
  have tagNe : gap ≠ (pt).tag.val := by omega
  have ordNe : gap ≠ (pt).ordinal.val := by omega
  have frameNe (i : Fin (g+1)) : gap ≠ ((pt).activeFrame+(i.val : Word w)).val := by
    have := frameAddr i
    have := i.isLt
    omega
  let j := v.phase
  let pre := Online.calendarMemory (d := A.size) pt m j
  have preGap : pre gap = m gap := ite_eq_right tagNe
  have preOrd : pre (pt).ordinal.val = m (pt).ordinal.val := ite_eq_right (by omega)
  have offset : (pt).directory.val+(pre (pt).ordinal.val).val*(g+3) < H := by
    rw [preOrd,top,dirAddr,hb]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right room (by omega)) _
  have rowVal := Directory.rowBase_val A.catalog pt pre (offset.trans fit)
  have before : gap < (Controller.rowBase g (pt).data pre).val := by
    change gap < (Directory.rowBase A.catalog pt pre).val
    rw [rowVal,dirAddr,gapVal]
    omega
  let s := LevelCalendar.header (Online.calendar A.plan) (pt).data m
  let R := (A.phase j).recipe
  have bound := OnlineFootprint.row_bound A L base hg hb fit pre (preOrd ▸ room)
  have preserved := RowRecipe.row_outside R (pt).data s pre
    (by rw [PhaseRecipe.recipe_address]; exact bound.trans fit.le) gap
    (.inl (by rw [PhaseRecipe.recipe_address]; exact before))
  rw [RowRecipe.after_row] at preserved
  have input : Online.rowInput A.plan pt m j gap = m gap := by
    change writeMemory (Greedy.writeRow pre (R.address (pt).data s pre) (R.words (pt).data s pre)) (pt).tag 0 gap = _
    rw [writeMemory,ite_eq_right tagNe,preserved,preGap]
  have prep : Directory.prepared A.catalog pt (Online.rowInput A.plan pt m j) gap = m gap :=
    (Controller.after_row_outside g (pt).data _ gap ordNe tagNe frameNe).trans input
  have source := after_outside (Directory.prepared A.catalog pt (Online.rowInput A.plan pt m j))
    writes (i := gap) (by omega)
  change writeMemory (after (Directory.prepared A.catalog pt (Online.rowInput A.plan pt m j)) (eventLog rs))
    (pt).tag _ gap = m gap
  rw [writeMemory,ite_eq_right tagNe,source,prep]

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceSequence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing a complete chronological sequence of native descriptor visits

The input is the sequence of original source packets and its memory
invariants. Each row recipe is evaluated at its own calendar ordinal in
any live memory that agrees with that packet's input data. The construction
threads the *actual* post-memory of the dispatcher through all packets,
preserving source reports and branch choices, and terminates at exhaustion.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM BlockPlanner DescriptorSpace Schedule SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0
local notation "strideCell" => Fin.val (Schedule.Ports.directory pt - 1)
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)
local notation "Pkt" => SourceWalk.Packet (Visit A w) w

private theorem fold_append (m : Memory w) (r s : List (Report w)) :
    after m (eventLog (r++s)) = after (after m (eventLog r)) (eventLog s) :=
  SourceWalk.after_append m r s

/-- A semantic source-packet sequence determines valid steps of the concrete
online program, with precisely the same worker reports and worker tapes. -/
theorem interval_stable (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (cap ordinal total : ℕ) (m raw : Memory w) (ps : List Pkt)
    (chron : SourceWalk.Chronological Visit.Runs raw ps)
    (checks : ∀ p ∈ ps, Checked A L cap p)
    (prepare : ∀ i : Fin ps.length, Prepared A L base (ordinal+i.val) total ps[i.val])
    (count : ordinal+ps.length ≤ total) (room : total ≤ directoryRows L)
    (agree : Agree (H ≤ ·) raw m) (ho : (m (pt).ordinal.val).val=ordinal) (ht : (m (pt).rows.val).val=total)
    (hTag : m (pt).tag.val = tag) (pitch : m strideCell = (levelWords L : Word w)) :
    ∃ steps : List (Online.Run.Step A.size A.size w),
      Online.Run.Interval A.plan pt cap m steps ∧
      steps.map Online.Run.Step.phase = ps.map (fun p ↦ p.stage.phase) ∧
      steps.map (fun s ↦ s.row.reports) = ps.map SourceWalk.Packet.reports ∧
      steps.map (fun s ↦ s.row.choices) = ps.map (fun p ↦ p.stage.choices) ∧
      Agree (H ≤ ·) (after raw (eventLog (ps.flatMap SourceWalk.Packet.reports)))
        (Online.Run.finalMemory (C := A.catalog) pt m steps) ∧
      ((Online.Run.finalMemory (C := A.catalog) pt m steps) (pt).ordinal.val).val = ordinal+ps.length ∧
      (Online.Run.finalMemory (C := A.catalog) pt m steps) (pt).rows.val = m (pt).rows.val ∧
      (Online.Run.finalMemory (C := A.catalog) pt m steps) strideCell = m strideCell ∧
      SourceBankFrame.Stable (base.val+6) m (Online.Run.intervalLog A.plan pt m steps) := by
  induction ps generalizing raw m ordinal with
  | nil =>
    exact ⟨[],trivial,rfl,rfl,rfl,agree,by simpa only [Online.Run.finalMemory,List.length_nil,Nat.add_zero] using ho,rfl,rfl,trivial⟩
  | cons p ps ih =>
    obtain ⟨rfl,run,rest⟩ := chron
    have lead : Prepared A L base ordinal total p := by simpa using prepare (0 : Fin (p::ps).length)
    have active : m (pt).ordinal.val < m (pt).rows.val := by
      apply Fin.lt_def.mpr; simp only [List.length_cons] at count; omega
    obtain ⟨phase,launch⟩ := lead m agree ho ht hTag pitch
    let r := p.stage.row pt m p.reports
    let s : Online.Run.Step A.size A.size w := ⟨p.stage.phase,r⟩
    let post := Online.post A.catalog A.size pt r
    have ck := checks p List.mem_cons_self
    obtain ⟨hv,ha,ho',ht'⟩ := packet A L base hg hb fit p.stage p.input m p.reports cap agree
      (ho ▸ phase) active ((Fin.lt_def.mp active).trans_le (ht.le.trans room)) launch ck.positiveFuel
      ck.recipeClock ck.dataClock run ck.progress ck.read ck.write
    have prepTail (i : Fin ps.length) : Prepared A L base ((ordinal+1)+i.val) total ps[i.val] := by
      simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 i.val] using prepare i.succ
    have postTag : post (pt).tag.val = tag := by simp [post,Online.post,writeMemory]
    have stride : post strideCell = m strideCell :=
      pitch_packet A L base hg hb fit p.stage m p.reports ((Fin.lt_def.mp active).trans_le (ht.le.trans room)) ck.write
    obtain ⟨ss,hss,hp,hr,hc,hm,hl,htail,hstride,hstable⟩ := ih (ordinal := ordinal+1) (raw := p.output) (m := post) rest
      (fun q hq ↦ checks q (List.mem_cons_of_mem _ hq)) prepTail (by simp only [List.length_cons] at count; omega)
      ha (ho'.trans (congrArg (·+1) ho)) ((congrArg Fin.val ht').trans ht) postTag (stride.trans pitch)
    refine ⟨s::ss,⟨hv,hss⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact congrArg (p.stage.phase :: ·) hp
    · exact congrArg (p.reports :: ·) hr
    · exact congrArg (p.stage.choices :: ·) hc
    · simpa only [List.flatMap_cons,fold_append,Online.Run.finalMemory,SourceWalk.Packet.output,s,post] using hm
    · simpa only [Online.Run.finalMemory,List.length_cons,s,post,Nat.add_assoc,Nat.add_comm 1 ps.length] using hl
    · exact htail.trans ht'
    · exact hstride.trans stride
    · apply (SourceBankFrame.row_stable A L base hg hb fit m p.stage.phase r
        ((Fin.lt_def.mp active).trans_le (ht.le.trans room)) hv.input hv.source ck.write).append
      rw [(Online.row_effect A.plan pt m p.stage.phase r hv.input hv.source 0).1]
      exact hstable


end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWorkspaceIntervals
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed descriptor intervals and the terminal calendar call -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule BranchSegments BlockPlanner DescriptorSpace
open scoped Fin.CommRing

variable {w cap : ℕ}

namespace OnlineWorkspace

variable (A : Script) (pub : Fin 11 → Word w)
local notation "pt" => Workspace.ports (arity A.catalog) (pub 2)
variable {m : Memory w} (bounds : Online.Run.ControlBounds A.plan cap (w := w))
variable (htag : m (Workspace.ports (arity A.catalog) (pub 2)).tag.val =
    LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)) (steps : List (Online.Run.Step A.size A.size w))
variable (valid : Online.Run.Interval A.plan (Workspace.ports (arity A.catalog) (pub 2)) cap m steps)
variable (stable : SourceBankFrame.Stable ((pub 2).val+6) m (Online.Run.intervalLog A.plan (Workspace.ports (arity A.catalog) (pub 2)) m steps))
variable (bank : Workspace.Installed (arity A.catalog) (pub 2) m)

@[simp] theorem intervalSegment_state :
    (intervalSegment A pub bounds htag steps valid stable bank).state = some 0 := by
  exact (framedSegment_state A.plan pub (Online.Run.intervalSegment A.plan pt bounds htag steps valid)
    (stable.banks bank)).trans (Online.Run.interval_state_zero A.plan pt bounds htag steps valid)

@[simp] theorem intervalSegment_memory :
    (intervalSegment A pub bounds htag steps valid stable bank).memory = Online.Run.finalMemory (C := A.catalog) pt m steps := by
  exact (framedSegment_memory A.plan pub (Online.Run.intervalSegment A.plan pt bounds htag steps valid)
    (stable.banks bank)).trans (Online.Run.interval_memory A.plan pt bounds htag steps valid)

theorem intervalSegment_stable :
    SourceBankFrame.Stable ((pub 2).val+6) m (intervalSegment A pub bounds htag steps valid stable bank).logs :=
  stable.framed _

theorem intervalSegment_bank :
    Workspace.Installed (arity A.catalog) (pub 2) (intervalSegment A pub bounds htag steps valid stable bank).memory := by
  let s := intervalSegment A pub bounds htag steps valid stable bank
  have h := (intervalSegment_stable A pub bounds htag steps valid stable bank).installed bank s.logs.length
  rw [List.take_length] at h
  exact h

theorem intervalSegment_quiet (quiet : ∀ s ∈ steps, s.row.choices = List.replicate s.row.choices.length []) :
    let segment := intervalSegment A pub bounds htag steps valid stable bank
    segment.bits = List.replicate segment.bits.length [] := Online.Run.quietInterval steps quiet

end OnlineWorkspace
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDeterministicGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing a deterministic group of source packets

The scheduled interval uses the public pointer bank and starts in the
calendar state. Its private-clock reports come from the native scheduler.
They include the control calls surrounding each packet. At the return
boundary the live memory agrees with the source on every data address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM BlockPlanner DescriptorSpace Schedule SourceTransport
open scoped Fin.CommRing

variable {w small cap ordinal total : ℕ} {A : Script} {L : Layout}
    {pub : Fin 11 → Word w} {m raw : Memory w} {ps : List (SourceOnline.Packet A w)}
local notation "pt" => Workspace.ports (arity A.catalog) (pub 2)
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)

private theorem interval_mono {steps : List (Online.Run.Step A.size A.size w)}
    (h : Online.Run.Interval A.plan pt small m steps) (le : small ≤ cap) :
    Online.Run.Interval A.plan pt cap m steps := by
  induction steps generalizing m with
  | nil => trivial
  | cons s ss ih =>
    obtain ⟨v, rest⟩ := h
    exact ⟨⟨v.phase,v.active,v.input,v.source,v.recipeCap.trans le,v.dataCap.trans le⟩, ih rest⟩

private theorem final_tag {steps : List (Online.Run.Step A.size A.size w)} (h : m (pt).tag.val = tag) :
    (Online.Run.finalMemory (C := A.catalog) pt m steps) (pt).tag.val = tag := by
  induction steps generalizing m with
  | nil => exact h
  | cons s ss ih => exact ih (by simp [Online.post,writeMemory])

/-- Run the packets under the smaller source clock, replay them at the
enclosing workspace clock, and recover all persistent boundary fields. -/
theorem deterministicGroup (group : SourceOnline.Group A L (pub 2) small ordinal total raw ps)
    (quiet : ∀ p ∈ ps, p.stage.choices = List.replicate p.stage.choices.length [])
    (clock : small ≤ cap) (bounds : Online.Run.ControlBounds A.plan small (w := w))
    (arityEq : arity A.catalog = L.shape.arity) (baseEq : (pub 2).val = L.base)
    (fit : levelStart L 0 < 2^w) (count : ordinal+ps.length ≤ total) (room : total ≤ directoryRows L)
    (agree : Agree (levelStart L 0 ≤ ·) raw m) (bank : Workspace.Installed (arity A.catalog) (pub 2) m)
    (htag : m (pt).tag.val = tag) (ord : (m (pt).ordinal.val).val = ordinal)
    (rows : (m (pt).rows.val).val = total) (stride : m ((pt).directory-1).val = (levelWords L : Word w)) :
    ∃ out : QuietInterval A pub cap small (some 0) m,
      Agree (levelStart L 0 ≤ ·) (SourceOnline.post raw ps) out.segment.memory ∧
      Workspace.Installed (arity A.catalog) (pub 2) out.segment.memory ∧
      out.segment.memory (pt).tag.val = tag ∧
      (out.segment.memory (pt).ordinal.val).val = ordinal+ps.length ∧
      (out.segment.memory (pt).rows.val).val = total ∧
      out.segment.memory ((pt).directory-1).val = (levelWords L : Word w) ∧
      RAMBuckets.cost Report.probes out.source.logs ≤ groupCost A ps := by
  obtain ⟨steps,v,phases,reports,tapes,mem,ord',rows',stride',stable⟩ :=
    SourceOnline.interval_stable A L (pub 2) arityEq baseEq fit small ordinal total m raw ps
      group.chronological group.checked group.prepared count room agree ord rows htag stride
  have big : Online.Run.ControlBounds A.plan cap (w := w) :=
    ⟨bounds.tags,bounds.calendar.trans clock,bounds.launch.trans clock⟩
  have valid := interval_mono v clock
  let seg := OnlineWorkspace.intervalSegment A pub big htag steps valid stable bank
  let core : OnlineWorkspace.Core A pub seg small :=
    ⟨Online.Run.intervalLog A.plan pt m steps,(Online.Run.intervalSegment A.plan pt (state := 0) bounds htag steps v).run,rfl⟩
  have deterministic (s : Online.Run.Step A.size A.size w) (hs : s ∈ steps) :
      s.row.choices = List.replicate s.row.choices.length [] := by
    have seen := List.mem_map_of_mem (f := fun q : Online.Run.Step A.size A.size w => q.row.choices) hs
    rw [tapes] at seen
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp seen
    rw [← eq]
    exact quiet p hp
  let out : QuietInterval A pub cap small (some 0) m :=
    ⟨seg,OnlineWorkspace.intervalSegment_quiet A pub big htag steps valid stable bank deterministic,
      OnlineWorkspace.intervalSegment_stable A pub big htag steps valid stable bank,
      OnlineWorkspace.intervalSegment_state A pub big htag steps valid stable bank, core⟩
  have actual : out.segment.memory = Online.Run.finalMemory (C := A.catalog) pt m steps :=
    OnlineWorkspace.intervalSegment_memory A pub big htag steps valid stable bank
  refine ⟨out,actual.symm ▸ mem,OnlineWorkspace.intervalSegment_bank A pub big htag steps valid stable bank,
    actual.symm ▸ final_tag htag,actual.symm ▸ ord',actual.symm ▸ (congrArg Fin.val rows').trans rows,
    actual.symm ▸ stride'.trans stride,?_⟩
  have lengthEq : steps.length = ps.length := by simpa only [List.length_map] using congrArg List.length phases
  have logs : steps.flatMap (fun s => s.row.reports) = ps.flatMap SourceWalk.Packet.reports := by
    simpa only [List.flatMap_def] using congrArg List.flatten reports
  have cost := Online.Run.interval_cost_bound A.plan pt steps m v
  rw [Online.Run.sourceCost_eq_flatMap,logs,lengthEq] at cost
  exact cost

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGroupBoundary
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transferring selected source records through a deterministic group

The output agrees with the source's actual post-memory throughout the
data arena. The directory guard, ordinal, stride and protected bank are
read from the same native endpoint, so the following pass can start in
that memory with the chosen mathematical history.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM BlockPlanner DescriptorSpace Schedule SourceTransport Compression
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
  {w small cap ordinal total : ℕ} {L : Layout} {pub : Fin 11 → Word w} {raw m : Memory w}
  {resident : Resident B f hf w} {a g : ℕ} {X : State a g} {past : List (SelectedLevel B f hf)}
local notation "A" => BlockProgram.script B
set_option quotPrecheck false in
local notation "pt" => Workspace.ports (arity (BlockProgram.script B).catalog) (pub 2)
set_option quotPrecheck false in
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex (BlockProgram.script B).size (BlockProgram.script B).size)

/-- A completed source-group derivation supplies all scheduler fields of a
pass boundary and the true cost of the small-clock reports. Only the
application's data-region preservation law is required for its resident
mathematical state. -/
theorem boundary_of_group {ps : List (SourceOnline.Packet (A) w)}
    (group : SourceOnline.Group (A) L (pub 2) small ordinal total raw ps)
    (quiet : ∀ p ∈ ps, p.stage.choices = List.replicate p.stage.choices.length [])
    (clock : small ≤ cap) (bounds : Online.Run.ControlBounds (A).plan small (w := w))
    (arityEq : arity (A).catalog = L.shape.arity) (baseEq : (pub 2).val = L.base)
    (fit : levelStart L 0 < 2^w) (count : ordinal+ps.length ≤ total) (room : total ≤ directoryRows L)
    (agree : Agree (levelStart L 0 ≤ ·) raw m)
    (bank : Workspace.Installed (arity (A).catalog) (pub 2) m) (htag : m (pt).tag.val = tag)
    (ord : (m (pt).ordinal.val).val = ordinal) (rows : (m (pt).rows.val).val = total)
    (stride : m ((pt).directory-1).val = (levelWords L : Word w))
    (stored : resident past X (SourceOnline.post raw ps))
    (transfer : ∀ u v, Agree (levelStart L 0 ≤ ·) u v → resident past X u → resident past X v) :
    ∃ out : QuietInterval (A) pub cap small (some 0) m,
      Boundary resident pub (levelWords L : Word w) total (ordinal+ps.length) past X out.segment.memory ∧
      Agree (levelStart L 0 ≤ ·) (SourceOnline.post raw ps) out.segment.memory ∧
      RAMBuckets.cost Report.probes out.source.logs ≤ groupCost (A) ps := by
  obtain ⟨out,agreement,bank',tag',ordinal',total',stride',cost⟩ :=
    deterministicGroup group quiet clock bounds arityEq baseEq fit count room agree bank htag ord rows stride
  exact ⟨out,⟨bank',tag',ordinal',total',stride',transfer _ _ agreement stored⟩,agreement,cost⟩

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectorGroupPost
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identifying the selected physical branch with its source packet

The packet's source run and recipe at the current ordinal produce one valid
online row. Its calendar, recipe, launcher, worker and closing calls consume
the selected branch's exact tapes. Determinism at the private clock identifies
the two logs and hence their post-memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM BlockPlanner DescriptorSpace Schedule SourceTransport
open scoped Fin.CommRing

variable {w cap small ordinal total : ℕ} {A : Script} {L : Layout} {I : Type*}
variable {pub : Fin 11 → Word w} {m raw : Memory w} {state : Word w}

local notation "pt" => Workspace.ports (arity A.catalog) (pub 2)
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)

/-- The memory and private communication charge of this particular choice
follow from its real source packet. -/
theorem selectorGroupPost (out : SelectorInterval A pub cap small (some state) m I) (i : I)
    (pkt : SourceOnline.Packet A w) (group : SourceOnline.Group A L (pub 2) small ordinal total raw [pkt])
    (bits : (out.cut.part i).bits = [] :: [] :: [] :: (pkt.stage.choices ++ [[]]))
    (bounds : Online.Run.ControlBounds A.plan small (w := w))
    (arityEq : arity A.catalog = L.shape.arity) (baseEq : (pub 2).val = L.base)
    (fit : levelStart L 0 < 2^w) (count : ordinal < total) (room : total ≤ directoryRows L)
    (agree : Agree (levelStart L 0 ≤ ·) raw m) (bank : Workspace.Installed (arity A.catalog) (pub 2) m)
    (htag : m (pt).tag.val = tag) (ord : (m (pt).ordinal.val).val = ordinal)
    (rows : (m (pt).rows.val).val = total) (stride : m ((pt).directory-1).val = (levelWords L : Word w)) :
    let mem := (out.cut.part i).memory
    Agree (levelStart L 0 ≤ ·) pkt.output mem ∧
      Workspace.Installed (arity A.catalog) (pub 2) mem ∧ mem (pt).tag.val = tag ∧
      (mem (pt).ordinal.val).val = ordinal+1 ∧ (mem (pt).rows.val).val = total ∧
      mem ((pt).directory-1).val = (levelWords L : Word w) ∧
      RAMBuckets.cost Report.probes (out.source i).logs ≤ groupCost A [pkt] := by
  intro mem
  obtain ⟨input,run,_⟩ := group.chronological
  have matchData : Agree (levelStart L 0 ≤ ·) pkt.input m := input.symm ▸ agree
  have prepared : SourceOnline.Prepared A L (pub 2) ordinal total pkt := by simpa using group.prepared 0
  obtain ⟨phase,launch⟩ := prepared m matchData ord rows htag stride
  have checked := group.checked pkt List.mem_cons_self
  have active : m (pt).ordinal.val < m (pt).rows.val := Fin.lt_def.mpr (ord.symm ▸ rows.symm ▸ count)
  have space : (m (pt).ordinal.val).val < directoryRows L := ord.symm ▸ count.trans_le room
  obtain ⟨valid,ag,position,bound⟩ := SourceOnline.packet A L (pub 2) arityEq baseEq fit pkt.stage pkt.input m
    pkt.reports small matchData (ord.symm ▸ phase) active space launch checked.positiveFuel
    checked.recipeClock checked.dataClock run checked.progress checked.read checked.write
  let step : Online.Run.Step A.size A.size w := ⟨pkt.stage.phase,pkt.stage.row pt m pkt.reports⟩
  let actual := Online.Run.oneRow A.plan pt (state := state) bounds htag step valid
  have sameBits : (out.cut.part i).bits = actual.bits := bits
  have physical := (out.source i).run
  rw [sameBits] at physical
  have sameLogs : (out.source i).logs = actual.logs := Option.some.inj (physical.symm.trans actual.run)
  have sameMemory : mem = Online.post A.catalog A.size pt step.row := by
    rw [show mem = after m (eventLog (out.source i).logs) from (out.source i).memory.symm,sameLogs]
    exact Online.Run.oneRow_memory A.plan pt (state := state) bounds htag step valid
  have installed := (out.frame.parts i).installed bank (out.cut.part i).logs.length
  rw [List.take_length] at installed
  have pitch := SourceOnline.pitch_packet A L (pub 2) arityEq baseEq fit pkt.stage m pkt.reports space checked.write
  refine ⟨sameMemory.symm ▸ ag,installed,?_,sameMemory.symm ▸ position.trans (congrArg (·+1) ord),
    sameMemory.symm ▸ (congrArg Fin.val bound).trans rows,sameMemory.symm ▸ pitch.trans stride,?_⟩
  · rw [sameMemory]
    simp [Online.post,writeMemory]
  · have cost := Online.Run.interval_cost_bound A.plan pt [step] m (cap := small) ⟨valid,trivial⟩
    rw [sameLogs]
    change RAMBuckets.cost Report.probes (Online.rowLog A.plan pt m step.phase step.row) ≤ _
    simpa only [Online.Run.intervalLog, List.append_nil, Online.Run.sourceCost_eq_flatMap,
      List.flatMap_cons, List.flatMap_nil, groupCost, List.length_cons, List.length_nil, step, SourceOnline.Visit.row] using cost

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationWorkspaceSelectorPost
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected term packet at its physical workspace boundary

The script's selector occurrence determines the native worker input and
the private clock. Its workspace interval consumes the term's worker tapes.
A source packet with those tapes therefore describes the memory and cost
of that particular branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM Compression DescriptorSpace Schedule SourceTransport PairSimulation.LocalHistory
open scoped Fin.CommRing
attribute [local irreducible] BlockProgram.script

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
    {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
    {a g b n w : ℕ} {X : State a g} {p : StatePass A X b n}

namespace SelectorSite

variable {o : PassOrigin B f hf p} {L : Layout} {pub : Fin 11 → Word w} {cap small : ℕ} {m : Memory w}

variable {script : BlockPlanner.Script}

variable (site : SelectorSite o L pub cap small m script)
    (bounds : Online.Run.ControlBounds script.plan cap (w := w))
    (smallBounds : Online.Run.ControlBounds script.plan small (w := w))
    (hg : arity script.catalog = L.shape.arity) (hb : (pub 2).val = L.base)
    (fit : levelStart L 0 < 2 ^ w) (bank : Workspace.Installed (arity script.catalog) (pub 2) m)
    (tag : m (Workspace.ports (arity script.catalog) (pub 2)).tag.val = LiveStageLink.tagWord w (Online.calendarIndex script.size script.size)) (live : m (Workspace.ports (arity script.catalog) (pub 2)).ordinal.val < m (Workspace.ports (arity script.catalog) (pub 2)).rows.val)
    (room : (m (Workspace.ports (arity script.catalog) (pub 2)).ordinal.val).val < directoryRows L)

local notation "out" => site.interval bounds smallBounds hg hb fit bank tag live room

/-- A physical branch consumes the entering control tapes, one worker tape per motif,
and the empty return tape. -/
theorem interval_bits (i : p.step.Choice) :
    ((out).cut.part i).bits = [] :: [] :: [] :: (List.ofFn (workerTapes o w i) ++ [[]]) := rfl

end SelectorSite
end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectorSitePacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing a native selector from its prepared source visit

The source worker carries the demand rows in the data suffix. The calendar
and launcher write their own fields below that suffix, so the worker can
use the actual prepared memory at this occurrence. Comparing the launch
with the evaluated recipe identifies all four public address parameters.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace.SelectorSite

open BurstRAM Compression DescriptorSpace Schedule SourceTransport PairSimulation.LocalHistory
open SelectedTerms BlockPlanner
open scoped Fin.CommRing
attribute [local irreducible] BlockProgram.script

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
    {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
    {a g b n w : ℕ} {X : State a g} {p : StatePass R X b n}
    {o : PassOrigin B f hf p} {L : Layout} {pub : Fin 11 → Word w}
    {cap small ordinal total : ℕ} {m raw : Memory w}

local notation "script" => BlockProgram.script B
local notation "pt" => Workspace.ports (arity (Script.catalog (BlockProgram.script B))) (pub 2)
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex (Script.size (BlockProgram.script B))
  (Script.size (BlockProgram.script B)))
local notation "H" => levelStart L 0

/-- The installation callback used to join the prefix, selector and tail of
the native pass. The source packet and its worker are fixed before the live
memory at which the prefix returns. -/
theorem install_from_packet (I : WorkerInput o w) (pkt : SourceOnline.Packet script w)
    (worker : SourceWorker I L pkt) (group : SourceOnline.Group script L (pub 2) small ordinal total raw [pkt])
    (clock : small ≤ cap) (hg : arity (script).catalog = L.shape.arity) (hb : (pub 2).val = L.base)
    (fit : H < 2^w) (count : ordinal < total) (room : total ≤ directoryRows L) :
    ∀ mid : Memory w, Agree (H ≤ ·) raw mid →
      Workspace.Installed (arity (script).catalog) (pub 2) mid → mid (pt).tag.val = tag →
      (mid (pt).ordinal.val).val = ordinal → (mid (pt).rows.val).val = total →
      mid ((pt).directory-1).val = (levelWords L : Word w) → Nonempty (SelectorSite o L pub cap small mid) :=
  fun _ agree _ htag ord rows stride =>
    ⟨ofPacket I pkt worker group clock hg hb fit count room agree htag ord rows stride⟩

end CompressorRecords.ScheduledTrace.SelectorSite

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPacketPassRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing one mathematical pass from its actual packet groups

The prefix group runs independently of the existence of an admitted term.
At its actual output memory, the selector site installs the finite motif
worker. Each term's singleton source packet then identifies the exact live
post-memory from which its own deterministic suffix executes. The selected
history and current graph are transported from the raw source into that
specific final memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM Compression BlockPlanner DescriptorSpace Schedule SourceTransport PassTimeline PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates} {R : Type*} [CommRing R]
  {f : B.Entry → R} {hf : B.IsSolution f} {w small cap total rate : ℕ} {pub : Fin 11 → Word w}
  {L : Layout} {resident : Resident B f hf w} {loc : Located S.steps}
  {a g b n : ℕ} {X : State a g} {p : StatePass R X b n} {o : PassOrigin B f hf p}
  {encode : p.step.Choice → List Bool} {past : List (SelectedLevel B f hf)} {raw m : Memory w}
local notation "A" => BlockProgram.script B
set_option quotPrecheck false in
local notation "pt" => Workspace.ports (arity (BlockProgram.script B).catalog) (pub 2)
set_option quotPrecheck false in
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex (BlockProgram.script B).size (BlockProgram.script B).size)

/-- When the prefix already provides the descriptor's static operands, the
caller can mount the real selector directly in the reached live memory. -/
theorem PassRun.ofInstalledPacketGroups (pre : List (SourceOnline.Packet (A) w)) (term : p.step.Choice → SourceOnline.Packet (A) w)
    (tail : p.step.Choice → List (SourceOnline.Packet (A) w))
    (first : SourceOnline.Group (A) L (pub 2) small (loc.first B) total raw pre)
    (middle : ∀ i, SourceOnline.Group (A) L (pub 2) small (loc.first B+pre.length) total
      (SourceOnline.post raw pre) [term i])
    (last : ∀ i, SourceOnline.Group (A) L (pub 2) small (loc.first B+pre.length+1) total (term i).output (tail i))
    (emptyPre : ∀ e ∈ pre, e.stage.choices = List.replicate e.stage.choices.length [])
    (emptyTail : ∀ i, ∀ e ∈ tail i, e.stage.choices = List.replicate e.stage.choices.length [])
    (termBits : ∀ i, (term i).stage.choices = List.ofFn (workerTapes o w i))
    (clock : small ≤ cap) (big : Online.Run.ControlBounds (A).plan cap (w := w))
    (bounds : Online.Run.ControlBounds (A).plan small (w := w))
    (arityEq : arity (A).catalog = L.shape.arity) (baseEq : (pub 2).val = L.base) (fit : levelStart L 0 < 2^w)
    (preFits : loc.first B+pre.length < total) (endFits : loc.finish B ≤ total)
    (lengths : ∀ i, loc.first B+pre.length+1+(tail i).length = loc.finish B)
    (room : total ≤ directoryRows L) (agree : Agree (levelStart L 0 ≤ ·) raw m)
    (ready : Boundary resident pub (levelWords L : Word w) total (loc.first B) past X m)
    (install : ∀ mid : Memory w, Agree (levelStart L 0 ≤ ·) (SourceOnline.post raw pre) mid →
      Workspace.Installed (arity (A).catalog) (pub 2) mid → mid (pt).tag.val = tag →
      (mid (pt).ordinal.val).val = loc.first B+pre.length → (mid (pt).rows.val).val = total →
      mid ((pt).directory-1).val = (levelWords L : Word w) → Nonempty (SelectorSite o L pub cap small mid))
    (stored : ∀ i, resident (past++[level o encode i]) (p.next i) (SourceOnline.post (term i).output (tail i)))
    (transfer : ∀ i u v, Agree (levelStart L 0 ≤ ·) u v →
      resident (past++[level o encode i]) (p.next i) u → resident (past++[level o encode i]) (p.next i) v)
    (charges : ∀ i, groupCost (A) pre + groupCost (A) [term i] + groupCost (A) (tail i) ≤ rate) :
    Nonempty (PassRun resident pub (levelWords L : Word w) total cap small rate loc o encode past m) := by
  classical
  obtain ⟨before,agree',bank,tag',ord,rows,stride,charge₀⟩ := deterministicGroup first emptyPre clock bounds
    arityEq baseEq fit preFits.le room agree ready.bank ready.tag ready.ordinalValue ready.totalValue ready.stride
  let site := (install before.segment.memory agree' bank tag' ord rows stride).some
  have live : before.segment.memory (pt).ordinal.val < before.segment.memory (pt).rows.val :=
    Fin.lt_def.mpr (by rw [ord,rows]; exact preFits)
  have inside : (before.segment.memory (pt).ordinal.val).val < directoryRows L := ord ▸ preFits.trans_le room
  let selected := site.interval big bounds arityEq baseEq fit bank tag' live inside
  have mid i := selectorGroupPost selected i (term i) (middle i)
    (by rw [termBits]; exact site.interval_bits big bounds arityEq baseEq fit bank tag' live inside i)
    bounds arityEq baseEq fit preFits room agree' bank tag' ord rows stride
  have doneTail (i : p.step.Choice) : ∃ out : QuietInterval (A) pub cap small (some 0) (selected.cut.part i).memory,
      Boundary resident pub (levelWords L : Word w) total (loc.finish B) (past++[level o encode i])
        (p.next i) out.segment.memory ∧ RAMBuckets.cost Report.probes out.source.logs ≤ groupCost (A) (tail i) := by
    obtain ⟨data,inst,tag₂,ord₂,total₂,stride₂,_⟩ := mid i
    obtain ⟨out,next,_,charge⟩ := boundary_of_group (last i) (emptyTail i) clock bounds arityEq baseEq fit
      ((lengths i).le.trans endFits) room data inst tag₂ ord₂ total₂ stride₂ (stored i) (transfer i)
    exact ⟨out,lengths i ▸ next,charge⟩
  choose after next charge₂ using doneTail
  refine ⟨PassRun.ofIntervals before selected after (fun i => ?_) next⟩
  have charge₁ := (mid i).2.2.2.2.2.2
  exact (Nat.add_le_add (Nat.add_le_add charge₀ charge₁) (charge₂ i)).trans (charges i)

/-- The genuine source worker on the default admitted term suffices to
install that same physical selector for every reached prefix memory. -/
theorem PassRun.ofPacketGroups_oai (pre : List (SourceOnline.Packet (A) w)) (term : p.step.Choice → SourceOnline.Packet (A) w)
    (tail : p.step.Choice → List (SourceOnline.Packet (A) w))
    (first : SourceOnline.Group (A) L (pub 2) small (loc.first B) total raw pre)
    (middle : ∀ i, SourceOnline.Group (A) L (pub 2) small (loc.first B+pre.length) total
      (SourceOnline.post raw pre) [term i])
    (last : ∀ i, SourceOnline.Group (A) L (pub 2) small (loc.first B+pre.length+1) total (term i).output (tail i))
    (emptyPre : ∀ e ∈ pre, e.stage.choices = List.replicate e.stage.choices.length [])
    (emptyTail : ∀ i, ∀ e ∈ tail i, e.stage.choices = List.replicate e.stage.choices.length [])
    (termBits : ∀ i, (term i).stage.choices = List.ofFn (workerTapes o w i))
    (clock : small ≤ cap) (big : Online.Run.ControlBounds (A).plan cap (w := w))
    (bounds : Online.Run.ControlBounds (A).plan small (w := w))
    (arityEq : arity (A).catalog = L.shape.arity) (baseEq : (pub 2).val = L.base) (fit : levelStart L 0 < 2^w)
    (preFits : loc.first B+pre.length < total) (endFits : loc.finish B ≤ total)
    (lengths : ∀ i, loc.first B+pre.length+1+(tail i).length = loc.finish B)
    (room : total ≤ directoryRows L) (agree : Agree (levelStart L 0 ≤ ·) raw m)
    (ready : Boundary resident pub (levelWords L : Word w) total (loc.first B) past X m)
    (worker : WorkerInput o w) (operands : SelectorSite.SourceWorker worker L (term (defaultSelection o)))
    (stored : ∀ i, resident (past++[level o encode i]) (p.next i) (SourceOnline.post (term i).output (tail i)))
    (transfer : ∀ i u v, Agree (levelStart L 0 ≤ ·) u v →
      resident (past++[level o encode i]) (p.next i) u → resident (past++[level o encode i]) (p.next i) v)
    (charges : ∀ i, groupCost (A) pre + groupCost (A) [term i] + groupCost (A) (tail i) ≤ rate) :
    Nonempty (PassRun resident pub (levelWords L : Word w) total cap small rate loc o encode past m) := by
  apply PassRun.ofInstalledPacketGroups pre term tail first middle last emptyPre emptyTail termBits
    clock big bounds arityEq baseEq fit preFits endFits lengths room agree ready _ stored transfer charges
  exact SelectorSite.install_from_packet worker (term (defaultSelection o)) operands (middle (defaultSelection o))
    clock arityEq baseEq fit preFits room

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun.ofPacketGroups_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun.ofPacketGroups_oai.{u_1, u_2}
