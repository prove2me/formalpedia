-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkGeometryHeadBanks.beforeOutput_frame
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:29:18.628765+00:00
-- url     : https://prove2.me/submissions/9e1899c7-b837-4869-a1e4-4cd6206b5127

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
import Theorems.hex_7e.hex_f0.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkBundlePlan_Scheduled_width_footprints
import Theorems.hex_1a.hex_59.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkInput_Run_preparation_footprints

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word code for the greedy descriptor choices

A vertex's record contains a fixed number of forbidden expressions. Each
expression is the xor of the words named by its row of pointers. A color
test uses one pointer to the neighbor's current assignment. The tag tests
in Appendix C use the arc displacement, up to two increments, and the
neighbor's current offset. Zero terms can be supplied by a shared zero cell.
The instruction table is fixed once the degree and row arity are fixed.

Starting from candidate zero, each pass increments the candidate exactly
when it occurs among the forbidden expressions. The length of that list
bounds the number of passes needed, including when entries are repeated.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem Run.nil (s : Word w) (m : Memory w) (rs : Regs w 8) :
    Run s m [] rs rs 0 0 := ⟨[], rfl, rfl, rfl⟩

private theorem Run.append {s : Word w} {m : Memory w} {a b : Code}
    {r t u : Regs w 8} {sa sb pa pb : ℕ}
    (ha : Run s m a r t sa pa) (hb : Run s m b t u sb pb) :
    Run s m (a ++ b) r u (sa + sb) (pa + pb) := by
  obtain ⟨es, he, hse, hpe⟩ := ha
  obtain ⟨fs, hf, hsf, hpf⟩ := hb
  refine ⟨es ++ fs, by simp [trace_append, he, hf], by simp [hse, hsf], ?_⟩
  simp [probes_append, hpe, hpf]

private theorem fetch_run (s : Word w) (m : Memory w) (n : ℕ) (rs : Regs w 8)
    (hu : rs 1 = 1) :
    ∃ out, Run s m (fetch n) rs out (4 * n) (2 * n) ∧
      out 3 = (readExpression m n (rs 3) (rs 4)).1 ∧
      out 4 = (readExpression m n (rs 3) (rs 4)).2 ∧
      ∀ i : Fin 8, i ≠ 3 → i ≠ 4 → i ≠ 7 → out i = rs i := by
  induction n generalizing rs with
  | zero => exact ⟨rs, Run.nil s m rs, rfl, rfl, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let ptr := rs 3
    let addr := m ptr.val
    let val := m addr.val
    let v := BinaryOp.bitXor.eval (rs 4) val
    let mid := Function.update (Function.update (Function.update rs (7 : Fin 8) val) 4 v) 3 (ptr + 1)
    have hmid : Run s m fetchOne rs mid 4 2 := by
      refine ⟨[.read ptr addr, .read addr val, .tick, .tick], ?_, rfl, rfl⟩
      simp (config := { decide := true }) [fetchOne, trace, Op.effect, BinaryOp.eval, hu,
        mid, ptr, addr, val, v, Function.update]
    obtain ⟨out, ho, h3, h4, hk⟩ := ih mid (by simpa [mid] using hu)
    refine ⟨out, ?_, ?_, ?_, fun i a b c => ?_⟩
    · simpa [fetch, Nat.mul_succ, Nat.add_comm] using hmid.append ho
    · simpa [readExpression, mid, ptr, addr, val, v] using h3
    · simpa [readExpression, mid, ptr, addr, val, v] using h4
    · rw [hk i a b c]; simp [mid, Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne c]

private theorem quotient_ne (a b : Word w) :
    BinaryOp.div.eval (a - b) (a - b) = if a = b then 0 else 1 := by
  by_cases he : a = b
  · simp [he, BinaryOp.eval]
  · have h : (a - b).val ≠ 0 := by
      intro hz
      exact he (sub_eq_zero.mp (Fin.ext hz))
    simp [BinaryOp.eval, he, Nat.div_self (Nat.pos_of_ne_zero h)]
    rfl

private theorem compare_run (s : Word w) (m : Memory w) (rs : Regs w 8) :
    ∃ out, Run s m compareWord rs out 3 0 ∧
      out 6 = (if rs 2 = rs 4 then 0 else rs 6) ∧
      ∀ i : Fin 8, i ≠ 5 → i ≠ 6 → out i = rs i := by
  let val := BinaryOp.div.eval (rs 2 - rs 4) (rs 2 - rs 4)
  let out := Function.update (Function.update rs (5 : Fin 8) val) 6 (rs 6 * val)
  refine ⟨out, ⟨[.tick, .tick, .tick], ?_, rfl, rfl⟩, ?_, fun i h5 h6 => ?_⟩
  · simp (config := { decide := true }) [trace, Op.effect, compareWord, val, out, BinaryOp.eval,
      Function.update]
  · by_cases h : rs 2 = rs 4 <;> simp [out, val, quotient_ne, h]
  · simp [out, Function.update_of_ne h5, Function.update_of_ne h6]

private theorem scan_run (s : Word w) (m : Memory w) (arity n : ℕ) (rs : Regs w 8)
    (hu : rs 1 = 1) :
    ∃ out, Run s m (scan arity n) rs out ((4 * arity + 4) * n) (2 * arity * n) ∧
      out 6 = (if rs 2 ∈ readRows m arity n (rs 3) then 0 else rs 6) ∧
      ∀ i : Fin 8, i < 3 → out i = rs i := by
  induction n generalizing rs with
  | zero => exact ⟨rs, Run.nil s m rs, by simp [readRows], fun _ _ => rfl⟩
  | succ n ih =>
    let reset := Function.update rs (4 : Fin 8) 0
    have hreset : Run s m [.constant 4 0] rs reset 1 0 := ⟨[.tick], rfl, rfl, rfl⟩
    obtain ⟨f, hf, hp, hv, hfk⟩ := fetch_run s m arity reset (by simpa [reset] using hu)
    have fp : f 3 = (readExpression m arity (rs 3) 0).1 := by simpa [reset] using hp
    have fv : f 4 = (readExpression m arity (rs 3) 0).2 := by simpa [reset] using hv
    have fkeep (i : Fin 8) (h : i < 3 ∨ i = 6) : f i = rs i := by
      have h3 : i ≠ 3 := by omega
      have h4 : i ≠ 4 := by omega
      have h7 : i ≠ 7 := by omega
      rw [hfk i h3 h4 h7]; simp [reset, Function.update_of_ne h4]
    obtain ⟨c, hc, hc6, hck⟩ := compare_run s m f
    have ck (i : Fin 8) (h : i < 3) : c i = rs i :=
      (hck i (by omega) (by omega)).trans (fkeep i (.inl h))
    obtain ⟨out, ho, ho6, hok⟩ := ih c ((ck 1 (by decide)).trans hu)
    refine ⟨out, ?_, ?_, fun i hi => (hok i hi).trans (ck i hi)⟩
    · have h := ((hreset.append hf).append hc).append ho
      convert h using 1 <;> first | rfl | ring
    · rw [ho6, hc6, ck 2 (by decide), hck 3 (by decide) (by decide), fp,
        fkeep 2 (.inl (by decide)), fkeep 6 (.inr rfl), fv]
      simp only [readRows, List.mem_cons]
      split_ifs <;> simp_all


private theorem pass_run (s : Word w) (m : Memory w) (arity n : ℕ) (rs : Regs w 8)
    (hu : rs 1 = 1) :
    ∃ out, Run s m (pass arity n) rs out ((4 * arity + 4) * n + 4) (2 * arity * n) ∧
      out 2 = (if rs 2 ∈ readRows m arity n (rs 0) then rs 2 + 1 else rs 2) ∧
      out 0 = rs 0 ∧ out 1 = rs 1 := by
  let reset := Function.update (Function.update rs (3 : Fin 8) (rs 0)) 6 (rs 1)
  have hr : Run s m [.copy 3 0, .copy 6 1] rs reset 2 0 := by
    refine ⟨[.tick, .tick], ?_, rfl, rfl⟩
    simp [trace, Op.effect, reset]
  obtain ⟨c, hc, h6, hk⟩ := scan_run s m arity n reset (by simpa [reset] using hu)
  have keep (i : Fin 8) (hi : i < 3) : c i = rs i := by
    rw [hk i hi]; simp [reset, Function.update_of_ne (show i ≠ 3 by omega),
      Function.update_of_ne (show i ≠ 6 by omega)]
  have hflag : c 6 = if rs 2 ∈ readRows m arity n (rs 0) then 0 else 1 := by
    simpa [reset, hu] using h6
  let diff := c 1 - c 6
  let out := Function.update (Function.update c (6 : Fin 8) diff) 2 (c 2 + diff)
  have ht : Run s m [.binary .sub 6 1 6, .binary .add 2 2 6] c out 2 0 := by
    refine ⟨[.tick, .tick], ?_, rfl, rfl⟩
    simp [trace, Op.effect, out, diff, BinaryOp.eval]
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · convert (hr.append hc).append ht using 1 <;> first | rfl | omega
  · by_cases h : rs 2 ∈ readRows m arity n (rs 0) <;>
      simp [out, diff, hflag, keep 1 (by decide), keep 2 (by decide), hu, h]
  · simpa [out] using keep 0 (by decide)
  · simpa [out] using keep 1 (by decide)

private theorem mem_values (x : Word w) (xs : List (Word w)) :
    x.val ∈ xs.map Fin.val ↔ x ∈ xs  := by
  constructor
  · intro h
    obtain ⟨y, hy, hval⟩ := List.mem_map.mp h
    rwa [← Fin.ext hval]
  · exact List.mem_map_of_mem

private theorem passes_run (s : Word w) (m : Memory w) (arity n j : ℕ) (rs : Regs w 8)
    (hu : rs 1 = 1) (hfit : (rs 2).val + j < 2 ^ w) :
    ∃ out, Run s m (passes arity n j) rs out (((4 * arity + 4) * n + 4) * j)
      (2 * arity * n * j) ∧
      (out 2).val = climb ((readRows m arity n (rs 0)).map Fin.val) j (rs 2).val := by
  induction j generalizing rs with
  | zero => exact ⟨rs, Run.nil s m rs, rfl⟩
  | succ j ih =>
    obtain ⟨c, hc, h2, h0, h1⟩ := pass_run s m arity n rs hu
    have hv : (c 2).val = if (rs 2).val ∈ (readRows m arity n (rs 0)).map Fin.val
        then (rs 2).val + 1 else (rs 2).val := by
      simp only [mem_values, h2]
      split_ifs with h
      · have hone : (1 : Word w).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by omega)]
      · rfl
    have hfit' : (c 2).val + j < 2 ^ w := by rw [hv]; split <;> omega
    obtain ⟨out, ho, hval⟩ := ih c (h1.trans hu) hfit'
    refine ⟨out, ?_, ?_⟩
    · simpa [passes, Nat.mul_succ, Nat.add_comm] using hc.append ho
    · rw [hval, h0, hv, climb]

/-- The block reads from the descriptor address in register zero. The stated
event counts include all row dereferences, even for a repeated forbidden word. -/
theorem choose_trace (s : Word w) (m : Memory w) (arity n : ℕ) (rs : Regs w 8)
    (hfit : n < 2 ^ w) :
    ∃ es out, trace Fin.elim0 s (choose arity n) rs m = some (es, out, m) ∧
      es.length = 2 + ((4 * arity + 4) * n + 4) * n ∧
      countProbes es = 2 * arity * n * n ∧
      (out 2).val = climb ((readRows m arity n (rs 0)).map Fin.val) n 0 := by
  let init := Function.update (Function.update rs (1 : Fin 8) 1) 2 0
  have hi : Run s m [.constant 1 1, .constant 2 0] rs init 2 0 := ⟨[.tick, .tick], rfl, rfl, rfl⟩
  obtain ⟨out, ho, hv⟩ := passes_run s m arity n n init (by simp [init]) (by simpa [init] using hfit)
  obtain ⟨es, he, hl, hp⟩ := hi.append ho
  exact ⟨es, out, he, hl, by simpa using hp, by simpa [init] using hv⟩

theorem visit_native (m : Memory w) (base v : Word w) (arity n : ℕ) (hfit : n < 2 ^ w)
    (hvalue : climb ((readRows m arity n (base + 1 + 1)).map Fin.val) n 0 = v.val) :
    Visit m base arity n v := by
  let init : Regs w 8 := Function.update (Function.update (Function.update (fun _ => 0) (0 : Fin 8) base) 1 1) 0 (base + 1 + 1)
  have hhead : trace Fin.elim0 base visitHead (fun _ : Fin 8 => 0) m =
      some ([.tick, .tick, .tick, .tick], init, m) := by
    simp (config := {decide := true}) [visitHead, trace, Op.effect, BinaryOp.eval, init, Function.update]
    rfl
  obtain ⟨es, c, hc, hl, hp, hv⟩ := choose_trace base m arity n init hfit
  have cv : c 2 = v := Fin.ext (by simpa [init, hvalue] using hv)
  let a := m base.val
  let next := m (base + 1).val
  let tailEvents : List (Event w) := [.tick, .read base a, .tick, .tick, .read (base + 1) next, .write a v]
  let out := Function.update (Function.update (Function.update (Function.update (Function.update c (7 : Fin 8) base) 5 a)
    1 1) 7 (base + 1)) 4 next
  let final := writeMemory m a v
  have ht : trace Fin.elim0 base visitTail c m = some (tailEvents, out, final) := by
    simp (config := {decide := true}) [visitTail, trace, Op.effect, BinaryOp.eval, a, next, tailEvents, cv,
      out, final, Function.update]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  let events := ([.tick, .tick, .tick, .tick] ++ es) ++ tailEvents
  have he : trace Fin.elim0 base (visitCode arity n) (fun _ : Fin 8 => 0) m = some (events, out, final) := by
    simp [visitCode, trace_append, hhead, hc, ht, events]
  refine ⟨events, ?_, trace_after he, ?_, ?_⟩
  · let M := visitMachine w arity n
    change execute M.program (1 + (visitCode arity n).length)
      ⟨M.entry, base, fun _ => 0, fun _ => 0⟩ m [] = _
    dsimp only [M, visitMachine]
    rw [execute_template, run_eq_trace, he]
    simp [out, next]
  · simp [events, tailEvents, hl]; omega
  · simp [events, probes_append, tailEvents, countProbes, hp]; omega

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyInit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Emitting greedy operand rows from the level's slot tables

Outgoing and incoming mate arrays are indexed by `vertex * degree + port`.
Each cell contains the packed vertex and port at the opposite incidence.
Displacements use the outgoing slot index. Labels use the vertex index.
The row initializer reads exactly one mate, obtains the neighbor by division,
and writes the one or four operand addresses used by the greedy visitor.

Registers 0–7 carry the vertex index, destination cursor, degree, outgoing
and incoming table bases, displacement base, assignment base and zero cell.
The finite public table holds the local slot numbers and is common to all
vertices and all compression levels of the same degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.SlotGraph

variable {V : Type*} {N w d : ℕ}

private theorem port_fit (order : V ≃ Fin N) (e : V × Fin d) (fit : N * d ≤ 2 ^ w) :
    (order e.1).val * d + e.2.val < 2 ^ w := by
  have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt (order e.1).isLt)
  rw [Nat.succ_mul] at h
  have := e.2.isLt
  omega

private theorem packed_eq {T : PortTables w} {G : SlotGraph V d} {order : V ≃ Fin N}
    {m : Memory w} (rep : T.Represents G order m) (x : V) (i : Fin d) :
    vertexNumber order x * T.degree + slotNumbers w d i.castSucc = portNumber order (x, i) := by
  apply Fin.ext
  have hi : i.val < 2 ^ w := i.isLt.trans (rep.degree ▸ T.degree.isLt)
  have hx := (order x).isLt.trans_le rep.vertices
  have hp := port_fit order (x, i) rep.fits
  have hmul : (order x).val * d < 2 ^ w := (Nat.le_add_right ..).trans_lt hp
  simp [vertexNumber, slotNumbers, portNumber, Fin.val_add, Fin.val_mul, rep.degree,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt hp]

private theorem unpack_eq {T : PortTables w} {G : SlotGraph V d} {order : V ≃ Fin N}
    {m : Memory w} (rep : T.Represents G order m) (e : V × Fin d) :
    BinaryOp.div.eval (portNumber order e) T.degree = vertexNumber order e.1 := by
  have hpos : 0 < d := Nat.zero_lt_of_lt e.2.isLt
  have hv : (portNumber (w := w) order e).val = (order e.1).val * d + e.2.val :=
    Nat.mod_eq_of_lt (port_fit order e rep.fits)
  change Fin.ofNat _ ((portNumber (w := w) order e).val / T.degree.val) = _
  rw [hv, rep.degree, Nat.mul_comm (order e.1).val d, Nat.mul_add_div hpos, Nat.div_eq_of_lt e.2.isLt, Nat.add_zero]
  rfl

private theorem mate_trace (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (m : Memory w) (rep : T.Represents G order m) (s dest : Word w) (rs : Regs w 13)
    (x : V) (t : Bool × Fin d) (h : RowInput T (vertexNumber order x) dest rs) :
    ∃ es out, trace (slotNumbers w d) s (loadMate t.1 t.2) rs m = some (es, out, m) ∧
      es.length = 8 ∧ countProbes es = 1 ∧
      RowInput T (vertexNumber order x) dest out ∧ out 11 = 1 ∧
      out 8 = portNumber order (arcOf G x t) ∧ out 9 = vertexNumber order (neighbor G x t) := by
  obtain ⟨out, i⟩ := t
  have hpack := packed_eq rep x i
  cases out
  all_goals
    simp (config := {decide := true}) [loadMate, trace, Op.effect, BinaryOp.eval, Function.update,
      countProbes, h.vertex, h.degree, h.outgoing, h.incoming, hpack, rep.outgoing, rep.incoming,
      arcOf, neighbor]
  all_goals
    refine ⟨⟨h.vertex, h.dest, h.degree, h.outgoing, h.incoming, h.shifts, h.labels, h.zero⟩, rfl, ?_⟩
    exact unpack_eq rep _

theorem tagOperands_addresses (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (x : V) (t : TagTests d) :
    (tagOperands t).map (operandAddress T G order x t.1) = tagPointers G (T.addresses order) x t := by
  obtain ⟨⟨out, i⟩, a | ⟨a, b⟩⟩ := t
  · cases out <;> cases a <;> rfl
  · cases out <;> cases a <;> cases b <;> rfl


private theorem count_append (es fs : List (Event w)) :
    countProbes (es ++ fs) = countProbes es + countProbes fs := by
  induction es with
  | nil => simp [countProbes]
  | cons e es ih => cases e <;> simp [countProbes, ih, Nat.add_assoc]

private theorem emit_trace (s : Word w) (m : Memory w) (rs : Regs w 13)
    (one : rs 11 = 1) (a : Operand d) :
    ∃ es out, trace (slotNumbers w d) s (emitOperand a) rs m =
      some (es, out, writeMemory m (rs 1) (regValue rs a)) ∧
      es.length = (emitOperand a).length ∧ countProbes es = 1 ∧ out 1 = rs 1 + 1 ∧
      ∀ i : Fin 13, i ≠ 1 → i ≠ 10 → i ≠ 12 → out i = rs i := by
  cases a
  case' increment remote i => cases remote
  all_goals
    simp (config := {decide := true}) [trace, Op.effect, emitOperand, valueCode, BinaryOp.eval, one,
      regValue, countProbes, Function.update]
    intro i h1 h10 h12
    simp_all

private theorem emit_list (s : Word w) (m : Memory w) (rs : Regs w 13)
    (one : rs 11 = 1) (args : List (Operand d)) :
    ∃ es out, trace (slotNumbers w d) s (args.flatMap emitOperand) rs m =
        some (es, out, writeRow m (rs 1) (args.map (regValue rs))) ∧
      es.length = (args.flatMap emitOperand).length ∧ countProbes es = args.length ∧
      out 1 = advance (rs 1) args.length ∧
      ∀ i : Fin 13, i ≠ 1 → i ≠ 10 → i ≠ 12 → out i = rs i := by
  induction args generalizing m rs with
  | nil => exact ⟨[], rs, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  | cons a args ih =>
    obtain ⟨es, mid, he, hl, hp, hd, keep⟩ := emit_trace s m rs one a
    have hval : regValue (d := d) mid = regValue rs := by
      funext b
      cases b
      case' increment remote i => cases remote
      all_goals simp (config := {decide := true}) [regValue, keep]
    obtain ⟨fs, out, hf, hfl, hfp, hout, finalKeep⟩ := ih (writeMemory m (rs 1) (regValue rs a)) mid
      ((keep 11 (by decide) (by decide) (by decide)).trans one)
    refine ⟨es ++ fs, out, ?_, by simp [hl, hfl], by simp [count_append, hp, hfp, Nat.add_comm], ?_,
      fun i h1 h10 h12 => (finalKeep i h1 h10 h12).trans (keep i h1 h10 h12)⟩
    · simp only [List.flatMap_cons, trace_append, he, Option.bind_some, hf, Option.map_some,
        List.map_cons, writeRow, hd, hval]
    · simpa [advance, hd] using hout

/-- The machine reads one directed mate and writes exactly the specified operand
row. No later lookup in this row depends on the overwritten external cells. -/
theorem initRow_trace (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (m : Memory w) (rep : T.Represents G order m) (s dest : Word w) (rs : Regs w 13)
    (x : V) (t : Bool × Fin d) (h : RowInput T (vertexNumber order x) dest rs) (args : List (Operand d)) :
    ∃ es out, trace (slotNumbers w d) s (initRow t args) rs m =
        some (es, out, writeRow m dest (args.map (operandAddress T G order x t))) ∧
      es.length = (initRow t args).length ∧ countProbes es = 1 + args.length ∧
      RowInput T (vertexNumber order x) (advance dest args.length) out := by
  obtain ⟨es, mid, hm, hl, hp, mi, hu, h8, h9⟩ := mate_trace T G order m rep s dest rs x t h
  have hval : regValue mid = operandAddress T G order x t := by
    funext a
    cases a
    case' increment remote i => cases remote
    all_goals simp only [regValue, operandAddress, mi.zero, mi.shifts, mi.labels, mi.degree, mi.vertex,
      Bool.false_eq_true, ↓reduceIte, h8, h9, packed_eq rep]
  obtain ⟨fs, out, hf, hfl, hfp, hout, hk⟩ := emit_list s m mid hu args
  refine ⟨es ++ fs, out, ?_, ?_, by simp [count_append, hp, hfp], ?_⟩
  · simp [initRow, trace_append, hm, hf, mi.dest, hval]
  · simp [initRow, loadMate, hl, hfl]; omega
  · constructor
    all_goals first
      | simpa [mi.dest] using hout
      | rw [hk _ (by decide) (by decide) (by decide)]; first
          | exact mi.vertex | exact mi.degree | exact mi.outgoing | exact mi.incoming
          | exact mi.shifts | exact mi.labels | exact mi.zero

theorem initRow_length_le (t : Bool × Fin d) (args : List (Operand d)) :
    (initRow t args).length ≤ 8 + 6 * args.length := by
  suffices (args.flatMap emitOperand).length ≤ 6 * args.length by
    rw [initRow, List.length_append, show (loadMate t.1 t.2).length = 8 by rfl]
    omega
  induction args with
  | nil => simp
  | cons a args ih =>
    have ha : (emitOperand a).length ≤ 6 := by cases a <;> simp [emitOperand, valueCode]
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega


theorem keep_tables (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (m : Memory w) (dest : Word w) (words : List (Word w)) (fit : dest.val + words.length ≤ 2 ^ w)
    (rep : T.Represents G order m) (free : T.Free (d := d) order dest.val words.length) :
    T.Represents G order (writeRow m dest words) := by
  refine ⟨rep.degree, rep.fits, rep.vertices, fun e => ?_, fun e => ?_⟩
  · rw [writeRow_outside _ _ _ _ fit (free e T.outgoing (by simp))]
    exact rep.outgoing e
  · rw [writeRow_outside _ _ _ _ fit (free e T.incoming (by simp))]
    exact rep.incoming e

theorem advance_val (dest : Word w) (n : ℕ) (fit : dest.val + n < 2 ^ w) :
    (advance dest n).val = dest.val + n := by
  induction n generalizing dest with
  | zero => simp [advance]
  | succ n ih =>
    have hv := next_val dest (by omega)
    rw [advance, ih _ (by omega), hv]; omega

private theorem advance_add (dest : Word w) (a b : ℕ) :
    advance dest (a + b) = advance (advance dest a) b := by
  induction a generalizing dest with
  | zero => simp [advance]
  | succ a ih => rw [Nat.succ_add, advance, advance, ih]

theorem writeRow_append (m : Memory w) (dest : Word w) (xs ys : List (Word w)) :
    writeRow m dest (xs ++ ys) = writeRow (writeRow m dest xs) (advance dest xs.length) ys := by
  induction xs generalizing m dest with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, writeRow, List.length_cons, advance, ih]

theorem initRows_trace (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (s : Word w) (x : V) (rows : OperandRows d) (m : Memory w) (dest : Word w) (rs : Regs w 13)
    (h : RowInput T (vertexNumber order x) dest rs) (rep : T.Represents G order m)
    (fit : dest.val + (rowWords T G order x rows).length < 2 ^ w)
    (free : T.Free (d := d) order dest.val (rowWords T G order x rows).length) :
    let words := rowWords T G order x rows
    ∃ es out, trace (slotNumbers w d) s (initRows rows) rs m =
        some (es, out, writeRow m dest words) ∧
      es.length = (initRows rows).length ∧ countProbes es = rows.length + words.length ∧
      RowInput T (vertexNumber order x) (advance dest words.length) out := by
  induction rows generalizing m dest rs with
  | nil => exact ⟨[], rs, rfl, rfl, rfl, h⟩
  | cons row rows ih =>
    dsimp only
    obtain ⟨t, args⟩ := row
    let words := args.map (operandAddress T G order x t)
    let rest := rowWords T G order x rows
    have hwords : rowWords T G order x ((t, args) :: rows) = words ++ rest := rfl
    have len : words.length = args.length := List.length_map _
    rw [hwords, List.length_append] at fit free
    have hd : (advance dest words.length).val = dest.val + words.length := advance_val dest _ (by omega)
    have left : T.Free (d := d) order dest.val words.length := fun e b hb => by
      obtain hl | hr := free e b hb
      · exact Or.inl hl
      · exact Or.inr (by omega)
    have right : T.Free (d := d) order (advance dest words.length).val rest.length := fun e b hb => by
      obtain hl | hr := free e b hb
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    obtain ⟨es, mid, he, hl, hp, hm⟩ := initRow_trace T G order m rep s dest rs x t h args
    obtain ⟨fs, out, hf, hfl, hfp, ho⟩ := ih (writeRow m dest words) (advance dest words.length) mid
      (by simpa only [len] using hm) (keep_tables T G order m dest words (by omega) rep left)
      (by change (advance dest words.length).val + rest.length < _; omega) right
    refine ⟨es ++ fs, out, ?_, ?_, ?_, ?_⟩
    · simp only [initRows, List.flatMap_cons, hwords, writeRow_append, trace_append, he,
        Option.bind_some]
      change (trace (slotNumbers w d) s (initRows rows) mid (writeRow m dest words)).map _ = _
      rw [hf]; rfl
    · simp only [List.length_append, hl, hfl, initRows, List.flatMap_cons]
    · rw [count_append, hp, hfp, hwords, List.length_append, List.length_cons, len]
      change 1 + args.length + (rows.length + rest.length) = _
      omega
    · simpa only [hwords, List.length_append, advance_add] using ho

theorem initRows_length_le (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (x : V) (rows : OperandRows d) :
    (initRows rows).length ≤ 8 * rows.length + 6 * (rowWords T G order x rows).length := by
  induction rows with
  | nil => simp [initRows, rowWords]
  | cons row rows ih =>
    change ((initRow row.1 row.2) ++ initRows rows).length ≤
      8 * (rows.length + 1) + 6 * ((row.2.map _ ++ rowWords T G order x rows).length)
    rw [List.length_append, List.length_append, List.length_map, Nat.mul_add, Nat.mul_add]
    have h := initRow_length_le row.1 row.2
    omega

theorem rowWords_color (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (x : V) :
    rowWords T G order x (colorOperandRows d) = (colorRows G x (T.addresses (d := d) order).label).flatten := by
  simp [rowWords, colorOperandRows, colorRows, operandAddress, PortTables.addresses,
    Function.comp_def, List.flatMap_def]

theorem rowWords_tag (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (x : V) :
    rowWords T G order x (tagOperandRows d) =
      ((tagTests d).map (tagPointers G (T.addresses order) x)).flatten := by
  simp [rowWords, tagOperandRows, Function.comp_def, List.flatMap_def, tagOperands_addresses]

theorem rowWords_color_length (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (x : V) :
    (rowWords T G order x (colorOperandRows d)).length = 2 * d := by
  simp [rowWords, colorOperandRows, List.flatMap_map]

theorem rowWords_tag_length (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (x : V) :
    (rowWords T G order x (tagOperandRows d)).length = (tagTests d).length * 4 := by
  have h (t : TagTests d) : (tagOperands t).length = 4 := by
    obtain ⟨⟨b,i⟩, a | ⟨a,c⟩⟩ := t <;> rfl
  simp [rowWords, tagOperandRows, List.flatMap_map, h]

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Indexed memory and complete greedy scans

The mutable assignments occupy one word per base vertex. Each fixed-stride
record following those cells contains the assignment's address, the address
of the next record, and the operand pointers read by the native visit. This
layout permits the same fixed instruction table to visit the entire base.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM Compression Compression.SlotGraph

variable {w N width : ℕ} {V A : Type*}

namespace WalkLayout

variable (L : WalkLayout w N width)

theorem initialMemory_field (ptrs : Fin N → List (Word w)) (outside : Memory w)
    (i : Fin N) {t : ℕ} (ht : t < 2 + width) :
    L.initialMemory ptrs outside (L.origin + N + i.val * (2 + width) + t) =
      ((L.record ptrs i)[t]?).getD 0 := by
  let z := L.origin + N + i.val * (2 + width) + t
  have hsub : z - (L.origin + N) = i.val * (2 + width) + t := by dsimp [z]; omega
  have hd : (i.val * (2 + width) + t) / (2 + width) = i.val := by
    rw [Nat.mul_comm i.val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]
  change L.initialMemory ptrs outside z = _
  simp only [initialMemory, ite_eq_right (show ¬z < L.origin by dsimp [z]; omega),
    ite_eq_right (show ¬z < L.origin + N by dsimp [z]; omega), hsub, hd, dite_eq_left i.isLt,
    Nat.mul_add_mod_of_lt ht]

private theorem stores_read (m : Memory w) (start : ℕ) (xs : List (Word w))
    (fit : start + xs.length ≤ 2 ^ w) (h : ∀ t : Fin xs.length, m (start + t.val) = xs[t.val]) :
    Stores m (Fin.ofNat _ start) xs := by
  induction xs generalizing start with
  | nil => trivial
  | cons x xs ih =>
    have hstart : start < 2 ^ w := by simp only [List.length_cons] at fit; omega
    constructor
    · simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt hstart, Fin.val_zero, Nat.add_zero,
        List.getElem_cons_zero] using h 0
    · have hadd : (Fin.ofNat _ start : Word w) + 1 = Fin.ofNat _ (start + 1) := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]
      rw [hadd]
      apply ih (start + 1) (by simp only [List.length_cons] at fit; omega)
      intro t
      simpa [Nat.add_assoc, Nat.add_comm 1] using h t.succ

/-- Writes to the assignment cells preserve all descriptor headers and pointers. -/
theorem Represents.record {ptrs : Fin N → List (Word w)} {outside m : Memory w}
    {encode : A → Word w} {order : V ≃ Fin N} {f : V → A}
    (rep : L.Represents (L.initialMemory ptrs outside) m encode order f)
    (size : ∀ i, (ptrs i).length = width) (i : Fin N) :
    Stores m (L.base i.val) (L.record ptrs i) := by
  have len : (L.record ptrs i).length = 2 + width := by simp [WalkLayout.record, size]; omega
  apply stores_read
  · rw [len]
    have h := Nat.mul_le_mul_right (2 + width) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h
    have := L.fits
    omega
  · intro t
    have ht : t.val < 2 + width := len ▸ t.isLt
    rw [rep.frame _ (.inr (by omega)), L.initialMemory_field ptrs outside i ht,
      List.getElem?_eq_getElem t.isLt, Option.getD_some]

end WalkLayout
end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.color_limit _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.tag_limit _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing a greedy vertex record in a fresh burst call

Eight header words in external memory identify the current level's mate,
displacement and assignment arrays, its first record, and the record stride.
One finite instruction table uses the persistent vertex index to initialize_
its label, write the two header fields and emit all operand rows. It returns
the next vertex index. The public slot-number table is independent of the
graph, the current level and the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression

variable {V : Type*} {N w width d : ℕ}

private theorem index_add (a b : ℕ) :
    (Fin.ofNat _ a : Word w) + Fin.ofNat _ b = Fin.ofNat _ (a + b) := by
  apply Fin.ext
  simp only [Fin.val_ofNat, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem index_mul (a b : ℕ) :
    (Fin.ofNat _ a : Word w) * Fin.ofNat _ b = Fin.ofNat _ (a * b) := by
  apply Fin.ext
  simp only [Fin.val_ofNat, Fin.val_mul, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem base_index (L : WalkLayout w N width) (i : ℕ) :
    L.base 0 + Fin.ofNat _ i * Fin.ofNat _ (2 + width) = L.base i := by
  simp only [WalkLayout.base, Nat.zero_mul, Nat.add_zero, index_mul, index_add]

private theorem base_next (L : WalkLayout w N width) (i : ℕ) :
    L.base i + Fin.ofNat _ (2 + width) = L.base (i+1) := by
  simp only [WalkLayout.base, index_add, Nat.succ_mul, Nat.add_assoc]

private theorem header_written (L : WalkLayout w N width) (T : PortTables w)
    (m : Memory w) (i : Fin N) (d : ℕ) (rs : Regs w 13) (labels : T.labels = Fin.ofNat _ L.origin)
    (h : RowInput T (Fin.ofNat _ i.val) 0 rs) (unit : rs 11 = 1)
    (first : rs 8 = L.base 0) (stride : rs 9 = Fin.ofNat _ (2+width)) :
    ∃ es out, trace (slotNumbers w d) (Fin.ofNat _ i.val) (putHeader d) rs m =
        some (es, out, writeRow (writeMemory m (L.label i) 0) (L.base i.val) [L.label i, L.base (i.val+1)]) ∧
      es.length = 10 ∧ countProbes es = 3 ∧
      RowInput T (Fin.ofNat _ i.val) (L.base i.val + 1 + 1) out := by
  have hl : T.labels + (Fin.ofNat _ i.val) = L.label i := by rw [labels, index_add]; rfl
  simp (config := {decide := true}) [-Fin.ofNat_eq_cast, putHeader, trace, Op.effect, BinaryOp.eval, countProbes, Function.update,
    writeRow, h.vertex, h.labels, unit, first, stride, base_index, base_next, hl]
  exact ⟨h.vertex, rfl, h.degree, h.outgoing, h.incoming, h.shifts, h.labels, h.zero⟩

theorem GraphOutside.free {L : WalkLayout w N width} {T : PortTables w} {order : V ≃ Fin N}
    (g : GraphOutside (d := d) L T order) (start size : ℕ)
    (hstart : L.origin ≤ start) (hend : start + size ≤ L.limit) :
    T.Free (d := d) order start size := by
  intro e b hb
  obtain h | h := g e b hb
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem base_bounds (L : WalkLayout w N width) (i : Fin N) :
    (L.base i.val).val = L.origin + N + i.val * (2 + width) ∧
    (L.base i.val).val + (2 + width) ≤ L.limit := by
  have h := Nat.mul_le_mul_right (2 + width) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have := L.fits
  have hv : L.origin + N + i.val * (2 + width) < 2 ^ w := by omega
  refine ⟨Nat.mod_eq_of_lt hv, ?_⟩
  change (L.origin + N + i.val * (2 + width)) % (2 ^ w) + (2 + width) ≤ L.origin + N + N * (2 + width)
  rw [Nat.mod_eq_of_lt hv]
  omega

/-- Installing a vertex record from loaded controls. Both the low-address
initializer and the scheduler's frame-based initializer run this same suffix. -/
theorem prepareBody_trace (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows : OperandRows d) (m : Memory w) (i : Fin N)
    (labels : T.labels = Fin.ofNat _ L.origin) (rep : T.Represents G order m)
    (space : L.limit < 2 ^ w) (outside : GraphOutside (d := d) L T order)
    (size : (rowWords T G order (order.symm i) rows).length = width)
    (r : Regs w 13) (hr : RowInput T (Fin.ofNat _ i.val) 0 r) (hu : r 11 = 1)
    (hfirst : r 8 = L.base 0) (hstride : r 9 = Fin.ofNat _ (2+width)) :
    let ptrs := fun k : Fin N ↦ rowWords T G order (order.symm k) rows
    ∃ es last, trace (slotNumbers w d) (Fin.ofNat _ i.val) (prepareBody rows) r m =
        some (es, last, writeRow (writeMemory m (L.label i) 0) (L.base i.val) (L.record ptrs i)) ∧
      last 0 = Fin.ofNat _ (i.val+1) ∧ es.length ≤ 12 + 8*rows.length + 6*width ∧
      countProbes es = 3 + rows.length + width := by
  let s : Word w := Fin.ofNat _ i.val
  let b := L.base i.val
  let dest := b + 1 + 1
  let header := [L.label i, L.base (i.val+1)]
  let cleared := writeMemory m (L.label i) 0
  let mid := writeRow cleared b header
  let ptrs := fun k : Fin N => rowWords T G order (order.symm k) rows
  have hlen : (ptrs i).length = width := size
  obtain ⟨bs, bound⟩ := base_bounds L i
  change b.val = _ at bs
  change b.val + (2 + width) ≤ _ at bound
  have hd : dest.val = b.val + 2 := advance_val b 2 (by omega)
  have labBounds : (L.label i).val + 1 ≤ L.limit := by
    simp only [WalkLayout.label_val, WalkLayout.limit]
    have := i.isLt
    omega
  have repClear : T.Represents G order cleared := keep_tables T G order m (L.label i) [0]
    (by change (L.label i).val + 1 ≤ 2^w; omega) rep
    (outside.free _ 1 (by simp) labBounds)
  have repMid : T.Represents G order mid := keep_tables T G order cleared b header
    (by change b.val + 2 ≤ 2 ^ w; omega) repClear (outside.free _ 2 (by omega) (by omega))
  obtain ⟨bEvents, r', hb, hlb, hpb, hr'⟩ := header_written L T m i d r labels hr hu hfirst hstride
  have input : RowInput T (vertexNumber order (order.symm i)) dest r' := by
    simpa [vertexNumber, dest, b] using hr'
  obtain ⟨c, r'', hc, hlc, hpc, hr''⟩ := initRows_trace T G order s (order.symm i) rows mid dest r'
    input repMid (by rw [size]; omega) (outside.free _ _ (by omega) (by rw [size]; omega))
  let final := writeRow mid dest (ptrs i)
  let res := Fin.ofNat (2 ^ w) (i.val + 1)
  have hr0 : r'' 0 = s := by simpa [s, vertexNumber] using hr''.vertex
  have hres : s + 1 = res := index_add i.val 1
  let last := Function.update (Function.update r'' (11 : Fin 13) 1) 0 res
  have ht : trace (slotNumbers w d) s (nextVertex d) r'' final =
      some ([.tick, .tick], last, final) := by
    simp (config := {decide := true}) [-Fin.ofNat_eq_cast, nextVertex, trace, Op.effect, BinaryOp.eval, last, hr0]
    change Function.update (Function.update r'' (11 : Fin 13) 1) 0 (s + 1) = _
    rw [hres]
  let es := (bEvents ++ c) ++ [.tick, .tick]
  have he : trace (slotNumbers w d) s (prepareBody rows) r m = some (es, last, final) := by
    change trace (slotNumbers w d) s (putHeader d) r m = some (bEvents, r', mid) at hb
    change trace (slotNumbers w d) s (initRows rows) r' mid = some (c, r'', final) at hc
    simp [prepareBody, trace_append, hb, hc, ht, es]
  have hfinal : final = writeRow cleared b (L.record ptrs i) := by
    change writeRow (writeRow cleared b header) dest (ptrs i) = writeRow cleared b (header ++ ptrs i)
    rw [writeRow_append]
    rfl
  have hcBound := initRows_length_le T G order (order.symm i) rows
  rw [size] at hcBound hpc
  refine ⟨es, last, hfinal ▸ he, by simp [last, res], ?_, ?_⟩
  · simp [es, hlb, hlc]; omega
  · simp [es, probes_append, hpb, hpc, countProbes]; omega

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing the greedy directory in external memory

After the first `k` calls, the first `k` mutable labels and the first `k`
records agree with the complete directory. The remaining words still have
their original values. In particular, each call sees the original control
words and both directed mate arrays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.WalkLayout

open BurstRAM BurstRAM.PrivateRAM Compression Compression.SlotGraph

variable {w N width d : ℕ} {V C : Type*}
variable (L : WalkLayout w N width)

private theorem stores_iff_fields (m : Memory w) (p : Word w) (xs : List (Word w))
    (fit : p.val + xs.length ≤ 2 ^ w) :
    Stores m p xs ↔ ∀ t : Fin xs.length, m (p.val + t.val) = xs[t.val] := by
  induction xs generalizing p with
  | nil => simp [Stores]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [Stores]
    | cons y ys =>
      have hn : (p + 1).val = p.val + 1 := by
        simp only [List.length_cons] at fit
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 ^ w),
          Nat.mod_eq_of_lt (by omega)]
      rw [Stores, ih _ (by simp only [hn, List.length_cons] at *; omega)]
      simp [Fin.forall_fin_succ, hn, Nat.add_assoc, Nat.add_comm 1]

end CompressorRecords.Greedy.WalkLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyRelocated
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Greedy preparation from an active scheduler frame

The worker receives the slot numbers followed by eight current-level controls.
It loads those controls into registers and runs the shared native record writer.
Both color and tag directories use the same placement of public operands.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.Relocated

open BurstRAM BurstRAM.PrivateRAM Compression PrimedStackRAM

variable {w N width d : ℕ} {V : Type*}

private theorem loaded (L : WalkLayout w N width) (T : PortTables w) (m : Memory w)
    (s : Word w) (d : ℕ) :
    ∃ es rs, trace (publicWords d L T) s (loadControls d) (fun _ ↦ 0) m = some (es,rs,m) ∧
      es.length = 10 ∧ countProbes es = 0 ∧ RowInput T s 0 rs ∧ rs 11 = 1 ∧
      rs 8 = L.base 0 ∧ rs 9 = Fin.ofNat _ (2+width) := by
  simp (config := {decide := true}) [loadControls,trace,Op.effect,countProbes,Function.update,
    publicWords,Fin.addCases_right]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

private theorem trace_slots {r : ℕ} (L : WalkLayout w N width) (T : PortTables w)
    (s : Word w) (ops : List (Op r (d+1))) (rs : Regs w r) (m : Memory w) :
    trace (publicWords d L T) s (ops.map (PrimedCounter.renameOp id (Fin.castAdd 8))) rs m =
      trace (slotNumbers w d) s ops rs m := by
  induction ops generalizing rs m with
  | nil => rfl
  | cons op ops ih =>
    have effect : (PrimedCounter.renameOp id (Fin.castAdd 8) op).effect (publicWords d L T) s rs m =
        op.effect (slotNumbers w d) s rs m := by
      cases op <;> first | rfl | simp [PrimedCounter.renameOp,Op.effect,publicWords]
    simp only [List.map_cons,trace,effect,ih]

open scoped Fin.CommRing

end CompressorRecords.Greedy.Relocated

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLogAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Read and write bounds for native report lists

The bounds compose when report lists are concatenated. A scan that writes
one cell at each ordinal accesses exactly its addressed column.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM SourceTransport
open scoped Fin.CommRing

variable {w : ℕ}

theorem LogAccess.mono {rd wr rd' wr' : ℕ → Prop} {rs : List (Report w)}
    (r : LogAccess rd wr rs) (reads : ∀ x, rd x → rd' x) (writes : ∀ x, wr x → wr' x) :
    LogAccess rd' wr' rs := ⟨fun a v h ↦ reads _ (r.1 a v h), fun a v h ↦ writes _ (r.2 a v h)⟩

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPrepareHeaderAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.color_limit _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.tag_limit _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addresses touched by the relocated greedy initializer

The control-word prefix runs entirely in registers. The next block clears
one label and writes the two words at the beginning of the vertex record.
The final block increments the private cursor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.PrepareAccess

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport Compression
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (putHeader)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (index_add)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (base_index)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (base_next)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (base_bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (nextVertex)

variable {w N width d : ℕ} {V : Type*}

theorem head (L : WalkLayout w N width) (T : PortTables w) (m : Memory w) (i : Fin N)
    (rs : Regs w 13) (labels : T.labels = Fin.ofNat _ L.origin)
    (input : RowInput T (Fin.ofNat _ i.val) 0 rs) (unit : rs 11 = 1)
    (first : rs 8 = L.base 0) (stride : rs 9 = Fin.ofNat _ (2+width))
    {es : List (Event w)} {out : Regs w 13} {mem : Memory w}
    (run : trace (slotNumbers w d) (Fin.ofNat _ i.val) (putHeader d) rs m = some (es,out,mem)) :
    Reads (fun _ ↦ False) es ∧ Writes (Interval L.origin L.limit) es := by
  have lab : T.labels+Fin.ofNat _ i.val = L.label i := by rw [labels,index_add]; rfl
  have x : es = [.tick,.tick,.tick,.tick,.write (L.label i) 0,.write (L.base i.val) (L.label i),
      .tick,.tick,.write (L.base i.val+1) (L.base (i.val+1)),.tick] := by
    have h := congrArg (fun v ↦ v.map Prod.fst) run
    simpa (config := {decide := true}) [-Fin.ofNat_eq_cast,putHeader,trace,Op.effect,
      BinaryOp.eval,Function.update,input.vertex,input.labels,unit,first,stride,base_index,base_next,lab] using h.symm
  rw [x]
  obtain ⟨hb,fit⟩ := base_bounds L i
  have hl : Interval L.origin L.limit (L.label i).val := by
    rw [Interval,L.label_val]; unfold WalkLayout.limit; have := i.isLt; omega
  have hf : L.limit ≤ 2^w := L.fits
  have one : (L.base i.val+1).val = (L.base i.val).val+1 := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w),Nat.mod_eq_of_lt (by omega)]
  constructor <;> intro a v h
  · simp at h
  · simp only [List.mem_cons,List.not_mem_nil,or_false,false_or,reduceCtorEq,Event.write.injEq] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hl
    · exact ⟨by omega,by omega⟩
    · rw [Interval,one]; exact ⟨by omega,by omega⟩

theorem append {rd wr : ℕ → Prop} {es fs : List (Event w)} (p : Reads rd es ∧ Writes wr es)
    (q : Reads rd fs ∧ Writes wr fs) : Reads rd (es++fs) ∧ Writes wr (es++fs) :=
  ⟨fun a v h ↦ (List.mem_append.mp h).elim (p.1 a v) (q.1 a v),
   fun a v h ↦ (List.mem_append.mp h).elim (p.2 a v) (q.2 a v)⟩

end CompressorRecords.Greedy.PrepareAccess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPrepareRowsAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses of greedy row preparation

Each row reads the chosen incidence's mate and then writes the operand
addresses in order. The addresses written into the row may name shifts or
labels. The preparer itself only accesses the two mate arrays and its own
consecutive destination cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.PrepareAccess

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression SourceTransport

open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (valueCode)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (packed_eq)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (mate_trace)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (emit_trace)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (emit_list)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (regValue)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (next_val)

variable {V : Type*} {N w d : ℕ}

private theorem split_trace {r k : ℕ} {pub : Fin k → Word w} {s : Word w} {left right : List (Op r k)}
    {rs mid last : Regs w r} {m midMem finalMem : Memory w} {es logs : List (Event w)}
    (h₁ : trace pub s left rs m = some (es,mid,midMem))
    (h : trace pub s (left++right) rs m = some (logs,last,finalMem)) :
    ∃ fs, trace pub s right mid midMem = some (fs,last,finalMem) ∧ logs = es++fs := by
  rw [trace_append,h₁] at h
  simp only [Option.bind_some, Option.map_eq_some_iff] at h
  obtain ⟨⟨fs,last',final'⟩,ht,he⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨fs,ht,rfl⟩

private theorem operand (s : Word w) (m : Memory w) (rs : Regs w 13) (a : Operand d)
    (rd : ℕ → Prop) {es out m'} (run : trace (slotNumbers w d) s (emitOperand a) rs m = some (es,out,m')) :
    Reads rd es ∧ Writes (fun z ↦ z = (rs 1).val) es := by
  have ht := congrArg (Option.map Prod.fst) run
  cases a
  case' increment remote i => cases remote
  all_goals simp (config := {decide := true}) [trace, Op.effect, valueCode, emitOperand,
    BinaryOp.eval, Function.update] at ht
  all_goals rw [← ht]
  all_goals simp [Reads, Writes, List.mem_cons, Event.write.injEq]

private theorem operands (s : Word w) (m : Memory w) (rs : Regs w 13) (one : rs 11 = 1)
    (args : List (Operand d)) (rd : ℕ → Prop) (fit : (rs 1).val+args.length < 2^w)
    {es out m'} (run : trace (slotNumbers w d) s (args.flatMap emitOperand) rs m = some (es,out,m')) :
    Reads rd es ∧ Writes (fun z ↦ (rs 1).val ≤ z ∧ z < (rs 1).val+args.length) es := by
  induction args generalizing m rs es out m' with
  | nil =>
    have h : es = [] := (Prod.mk.inj (Option.some.inj run)).1.symm
    simp [h, Reads, Writes]
  | cons a args ih =>
    obtain ⟨head,mid,hh,_,_,hd,keep⟩ := emit_trace s m rs one a
    obtain ⟨tail,ht,rfl⟩ := split_trace hh run
    have hv : (mid 1).val = (rs 1).val+1 := hd ▸ next_val (rs 1) (by simp at fit; omega)
    have h₁ := operand s m rs a rd hh
    have h₂ := ih _ mid ((keep 11 (by decide) (by decide) (by decide)).trans one)
      (by simp only [List.length_cons] at fit; omega) ht
    constructor
    · intro x v h
      exact (List.mem_append.mp h).elim (h₁.1 x v) (h₂.1 x v)
    · intro x v h
      simp only [List.length_cons]
      rcases List.mem_append.mp h with hx | hx
      · have := h₁.2 x v hx
        omega
      · have := h₂.2 x v hx
        omega

private theorem mate (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (s : Word w) (x : V) (t : Bool × Fin d) (m : Memory w) (dest : Word w) (rs : Regs w 13)
    (h : RowInput T (vertexNumber order x) dest rs) (rep : T.Represents G order m)
    (rd wr : ℕ → Prop)
    (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val)
    {es out m'} (run : trace (slotNumbers w d) s (loadMate t.1 t.2) rs m = some (es,out,m')) :
    Reads rd es ∧ Writes wr es := by
  have ht := congrArg (Option.map Prod.fst) run
  obtain ⟨b,i⟩ := t
  have packed := packed_eq rep x i
  cases b
  all_goals simp (config := {decide := true}) [loadMate, trace, Op.effect, BinaryOp.eval,
    Function.update, h.vertex, h.degree, h.outgoing, h.incoming, packed] at ht
  all_goals rw [← ht]
  all_goals constructor
  all_goals intro a v ha
  all_goals simp only [List.mem_cons, List.not_mem_nil, Event.read.injEq, reduceCtorEq,
    false_or, or_false] at ha
  all_goals first
    | exact ha.elim
    | obtain ⟨ha,_⟩ := ha; subst a; exact cells (x,i) _ (by simp)

private theorem row (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (s : Word w)
    (x : V) (t : Bool × Fin d) (args : List (Operand d)) (m : Memory w) (dest : Word w) (rs : Regs w 13)
    (h : RowInput T (vertexNumber order x) dest rs) (rep : T.Represents G order m)
    (fit : dest.val+args.length < 2^w) (rd : ℕ → Prop)
    (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val)
    {es out m'} (run : trace (slotNumbers w d) s (initRow t args) rs m = some (es,out,m')) :
    Reads rd es ∧ Writes (fun z ↦ dest.val ≤ z ∧ z < dest.val+args.length) es := by
  obtain ⟨head,mid,hh,_,_,hi,h₁,_⟩ := mate_trace T G order m rep s dest rs x t h
  obtain ⟨tail,ht,rfl⟩ := split_trace hh run
  let wr := fun z ↦ dest.val ≤ z ∧ z < dest.val+args.length
  have hhead := mate T G order s x t m dest rs h rep rd wr cells hh
  have htail := operands s m mid h₁ args rd (hi.dest ▸ fit) ht
  rw [hi.dest] at htail
  exact ⟨fun a v ha ↦ (List.mem_append.mp ha).elim (hhead.1 a v) (htail.1 a v),
    fun a v ha ↦ (List.mem_append.mp ha).elim (hhead.2 a v) (htail.2 a v)⟩

/-- The complete initializer reads only at directed mate cells and writes
only in the half-open interval of the actual row words. -/
theorem rows (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (s : Word w)
    (x : V) (rows : OperandRows d) (m : Memory w) (dest : Word w) (rs : Regs w 13)
    (h : RowInput T (vertexNumber order x) dest rs) (rep : T.Represents G order m)
    (fit : dest.val+(rowWords T G order x rows).length < 2^w)
    (free : T.Free (d := d) order dest.val (rowWords T G order x rows).length)
    (rd : ℕ → Prop) (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val)
    {es out m'} (run : trace (slotNumbers w d) s (initRows rows) rs m = some (es,out,m')) :
    Reads rd es ∧ Writes (fun z ↦ dest.val ≤ z ∧ z < dest.val+(rowWords T G order x rows).length) es := by
  induction rows generalizing m dest rs es out m' with
  | nil =>
    have hnil : es = [] := (Prod.mk.inj (Option.some.inj run)).1.symm
    simp [hnil, Reads, Writes]
  | cons one tail ih =>
    obtain ⟨t,args⟩ := one
    let words := args.map (operandAddress T G order x t)
    let rest := rowWords T G order x tail
    have hwords : (rowWords T G order x ((t,args)::tail)).length = words.length+rest.length :=
      List.length_append
    rw [hwords] at fit free ⊢
    have len : words.length = args.length := List.length_map _
    have hd : (advance dest words.length).val = dest.val+words.length := advance_val _ _ (by omega)
    have left : T.Free (d := d) order dest.val words.length := by
      intro e b hb
      have := free e b hb
      omega
    have right : T.Free (d := d) order (advance dest words.length).val rest.length := by
      intro e b hb
      have := free e b hb
      omega
    obtain ⟨head,mid,hh,_,_,hmid⟩ := initRow_trace T G order m rep s dest rs x t h args
    obtain ⟨next,ht,rfl⟩ := split_trace hh run
    have hhead := row T G order s x t args m dest rs h rep (by omega) rd cells hh
    have htail := ih (writeRow m dest words) (advance dest words.length) mid (len ▸ hmid)
      (keep_tables T G order m dest words (by omega) rep left)
      (by change (advance dest words.length).val+rest.length < _; omega) right ht
    constructor
    · intro a v ha
      exact (List.mem_append.mp ha).elim (hhead.1 a v) (htail.1 a v)
    · intro a v ha
      rcases List.mem_append.mp ha with h₁ | h₂
      · have := hhead.2 a v h₁
        omega
      · have hv := htail.2 a v h₂
        change (advance dest words.length).val ≤ a.val ∧ a.val < (advance dest words.length).val+rest.length at hv
        omega

end CompressorRecords.Greedy.PrepareAccess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPrepareVisitAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.color_limit _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.tag_limit _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Memory accesses of one relocated greedy record writer

The public control-word loader and the final cursor increment have no
external probes. The header and operand writers stay inside the current
walk layout, and the only external reads are the two mate tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.PrepareAccess

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport Compression
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (header_written)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (base_bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (nextVertex)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (putHeader)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.PrepareAccess (split_trace)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.Relocated (loaded)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.Relocated (loadControls)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.Relocated (trace_slots)

variable {w N width d : ℕ} {V : Type*}

private theorem body (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows' : OperandRows d) (m : Memory w) (i : Fin N)
    (labels : T.labels = Fin.ofNat _ L.origin) (rep : T.Represents G order m)
    (space : L.limit < 2^w) (free : GraphOutside (d := d) L T order)
    (size : (rowWords T G order (order.symm i) rows').length = width)
    (rd : ℕ → Prop) (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val)
    (rs : Regs w 13) (input : RowInput T (Fin.ofNat _ i.val) 0 rs) (unit : rs 11 = 1)
    (first : rs 8 = L.base 0) (stride : rs 9 = Fin.ofNat _ (2+width))
    {es out last} (run : trace (slotNumbers w d) (Fin.ofNat _ i.val) (prepareBody rows') rs m =
      some (es,out,last)) : Reads rd es ∧ Writes (Interval L.origin L.limit) es := by
  let s := Fin.ofNat (2^w) i.val
  let b := L.base i.val
  let dest := b+1+1
  let mid := writeRow (writeMemory m (L.label i) 0) b [L.label i,L.base (i.val+1)]
  obtain ⟨bs,bend⟩ := base_bounds L i
  change b.val = _ at bs
  change b.val+(2+width) ≤ L.limit at bend
  have hd : dest.val = b.val+2 := advance_val b 2 (by omega)
  obtain ⟨hs,hregs,hRun,_,_,hstate⟩ := header_written L T m i d rs labels input unit first stride
  change trace (slotNumbers w d) s (putHeader d) rs m = some (hs,hregs,mid) at hRun
  have hacc := head L T m i rs labels input unit first stride hRun
  have table (e : V × Fin d) (x : Word w) (hx : x ∈ [T.outgoing,T.incoming]) :
      mid (x+portNumber order e).val = m (x+portNumber order e).val := by
    rw [← trace_after hRun]
    apply SourceTransport.after_outside m hacc.2
    have := free e x hx
    rintro ⟨ha,hb⟩; omega
  have rep' : T.Represents G order mid :=
    ⟨rep.degree,rep.fits,rep.vertices,fun e ↦ (table e _ (by simp)).trans (rep.outgoing e),
      fun e ↦ (table e _ (by simp)).trans (rep.incoming e)⟩
  have hin : RowInput T (vertexNumber order (order.symm i)) dest hregs := by
    simpa only [vertexNumber,Equiv.apply_symm_apply] using hstate
  have wordsFit : dest.val+(rowWords T G order (order.symm i) rows').length < 2^w := by rw [size]; omega
  have wordsFree := free.free dest.val (rowWords T G order (order.symm i) rows').length (by omega) (by rw [size]; omega)
  obtain ⟨ms,mregs,mRun,_,_,_⟩ := initRows_trace T G order s (order.symm i) rows' mid dest hregs hin rep' wordsFit wordsFree
  have macc := rows T G order s (order.symm i) rows' mid dest hregs hin rep' wordsFit wordsFree rd cells mRun
  change trace _ s ((putHeader d ++ initRows rows') ++ nextVertex d) rs m = _ at run
  rw [List.append_assoc] at run
  obtain ⟨ts,tRun,rfl⟩ := split_trace hRun run
  obtain ⟨ns,nRun,rfl⟩ := split_trace mRun tRun
  have no : countProbes ns = 0 := by
    have h := congrArg (fun z ↦ z.map (countProbes ∘ Prod.fst)) nRun
    simpa (config := {decide := true}) [nextVertex,trace,Op.effect,BinaryOp.eval,Function.update,countProbes] using h.symm
  apply append ⟨fun a v h ↦ (hacc.1 a v h).elim,hacc.2⟩
  apply append _ (FlowFootprint.bounds_of_noProbes rd (Interval L.origin L.limit) no)
  refine ⟨macc.1,fun a v h ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := macc.2 a v h
  rw [size] at h₂
  exact ⟨by omega,by omega⟩

/-- Native single vertex visit and the complete bounds on its external addresses. -/
theorem one (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows' : OperandRows d) (m : Memory w) (i : Fin N)
    (labels : T.labels = Fin.ofNat _ L.origin) (rep : T.Represents G order m)
    (space : L.limit < 2^w) (free : GraphOutside (d := d) L T order)
    (size : (rowWords T G order (order.symm i) rows').length = width)
    (rd : ℕ → Prop) (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val) :
    let P := ((Relocated.preparePass rows').table.instantiate w (Relocated.publicWords d L T)).program
    ∃ es, execute P (1+(Relocated.prepareCode rows').length) (P.start (Fin.ofNat _ i.val)) m [] =
      some ⟨es,some (Fin.ofNat _ (i.val+1))⟩ ∧ Reads rd es ∧ Writes (Interval L.origin L.limit) es := by
  let s := Fin.ofNat (2^w) i.val
  obtain ⟨a,r,ha,_,hpa,hr,hu,hfirst,hstride⟩ := loaded L T m s d
  obtain ⟨b,last,hb,hresult,_,_⟩ := prepareBody_trace L T G order rows' m i labels rep space free size r hr hu hfirst hstride
  have acc := append (FlowFootprint.bounds_of_noProbes rd (Interval L.origin L.limit) hpa)
    (body L T G order rows' m i labels rep space free size rd cells r hr hu hfirst hstride hb)
  refine ⟨a++b,?_,acc⟩
  let M := (template (Relocated.prepareCode rows') 0).instantiate w (Relocated.publicWords d L T)
  change execute M.program (1+(Relocated.prepareCode rows').length) ⟨M.entry,s,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  dsimp only [M]
  rw [execute_template,run_eq_trace,Relocated.prepareCode,trace_append,ha]
  simp only [Option.bind_some,trace_slots,s,hb,Option.map_some,hresult,List.append_nil]

end CompressorRecords.Greedy.PrepareAccess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPrepareScanAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.color_limit _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.tag_limit _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # External accesses of the complete greedy preparation sweep

Each row writer leaves the old mate tables readable for the next row.
The external address bounds therefore hold throughout the native scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.PrepareAccess

open BurstRAM SourceTransport Compression
open scoped Fin.CommRing

variable {w N width d : ℕ} {V : Type*}

theorem scan (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows' : OperandRows d) (m : Memory w)
    (labels : T.labels = Fin.ofNat _ L.origin) (rep : T.Represents G order m)
    (space : L.limit < 2^w) (free : GraphOutside (d := d) L T order)
    (size : ∀ i : Fin N, (rowWords T G order (order.symm i) rows').length = width)
    (rd : ℕ → Prop) (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val)
    (rs : List (Report w))
    (run : runSegment ((Relocated.preparePass rows').table.instantiate w (Relocated.publicWords d L T)).program
      (1+(Relocated.prepareCode rows').length) (some 0) m (List.replicate N []) = some rs) :
    LogAccess rd (Interval L.origin L.limit) rs := by
  let P := ((Relocated.preparePass rows').table.instantiate w (Relocated.publicWords d L T)).program
  let fuel := 1+(Relocated.prepareCode rows').length
  apply OrdinalRun.footprint P fuel (Fin.ofNat (2^w)) N (fun _ ↦ T.Represents G order) rd
    (Interval L.origin L.limit) _ 0 _ m rs (by simp) rep run
  intro j hj mem hRep bits row executed
  let i : Fin N := ⟨j,hj⟩
  obtain ⟨es,he,read,write⟩ := one L T G order rows' mem i labels hRep space free (size i) rd cells
  have eq := (execute_prefix_unique he (show execute P fuel (P.start (Fin.ofNat _ j)) mem ([]++bits) =
    some row from executed)).2
  subst row
  have keep (e : V × Fin d) (b : Word w) (hb : b ∈ [T.outgoing,T.incoming]) :
      after mem es (b+portNumber order e).val = mem (b+portNumber order e).val := by
    apply SourceTransport.after_outside mem write
    have := free e b hb
    rintro ⟨x,y⟩; omega
  exact ⟨rfl,⟨hRep.degree,hRep.fits,hRep.vertices,fun e ↦ (keep e _ (by simp)).trans (hRep.outgoing e),
    fun e ↦ (keep e _ (by simp)).trans (hRep.incoming e)⟩,read,write⟩

end CompressorRecords.Greedy.PrepareAccess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing and reading the current compressor level

The initializer derives both greedy operand directories from the evolving level's
forward and inverse mate arrays. The color reader follows label pointers. The tag
reader additionally uses the zero and outgoing displacement cells already present
in that level. These arrays may occur anywhere outside the current output region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.WalkLayout

open BurstRAM Compression Compression.SlotGraph

variable {w N width d j : ℕ} {V : Type*}

private theorem assignment_addresses (L : WalkLayout w N width) (T : PortTables w)
    (order : V ≃ Fin N) (h : T.labels = Fin.ofNat _ L.origin) :
    (T.addresses (d := d) order).label = L.label ∘ order := by
  funext x
  apply Fin.ext
  simp only [PortTables.addresses, WalkLayout.label, vertexNumber, h, Fin.val_add, Fin.val_ofNat,
    Nat.mod_add_mod, Nat.add_mod_mod, Function.comp_apply]

end CompressorRecords.Greedy.WalkLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Level-zero records of the compressor

Six parallel columns are indexed by a base or actual port number. At either
granularity the outgoing column stores an incoming port, and the incoming
column gives the unique outgoing port. Two additional columns give the base
arc's displacement and the actual arc's width. Every cell in these columns
has a direct address in the current level. To query a width at an incoming
port, follow that port's incoming entry into the width column.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM CursorNetwork Compression CursorRAM

namespace IncidenceDirectory

variable {w a l : ℕ}

theorem Represents.greedy {T : IncidenceDirectory w} {X : State a l} {m : Memory w}
    (rep : T.Represents X m) (labels zero : Word w)
    (hd : 2^a < 2^w) (hfit : Fintype.card X.Base * 2^a ≤ 2^w) :
    (T.greedyTables a labels zero).Represents X.slots.base X.baseIndex m where
  degree := Nat.mod_eq_of_lt hd
  fits := hfit
  vertices := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans hfit
  outgoing := rep.baseOut
  incoming := rep.baseIn

end IncidenceDirectory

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedyLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fresh storage for the shrinking step's color and tag assignments

Both directed mate arrays and the original lane displacement stay in the
input incidence directory. New storage contains the two complete assignment
directories, one projected tag per outgoing base port, and a shared zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy

variable {w a l : ℕ}

theorem tables_rep {X : State a l} {T : IncidenceDirectory w} {m : Memory w} (rep : T.Represents X m)
    (labels zero disps : Word w) (degree : 2 ^ a < 2 ^ w) (baseFits : Fintype.card X.Base * 2 ^ a ≤ 2 ^ w) :
    (tables T a labels zero disps).Represents X.slots.base X.baseIndex m := by
  have h := rep.greedy labels zero degree baseFits
  exact ⟨h.degree,h.fits,h.vertices,h.outgoing,h.incoming⟩

theorem OldBelow.graphOutside {X : State a l} {T : IncidenceDirectory w} {origin width : ℕ}
    (h : OldBelow X T origin) (L : WalkLayout w (Fintype.card X.Base) width) (hle : origin ≤ L.origin)
    (labels zero disps : Word w) : GraphOutside (d := 2 ^ a) L (tables T a labels zero disps) X.baseIndex := by
  intro e b hb
  change b ∈ [T.baseOut,T.baseIn] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Or.inl ((h.cell 0 _ (basePort_lt X e)).trans_le hle)
  · obtain rfl := List.mem_singleton.mp hb
    exact Or.inl ((h.cell 1 _ (basePort_lt X e)).trans_le hle)


end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkTagColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting the shrinking tag increments from the displacement column

Before the greedy tag scan, each base port contributes the tag component of its
old displacement. The worker skips the residual lane bits by division, takes
the low tag bits, and writes a separate column in base-port order. A final call
initializes the zero operand used for absent increments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTagColumn

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
open scoped Fin.CommRing

variable {w a g : ℕ}

theorem row_native (p : Fin 5 → Word w) (i : Word w) (m : Memory w) :
    let P := (extractPass.table.instantiate w p).program
    execute P 14 (P.start i) m [] = some (row p i m) := by
  let M := (template extractOps 0).instantiate w p
  change execute M.program (1+extractOps.length) ⟨M.entry, i, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _
  rw [execute_template]
  simp (config := {decide := true}) [extractOps, run, Op.run, Op.effect, Function.update, BinaryOp.eval,
    row, extract, Report.prepend]

theorem scan_native (p : Fin 5 → Word w) (i n : ℕ) (m : Memory w) :
    let P := (extractPass.table.instantiate w p).program
    runSegment P 14 (some (i : Word w)) m (List.replicate n []) = some (scan p i n m) := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [List.replicate_succ, runSegment, row_native]
    change (runSegment _ _ (some ((i : Word w)+1)) _ _).map _ = _
    rw [← Nat.cast_add_one, ih]
    rfl

section Dispatcher

open OrdinalRun Schedule SourceTransport

private theorem row_footprints (p : Fin 5 → Word w) (m : Memory w) {i B : ℕ} (hi : i < B) :
    Reads (InColumn (p 0) B) (row p (i : Word w) m).events ∧
      Writes (InColumn (p 1) B) (row p (i : Word w) m).events := by
  constructor <;> intro a v h
  · obtain ⟨rfl,_⟩ := (by simpa [row] using h : a = p 0+(i : Word w) ∧ v = _)
    exact ⟨i,hi,rfl⟩
  · obtain ⟨rfl,_⟩ := (by simpa [row] using h : a = p 1+(i : Word w) ∧ v = _)
    exact ⟨i,hi,rfl⟩

/-- The shift scan reads only old base displacements and writes only extracted tags. -/
theorem scan_footprints (p : Fin 5 → Word w) (B : ℕ) (m : Memory w) :
    Reads (InColumn (p 0) B) (eventLog (scan p 0 B m)) ∧
      Writes (InColumn (p 1) B) (eventLog (scan p 0 B m)) := by
  let P := (extractPass.table.instantiate w p).program
  let cursor (i : ℕ) : Word w := i
  apply OrdinalRun.footprint P 14 cursor B (fun _ _ => True) _ _ _ 0 _ m _ (by simp) trivial
    (scan_native p 0 B m)
  intro j hj m _ bits r h
  have eqn := (execute_prefix_unique (row_native p (cursor j) m)
    (show execute P 14 (P.start (cursor j)) m ([] ++ bits) = some r from h)).2
  subst r
  obtain ⟨rd,wr⟩ := row_footprints p m hj
  exact ⟨by simp [cursor,row],trivial,rd,wr⟩

/-- The zero initializer has no read dependency and writes just its own cell. -/
theorem zero_footprints (p : Fin 5 → Word w) :
    Reads (fun _ => False) (eventLog [zeroRow p]) ∧
      Writes (fun x => x = (p 2).val) (eventLog [zeroRow p]) := by
  constructor <;> intro a v h
  · simp [eventLog, zeroRow] at h
  · obtain ⟨rfl,_⟩ := (by simpa [eventLog,zeroRow] using h : a = p 2 ∧ v = 0)
    rfl

end Dispatcher

end CompressorRecords.ShrinkTagColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing the shrinking placement directory from the old incidence table

The tag extraction visits the old outgoing slots and initializes the zero
operand. A color scan and an offset scan then fill their disjoint fresh
directories. The full old displacement word remains available to the
placement worker, while the offset worker sees only the projected tag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy
open scoped Fin.CommRing

variable {w a g : ℕ}

private theorem shifted_port (X : ShrinkingState a g) (origin : ℕ)
    (room : greedyStop origin (Fintype.card X.Base) a < 2 ^ w) (e : X.Base × Fin (2 ^ a)) :
    (CursorRAM.encode w (shiftBase origin (Fintype.card X.Base) a) + IncidenceDirectory.basePort X e).val =
      shiftBase origin (Fintype.card X.Base) a + (IncidenceDirectory.baseOrder X e).val := by
  rw [IncidenceDirectory.basePort_number]
  exact destCell origin _ a w _ room (IncidenceDirectory.baseOrder X e).isLt


namespace Run

variable {X : ShrinkingState a g} {T : IncidenceDirectory w} {origin : ℕ} {m : Memory w} (r : Run X T origin m)

theorem post_reports : after m (eventLog r.reports) = r.post := by
  simp only [reports, eventLog, List.flatMap_append, after, List.foldl_append]
  rfl

end Run

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyProjectionAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Memory used to prepare the shrinking tag operands

The first pass reads the old displacement column and writes the projected
tags. The second pass publishes their zero operand. Both label computations
can still read the old directed incidence tables afterward.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena.Run

open BurstRAM Compression Greedy
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena (projection_frame)

variable {w a g origin : ℕ} {X : ShrinkingState a g} {T : IncidenceDirectory w} {m : Memory w}
variable (r : Run X T origin m)
local notation "N" => Fintype.card X.Base
local notation "D" => (2:ℕ)^a
local notation "limit" => greedyStop origin (Fintype.card X.Base) a
local notation "project" => projectionWords T origin (Fintype.card X.Base) a g

include r in
theorem projection_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) :
    LogAccess (fun z ↦ lo ≤ z ∧ z < limit) (fun z ↦ origin ≤ z ∧ z < limit)
      (ShrinkTagColumn.scan project 0 (N*D) m) := by
  obtain ⟨h₁,h₂,h₃⟩ := bounds origin N a
  change origin+N ≤ _ at h₁
  have fit := r.room
  have old : T.shift.val+N*D ≤ origin := (Nat.add_le_add_left (Nat.mul_le_mul_right D
    (Nat.le_mul_of_pos_right N (Nat.two_pow_pos (packingLaneBits a g)))) _).trans (r.old 2)
  have dst : (project 1).val = shiftBase origin N a := Nat.mod_eq_of_lt (by omega)
  apply LogAccess.mono (ShrinkTagColumn.scan_footprints project (N*D) m)
  · rintro z ⟨i,hi,rfl⟩
    change lo ≤ (T.shift + (i : Word w)).val ∧ (T.shift + (i : Word w)).val < _
    rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
    exact ⟨(low 2).trans (Nat.le_add_right ..),by omega⟩
  · rintro z ⟨i,hi,rfl⟩
    change origin ≤ (project 1+(i : Word w)).val ∧ (project 1+(i : Word w)).val < _
    rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod,dst,Nat.mod_eq_of_lt (by omega)]; omega

include r in
theorem zero_access (lo : ℕ) :
    LogAccess (fun z ↦ lo ≤ z ∧ z < limit) (fun z ↦ origin ≤ z ∧ z < limit)
      [ShrinkTagColumn.zeroRow project] := by
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have fit := r.room
  have zero : (project 2).val = zeroCell origin N a := Nat.mod_eq_of_lt (Nat.lt_of_succ_lt fit)
  apply LogAccess.mono (ShrinkTagColumn.zero_footprints project)
  · exact fun _ hf ↦ hf.elim
  · rintro z rfl; rw [zero]; change origin ≤ shiftBase origin N a+N*D ∧ shiftBase origin N a+N*D < limit; omega

include r in
private theorem degreeFits : D < 2^w := by
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have nd := r.old.baseFits
  have fit := r.room
  exact (Nat.le_mul_of_pos_left _ (Fintype.card_pos : 0<N)).trans_lt (nd.trans_lt (by omega))

include r in
theorem projected_incidence : T.Represents X (projectedMemory X T origin m) := by
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  exact r.old.preserve r.input fun z hz ↦ projection_frame X T origin m r.room r.projection z (by omega)

theorem color_incidence : T.Represents X r.color.post := r.old.preserve r.projected_incidence fun z hz ↦
  r.color.frame z (.inl hz)

include r in
theorem color_tables : (colorTables T origin N a).Represents X.slots.base X.baseIndex
    (projectedMemory X T origin m) := by
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have fit := r.room
  exact tables_rep r.projected_incidence _ _ _ r.degreeFits (r.old.baseFits.trans (by omega))

theorem offset_tables : (tagTables T origin N a).Represents X.slots.base X.baseIndex r.color.post := by
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have fit := r.room
  exact tables_rep r.color_incidence _ _ _ r.degreeFits (r.old.baseFits.trans (by omega))

end CompressorRecords.GreedyArena.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyRecordRanges
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Addresses stored in the color and offset operand records

The color records point to labels in their own arena. The offset records
point to offset labels, projected displacements or the common zero cell.
All of these lie in the newly allocated greedy region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy
open scoped Fin.CommRing

private theorem tagPointers_range {V : Type*} {w d : ℕ} (rd : ℕ → Prop) (G : SlotGraph V d)
    (A : TagAddresses V d w) (x : V) (t : SlotGraph.TagTests d)
    (zero : rd A.zero.val) (disp : ∀ e, rd (A.displacement e).val) (label : ∀ x, rd (A.label x).val) :
    ∀ u ∈ tagPointers G A x t, rd u.val := by
  have incr (y : V) (i : Option (Fin d)) : rd (A.increment y i).val := by
    cases i with
    | none => exact zero
    | some i => exact disp (y,i)
  obtain ⟨⟨b,i⟩,j | ⟨j,k⟩⟩ := t <;> cases b
  all_goals
    intro u hu
    simp only [tagPointers,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> first | exact zero | exact disp _ | exact incr _ _ | exact label _

namespace Run

variable {w a g origin : ℕ} {X : ShrinkingState a g} {T : IncidenceDirectory w}
    {m : Memory w} (r : Run X T origin m)
local notation "n" => Fintype.card X.Base
local notation "L" => colorLayout w origin n a r.room
local notation "K" => tagLayout w origin n a r.room

open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout (assignment_addresses)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena (shifted_port)
include r

/-- Every color operand is the address of a label in the fresh color array. -/
theorem color_pointer_range (x : X.Base) (u : Word w)
    (hu : u ∈ rowWords (colorTables T origin n a) X.slots.base X.baseIndex x (colorOperandRows (2^a))) :
    origin ≤ u.val ∧ u.val < origin+n := by
  rw [rowWords_color, assignment_addresses (d := 2^a) L _ _ rfl] at hu
  obtain ⟨z, hz, huz⟩ := List.mem_flatten.mp hu
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
  obtain rfl := List.mem_singleton.mp huz
  change origin ≤ ((L).label _).val ∧ ((L).label _).val < origin+n
  rw [WalkLayout.label_val]
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (X.baseIndex _).isLt _⟩

/-- Every offset operand points to an offset label, a projected displacement
word or the common zero word, all within the same fresh allocation. -/
theorem tag_pointer_range (x : X.Base) (u : Word w)
    (hu : u ∈ rowWords (tagTables T origin n a) X.slots.base X.baseIndex x (tagOperandRows (2^a))) :
    origin ≤ u.val ∧ u.val < greedyStop origin n a := by
  rw [rowWords_tag] at hu
  obtain ⟨z, hz, huz⟩ := List.mem_flatten.mp hu
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
  have hb := bounds origin n a
  change origin+n ≤ _ ∧ _ at hb
  have room := r.room
  apply tagPointers_range (fun v ↦ origin ≤ v ∧ v < greedyStop origin n a) _ _ _ _ _ _ _ _ huz
  · change origin ≤ zeroCell origin n a % (2^w) ∧ zeroCell origin n a % (2^w) < greedyStop origin n a
    rw [Nat.mod_eq_of_lt (Nat.lt_of_succ_lt room)]
    change origin ≤ shiftBase origin n a+n*2^a ∧ shiftBase origin n a+n*2^a < greedyStop origin n a
    omega
  · intro e
    change origin ≤ (CursorRAM.encode w (shiftBase origin n a) + IncidenceDirectory.basePort X e).val ∧
      (CursorRAM.encode w (shiftBase origin n a) + IncidenceDirectory.basePort X e).val < greedyStop origin n a
    rw [shifted_port X origin room e]
    have he := (IncidenceDirectory.baseOrder X e).isLt
    change _ < n*2^a at he
    omega
  · intro y
    rw [assignment_addresses (d := 2^a) K _ _ rfl]
    simp only [Function.comp_apply, WalkLayout.label_val]
    have hy := (X.baseIndex y).isLt
    change origin ≤ offsetBase origin n a + (X.baseIndex y).val ∧ offsetBase origin n a + (X.baseIndex y).val < greedyStop origin n a
    omega

end Run

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Addresses accessed by the greedy record reader

Every forbidden operand is fetched in two reads, first from the pointer row
and then from the addressed cell. The search repeats those reads from the
same first pointer. At the end it reads the two header words and writes the
chosen value to the destination named in the header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport

open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (fetchOne)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (fetch)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (compareWord)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (compare_run)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (scan)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (pass)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (passes)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (visitHead)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (visitTail)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (advance_add)

variable {w : ℕ}

private theorem AccessRun.append {s : Word w} {m : Memory w} {rd wr : ℕ → Prop}
    {ops more : List (Op 8 0)} {regs mid out : Regs w 8}
    (left : AccessRun s m rd wr ops regs mid) (right : AccessRun s m rd wr more mid out) :
    AccessRun s m rd wr (ops ++ more) regs out := by
  obtain ⟨es, he, rd₁, wr₁⟩ := left
  obtain ⟨fs, hf, rd₂, wr₂⟩ := right
  exact ⟨es ++ fs, by simp [trace_append, he, hf],
    fun a v h ↦ (List.mem_append.mp h).elim (rd₁ a v) (rd₂ a v),
    fun a v h ↦ (List.mem_append.mp h).elim (wr₁ a v) (wr₂ a v)⟩

private theorem AccessRun.quiet {s : Word w} {m : Memory w} {rd wr : ℕ → Prop}
    {ops : List (Op 8 0)} {regs out : Regs w 8} {es : List (Event w)}
    (run : trace Fin.elim0 s ops regs m = some (es,out,m)) (quiet : countProbes es = 0) :
    AccessRun s m rd wr ops regs out := ⟨es, run, FlowFootprint.bounds_of_noProbes rd wr quiet⟩

private theorem fetch_access (s : Word w) (m : Memory w) (rd wr : ℕ → Prop) (n : ℕ)
    (regs : Regs w 8) (one : regs 1 = 1) (pointers : PointerReads m rd (regs 3) n) :
    ∃ out, AccessRun s m rd wr (fetch n) regs out ∧ out 0 = regs 0 ∧ out 1 = 1 ∧
      out 3 = advance (regs 3) n := by
  induction n generalizing regs with
  | zero => exact ⟨regs, .quiet (es := []) rfl rfl, rfl, one, rfl⟩
  | succ n ih =>
    let ptr := regs 3
    let addr := m ptr.val
    let val := m addr.val
    let xor := BinaryOp.bitXor.eval (regs 4) val
    let mid := Function.update (Function.update (Function.update regs (7 : Fin 8) val) 4 xor) 3 (ptr + 1)
    have head : AccessRun s m rd wr fetchOne regs mid := by
      refine ⟨[.read ptr addr, .read addr val, .tick, .tick], ?_, ?_, ?_⟩
      · simp (config := {decide := true}) [fetchOne, trace, Op.effect, BinaryOp.eval, one,
          mid, ptr, addr, val, xor, Function.update]
      · intro a v h
        simp only [List.mem_cons, List.not_mem_nil, Event.read.injEq, reduceCtorEq, or_false] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        exacts [(pointers 0 (by omega)).1, (pointers 0 (by omega)).2]
      · intro a v h; simp at h
    have rest : PointerReads m rd (mid 3) n := by
      intro j hj
      simpa only [mid, Function.update_self, ptr, advance] using pointers (j+1) (by omega)
    obtain ⟨out, run, h₀, h₁, h₃⟩ := ih mid (by simpa [mid] using one) rest
    exact ⟨out, head.append run, by simpa [mid] using h₀, h₁, by simpa [mid, ptr, advance] using h₃⟩

private theorem scan_access (s : Word w) (m : Memory w) (rd wr : ℕ → Prop) (arity n : ℕ)
    (regs : Regs w 8) (one : regs 1 = 1) (pointers : PointerReads m rd (regs 3) (arity*n)) :
    ∃ out, AccessRun s m rd wr (scan arity n) regs out ∧ out 0 = regs 0 ∧ out 1 = 1 := by
  induction n generalizing regs with
  | zero => exact ⟨regs, .quiet (es := []) rfl rfl, rfl, one⟩
  | succ n ih =>
    let reset := Function.update regs (4 : Fin 8) 0
    have head : AccessRun s m rd wr [.constant 4 0] regs reset := .quiet (es := [.tick]) rfl rfl
    have row : PointerReads m rd (reset 3) arity := by
      intro j hj
      simpa [reset] using pointers j (by rw [Nat.mul_succ]; omega)
    obtain ⟨f, fetchRun, f₀, f₁, f₃⟩ := fetch_access s m rd wr arity reset (by simpa [reset] using one) row
    obtain ⟨c, ⟨es, he, _, noProbes⟩, _, keeps⟩ := compare_run s m f
    have compareRun : AccessRun s m rd wr compareWord f c := .quiet he noProbes
    have next : c 3 = advance (regs 3) arity := by
      simpa [reset] using (keeps 3 (by decide) (by decide)).trans f₃
    have remaining : PointerReads m rd (c 3) (arity*n) := by
      intro j hj
      rw [next, ← advance_add]
      exact pointers _ (by rw [Nat.mul_succ]; omega)
    obtain ⟨out, tail, c₀, c₁⟩ := ih c ((keeps 1 (by decide) (by decide)).trans f₁) remaining
    exact ⟨out, ((head.append fetchRun).append compareRun).append tail,
      by simpa [reset] using c₀.trans ((keeps 0 (by decide) (by decide)).trans f₀), c₁⟩

private theorem pass_access (s : Word w) (m : Memory w) (rd wr : ℕ → Prop) (arity n : ℕ)
    (regs : Regs w 8) (one : regs 1 = 1) (pointers : PointerReads m rd (regs 0) (arity*n)) :
    ∃ out, AccessRun s m rd wr (pass arity n) regs out ∧ out 0 = regs 0 ∧ out 1 = 1 := by
  let reset := Function.update (Function.update regs (3 : Fin 8) (regs 0)) 6 (regs 1)
  have head : AccessRun s m rd wr [.copy 3 0, .copy 6 1] regs reset := by
    apply AccessRun.quiet (es := [.tick, .tick]) _ rfl
    simp [reset, trace, Op.effect]
  obtain ⟨c, scanRun, c₀, c₁⟩ := scan_access s m rd wr arity n reset
    (by simpa [reset] using one) (by simpa [reset] using pointers)
  let diff := c 1 - c 6
  let out := Function.update (Function.update c (6 : Fin 8) diff) 2 (c 2 + diff)
  have tail : AccessRun s m rd wr [.binary .sub 6 1 6, .binary .add 2 2 6] c out := by
    apply AccessRun.quiet (es := [.tick, .tick]) _ rfl
    simp [trace, Op.effect, BinaryOp.eval, diff, out]
  exact ⟨out, (head.append scanRun).append tail, by simpa [out, reset] using c₀,
    by simpa [out] using c₁⟩

private theorem passes_access (s : Word w) (m : Memory w) (rd wr : ℕ → Prop) (arity n j : ℕ)
    (regs : Regs w 8) (one : regs 1 = 1) (pointers : PointerReads m rd (regs 0) (arity*n)) :
    ∃ out, AccessRun s m rd wr (passes arity n j) regs out := by
  induction j generalizing regs with
  | zero => exact ⟨regs, .quiet (es := []) rfl rfl⟩
  | succ j ih =>
    obtain ⟨mid, head, m₀, m₁⟩ := pass_access s m rd wr arity n regs one pointers
    obtain ⟨out, tail⟩ := ih mid m₁ (m₀ ▸ pointers)
    exact ⟨out, head.append tail⟩

/-- Read and write support of the native visitor, including the indirect
operand reads of every search pass. Addresses advance in word arithmetic. -/
theorem visit_access (m : Memory w) (base : Word w) (arity n : ℕ) (rd wr : ℕ → Prop)
    (header : rd base.val) (next : rd (base+1).val)
    (words : ∀ j < arity*n, rd (advance (base+1+1) j).val ∧ rd (m (advance (base+1+1) j).val).val)
    (dest : wr (m base.val).val) (r : Report w)
    (native : execute (visitMachine w arity n).program (1 + (visitCode arity n).length)
      ((visitMachine w arity n).program.start base) m [] = some r) :
    Reads rd r.events ∧ Writes wr r.events := by
  let reset := Function.update (Function.update (Function.update (fun _ : Fin 8 => (0 : Word w)) 0 base) 1 1)
    0 (base+1+1)
  have head : AccessRun base m rd wr visitHead (fun _ ↦ 0) reset := by
    apply AccessRun.quiet (es := [.tick,.tick,.tick,.tick]) _ rfl
    simp (config := {decide := true}) [visitHead, trace, Op.effect, BinaryOp.eval, reset, Function.update]
    rfl
  let start := Function.update (Function.update reset (1 : Fin 8) 1) 2 0
  have init : AccessRun base m rd wr [.constant 1 1,.constant 2 0] reset start :=
    .quiet (es := [.tick,.tick]) rfl rfl
  obtain ⟨c, passesRun⟩ := passes_access base m rd wr arity n n start (by simp [start])
    (by simpa [start, reset] using words)
  obtain ⟨es, he, esRead, esWrite⟩ := head.append (init.append passesRun)
  let addr := m base.val
  let resume := m (base+1).val
  let out := Function.update (Function.update (Function.update (Function.update
    (Function.update c (7 : Fin 8) base) 5 addr) 1 1) 7 (base+1)) 4 resume
  let tail : List (Event w) := [.tick, .read base addr, .tick, .tick, .read (base+1) resume, .write addr (c 2)]
  have ht : trace Fin.elim0 base visitTail c m = some (tail, out, writeMemory m addr (c 2)) := by
    simp (config := {decide := true}) [visitTail, trace, Op.effect, BinaryOp.eval, addr, resume, out,
      tail, Function.update]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  have full : trace Fin.elim0 base (visitCode arity n) (fun _ ↦ 0) m =
      some (es ++ tail, out, writeMemory m addr (c 2)) := by
    change trace Fin.elim0 base (visitHead ++ choose arity n) (fun _ ↦ 0) m = _ at he
    simp only [visitCode, trace_append, he, ht, Option.bind_some, Option.map_some]
  let M := visitMachine w arity n
  change execute M.program (1 + (visitCode arity n).length) ⟨M.entry, base, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _ at native
  dsimp only [M, visitMachine] at native
  rw [execute_template, run_eq_trace, full] at native
  have events : es ++ tail = r.events := by simpa using congrArg Report.events (Option.some.inj native)
  rw [← events]
  constructor
  · intro a v h
    rcases List.mem_append.mp h with h | h
    · exact esRead a v h
    · simp only [tail, List.mem_cons, List.not_mem_nil, Event.read.injEq, reduceCtorEq,
        or_false, false_or] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [header, next]
  · intro a v h
    rcases List.mem_append.mp h with h | h
    · exact esWrite a v h
    · simp only [tail, List.mem_cons, List.not_mem_nil, Event.write.injEq, reduceCtorEq,
        or_false, false_or] at h
      exact h.1 ▸ dest

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyWalkValid
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dispatcher guards for the greedy record readers

Every call writes its vertex's label, reads the next cursor from the immutable
record header and leaves the active dispatcher frame intact. Consequently
the guard continues through all records and stops at the first address past
the directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.WalkLayout

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w N width q : ℕ}

private theorem has_visit (m : Memory w) (base : Word w) (arity n : ℕ) (fit : n < 2 ^ w) :
    ∃ value, Visit m base arity n value := by
  obtain ⟨_, regs, _, _, _, h⟩ := choose_trace base m arity n (fun _ ↦ base + 1 + 1) fit
  exact ⟨regs 2, visit_native m base _ arity n fit h.symm⟩

end CompressorRecords.Greedy.WalkLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyReaderAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External memory touched by the greedy readers

As the cursor advances through the directory, only the labels can change.
The immutable row fields determine both the direct field reads and the
addresses of the indirect operand reads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy SourceTransport
open scoped Fin.CommRing

namespace Assignment

variable {w N width d arity n : ℕ} {V A : Type*}
variable {L : WalkLayout w N width} {T : PortTables w} {G : SlotGraph V d} {order : V ≃ Fin N}
    {rows : OperandRows d} {m : Memory w} {encode : A → Word w} {label : V → A}

open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout (has_visit)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (base_bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout (stores_iff_fields)

/-- Reads in each prepared row are direct header or pointer reads, or indirect
reads at one of the row's operand addresses. Writes affect only label cells. -/
theorem read_access (r : Assignment L T G order rows arity n m encode label)
    (size : ∀ i : Fin N, (rowWords T G order (order.symm i) rows).length = width)
    (used : arity*n = width) (fit : n < 2^w) (space : L.limit < 2^w)
    (rd wr : ℕ → Prop)
    (dir : ∀ z, L.origin ≤ z → z < L.limit → rd z)
    (ptr : ∀ i : Fin N, ∀ p ∈ rowWords T G order (order.symm i) rows, rd p.val)
    (labels : ∀ i : Fin N, wr (L.label i).val) :
    LogAccess rd wr r.reads := by
  let ptrs := fun i : Fin N ↦ rowWords T G order (order.symm i) rows
  let initial := L.initialMemory ptrs m
  let fixed (mem : Memory w) := ∀ z, z < L.origin ∨ L.origin+N ≤ z → mem z = initial z
  let P := (visitMachine w arity n).program
  let fuel := 1+(visitCode arity n).length
  have scan (left k : ℕ) (stop : k+left = N) (mem : Memory w) (keep : fixed mem)
      (rs : List (Report w)) (run : runSegment P fuel (some (L.base k)) mem (List.replicate left []) = some rs) :
      LogAccess rd wr rs := by
    induction left generalizing k mem rs with
    | zero =>
      have empty : [] = rs := Option.some.inj run
      subst rs
      exact ⟨fun _ _ h ↦ False.elim (List.not_mem_nil h), fun _ _ h ↦ False.elim (List.not_mem_nil h)⟩
    | succ left ih =>
      let i : Fin N := ⟨k, by omega⟩
      let b := L.base k
      have repr : L.Represents initial mem id (Equiv.refl (Fin N)) (fun j ↦ mem (L.label j).val) :=
        ⟨fun _ ↦ rfl,keep⟩
      obtain ⟨dst, next, stored⟩ := repr.record L size i
      obtain ⟨bs, bound⟩ := base_bounds L i
      change b.val = _ at bs
      change b.val+(2+width) ≤ L.limit at bound
      have b1 : (b+1).val = b.val+1 := advance_val b 1 (by omega)
      have b2 : (b+1+1).val = b.val+2 := advance_val b 2 (by omega)
      have values := (stores_iff_fields mem (b+1+1) (ptrs i) (by rw [b2,size i]; omega)).mp stored
      have args (j : ℕ) (hj : j < arity*n) :
          rd (advance (b+1+1) j).val ∧ rd (mem (advance (b+1+1) j).val).val := by
        have pos : j < width := used ▸ hj
        have addr : (advance (b+1+1) j).val = (b+1+1).val+j := advance_val _ _ (by omega)
        rw [addr]
        refine ⟨dir _ (by omega) (by omega), ?_⟩
        have idx : j < (ptrs i).length := (size i).symm ▸ pos
        rw [values ⟨j,idx⟩]
        exact ptr i _ (List.getElem_mem idx)
      obtain ⟨v, es, he, hm, _⟩ := has_visit mem b arity n fit
      have access := Greedy.visit_access mem b arity n rd wr (dir _ (by omega) (by omega))
        (dir _ (by omega) (by omega)) args (dst ▸ labels i) _ he
      rw [show mem b.val = L.label i from dst] at hm
      rw [show mem (b+1).val = L.base (k+1) from next] at he
      rw [List.replicate_succ,runSegment,he] at run
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp run
      have nextKeep : fixed (after mem es) := by
        intro z hz
        rw [hm]
        have away : z ≠ (L.label i).val := by rw [WalkLayout.label_val]; have := i.isLt; omega
        exact (ite_eq_right away).trans (keep z hz)
      obtain ⟨tr, tw⟩ := ih _ (by omega) _ nextKeep _ ht
      exact ⟨fun a v ha ↦ (List.mem_append.mp ha).elim (access.1 a v) (tr a v),
        fun a v ha ↦ (List.mem_append.mp ha).elim (access.2 a v) (tw a v)⟩
  apply scan N 0 (Nat.zero_add _) initial (fun _ _ ↦ rfl)
  simpa only [r.prepMemory] using r.readRun

end Assignment

namespace Run

variable {w a g origin : ℕ} {X : ShrinkingState a g} {T : IncidenceDirectory w}
    {m : Memory w} (r : Run X T origin m)
local notation "n" => Fintype.card X.Base

/-- Both direct record reads and indirect color-label reads are above the
old-column lower bound. Every write is to the fresh greedy allocation. -/
theorem color_read_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) :
    LogAccess (fun z ↦ lo ≤ z ∧ z < greedyStop origin n a)
      (fun z ↦ origin ≤ z ∧ z < greedyStop origin n a) r.color.reads := by
  have ho := r.old 0
  have hl := low 0
  have hb := bounds origin n a
  change origin+n ≤ _ ∧ _ at hb
  have room := r.room
  apply r.color.read_access (fun i ↦ rowWords_color_length _ _ _ _) (Nat.one_mul _)
    (colorFits origin n a w Fintype.card_pos r.room)
    (by change offsetBase origin n a < 2^w; omega)
  · intro z hz hz'
    change origin ≤ z at hz
    change z < offsetBase origin n a at hz'
    exact ⟨by omega, by omega⟩
  · intro i p hp
    have range := r.color_pointer_range _ _ hp
    exact ⟨by omega, by omega⟩
  · intro i
    rw [WalkLayout.label_val]
    change origin ≤ origin+i.val ∧ origin+i.val < greedyStop origin n a
    have := i.isLt
    exact ⟨by omega, by omega⟩

/-- The offset reader dereferences only offset labels, projected displacement
words and the shared zero, and writes within the fresh allocation. -/
theorem tag_read_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) :
    LogAccess (fun z ↦ lo ≤ z ∧ z < greedyStop origin n a)
      (fun z ↦ origin ≤ z ∧ z < greedyStop origin n a) r.offsets.reads := by
  have ho := r.old 0
  have hl := low 0
  have hb := bounds origin n a
  change origin+n ≤ _ ∧ _ at hb
  have room := r.room
  have big := Nat.le_mul_of_pos_left (2+4*WalkLayout.tagCount (2^a)) (Fintype.card_pos (α := X.Base))
  have fit : WalkLayout.tagCount (2^a) < 2^w := by
    unfold shiftBase at hb
    omega
  apply r.offsets.read_access (fun i ↦ by rw [rowWords_tag_length,tagTests_length,Nat.mul_comm]) rfl fit
    (by change shiftBase origin n a < 2^w; omega)
  · intro z hz hz'
    change offsetBase origin n a ≤ z at hz
    change z < shiftBase origin n a at hz'
    exact ⟨by omega, by omega⟩
  · intro i p hp
    have range := r.tag_pointer_range _ _ hp
    exact ⟨by omega, range.2⟩
  · intro i
    rw [WalkLayout.label_val]
    change origin ≤ offsetBase origin n a+i.val ∧ offsetBase origin n a+i.val < greedyStop origin n a
    have := i.isLt
    exact ⟨by omega, by omega⟩

end Run

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPacketFootprints
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical memory bounds for the six greedy packets

The color and offset initializers read the old forward and inverse mate
columns and write their own directories. Together with tag projection,
zero publication and the two readers, each stage reads from the level
data and writes only into the fresh greedy allocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Compression Greedy GreedyArena
open scoped Fin.CommRing

variable {w a g origin : ℕ} {X : ShrinkingState a g} {T : IncidenceDirectory w}
    {m : Memory w} (r : GreedyArena.Run X T origin m)

local notation "N" => Fintype.card X.Base
local notation "limit" => greedyStop origin N a

namespace GreedyArena.Run

include r in
private theorem mate_cells (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val)
    (e : X.Base × Fin (2^a)) (b : Word w) (hb : b ∈ [T.baseOut, T.baseIn]) :
    PrepareAccess.Interval lo limit (b + portNumber X.baseIndex e).val := by
  have col (c : Fin 6) : PrepareAccess.Interval lo limit (T.column c + portNumber X.baseIndex e).val := by
    have idx : (portNumber (w := w) X.baseIndex e).val < N * 2^a := by
      change (IncidenceDirectory.basePort (w := w) X e).val < _
      rw [IncidenceDirectory.basePort_number]
      exact (Nat.mod_le _ _).trans_lt (IncidenceDirectory.baseOrder X e).isLt
    have bound := r.old c
    have mul := Nat.mul_le_mul_right (2^a) (Nat.le_mul_of_pos_right N (Nat.two_pow_pos (packingLaneBits a g)))
    have room := r.room
    have h := bounds origin N a
    change origin+N ≤ _ ∧ _ at h
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
    exact ⟨(low c).trans (Nat.le_add_right ..), by omega⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact col 0
  · obtain rfl := List.mem_singleton.mp hb
    exact col 1

/-- The relocated color initializer reads old mates and writes only its fresh
color labels, headers and operand pointers. -/
theorem color_prepare_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) :
    LogAccess (PrepareAccess.Interval lo limit) (PrepareAccess.Interval origin limit) r.color.prep := by
  let L := colorLayout w origin N a r.room
  let U := colorTables T origin N a
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have room := r.room
  have src := PrepareAccess.scan L U X.slots.base X.baseIndex (colorOperandRows (2^a))
    (projectedMemory X T origin m) rfl r.color_tables
    (by change offsetBase origin N a < 2^w; omega) (r.old.graphOutside L le_rfl _ _ _)
    (fun _ ↦ rowWords_color_length _ _ _ _) (PrepareAccess.Interval lo limit) (mate_cells r lo low) _ r.color.prepRun
  exact src.mono (fun _ hz ↦ hz) (fun x ⟨h₁,h₂⟩ ↦ by
    change origin ≤ x at h₁
    change x < offsetBase origin N a at h₂
    exact ⟨h₁, by omega⟩)

/-- The offset initializer follows the same old mate columns and writes its
disjoint offset directory. -/
theorem tag_prepare_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) :
    LogAccess (PrepareAccess.Interval lo limit) (PrepareAccess.Interval origin limit) r.offsets.prep := by
  let L := tagLayout w origin N a r.room
  let U := tagTables T origin N a
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have room := r.room
  have src := PrepareAccess.scan L U X.slots.base X.baseIndex (tagOperandRows (2^a))
    r.color.post rfl r.offset_tables
    (by change shiftBase origin N a < 2^w; omega)
    (r.old.graphOutside L (by change origin ≤ offsetBase origin N a; omega) _ _ _)
    (fun _ ↦ by rw [rowWords_tag_length, tagTests_length, Nat.mul_comm]) (PrepareAccess.Interval lo limit)
    (mate_cells r lo low) _ r.offsets.prepRun
  exact src.mono (fun _ hz ↦ hz) (fun x ⟨h₁,h₂⟩ ↦ by
    change offsetBase origin N a ≤ x at h₁
    change x < shiftBase origin N a at h₂
    exact ⟨by omega, by omega⟩)

end GreedyArena.Run

namespace GreedyVisit

/-- Per-packet memory bounds in native execution order. The lower read bound
may be any common lower bound for the six old incidence columns. -/
theorem packet_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) (j : Stage) :
    LogAccess (PrepareAccess.Interval lo limit) (PrepareAccess.Interval origin limit) (packetReports r j) := by
  cases j with
  | extract => exact r.projection_access lo low
  | zero => exact r.zero_access lo
  | colorPrepare => exact r.color_prepare_access lo low
  | colorRead => exact r.color_read_access lo low
  | tagPrepare => exact r.tag_prepare_access lo low
  | tagRead => exact r.tag_read_access lo low

end GreedyVisit

end CompressorRecords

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleWidthScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sorting the old widths by absolute bundle and rank

One burst call per old outgoing port reads its bucket, its rank, and its width.
It copies the width directly into that rank of the corresponding bundle row.
Each row is visited in old-port scan order but is stored in sorted key order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleWidthScatter

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData BundleLists

variable {w : ℕ}

private theorem filled_step {p : Fin 5 → Word w} {initial m : Memory w} {k A : ℕ}
    {payload : Word w → Word w → Word w} (reg : Regions p initial A)
    (prior : Filled p initial m k payload) (hk : k < A) :
    Filled p initial (writeMemory m (outAddress p m (word k))
      (payload (word k) (width p m (word k)))) (k+1) payload := by
  have read (t : Fin 3) : m (source p t (word k)).val = initial (source p t (word k)).val :=
    prior.frame _ (fun j hj ↦ reg.apart t k hk j (hj.trans hk))
  have ha : outAddress p m (word k) = outAddress p initial (word k) := by simp only [outAddress, read]
  have hw : width p m (word k) = width p initial (word k) := read 2
  rw [ha,hw]
  constructor
  · intro j hj
    by_cases he : j = k
    · simp [he,writeMemory]
    · have hne : (outAddress p initial (word j)).val ≠ (outAddress p initial (word k)).val :=
        fun h ↦ he (reg.unique j (by omega) k hk (Fin.ext h))
      simpa only [writeMemory, ite_eq_right hne] using prior.readback j (by omega)
  · intro a outside
    rw [writeMemory, ite_eq_right (outside k (by omega))]
    exact prior.frame _ (fun j hj ↦ outside j (by omega))

/-- Scatter a word computed from the port index and the third input column.
All workers using this layout share the same address, frame and cost proof. -/
theorem scatter_values {C : Type*} (program : Program w C) (fuel ticks : ℕ)
    (p : Fin 5 → Word w) (initial : Memory w) (A : ℕ) (reg : Regions p initial A)
    (payload : Word w → Word w → Word w)
    (worker : ∀ (mem : Memory w) (i : Word w), ∃ es,
      execute program fuel (program.start i) mem [] = some ⟨es,some (i+1)⟩ ∧
      after mem es = writeMemory mem (outAddress p mem i) (payload i (width p mem i)) ∧
      es.length = ticks ∧ countProbes es = 4) :
    ∃ rs, runSegment program fuel (some 0) initial (List.replicate A []) = some rs ∧
      endState (some 0) rs = some (word A) ∧ Filled p initial (after initial (eventLog rs)) A payload ∧
      rs.length = A ∧ (∀ r ∈ rs, r.events.length = ticks ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*A := by
  have aux (n k : ℕ) (m : Memory w) (prior : Filled p initial m k payload) (hk : k+n ≤ A) :
      ∃ rs, runSegment program fuel (some (word k)) m (List.replicate n []) = some rs ∧
        endState (some (word k)) rs = some (word (k+n)) ∧ Filled p initial (after m (eventLog rs)) (k+n) payload ∧
        rs.length = n ∧ (∀ r ∈ rs, r.events.length = ticks ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*n := by
    induction n generalizing k m with
    | zero => exact ⟨[],rfl,rfl,prior,rfl,by simp,rfl⟩
    | succ n ih =>
      obtain ⟨es,he,hm,hl,hp⟩ := worker m (word k)
      let r : Report w := ⟨es,some (word k+1)⟩
      have hn : word (w := w) k+1 = word (k+1) := by
        apply Fin.ext
        simp [word, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
      have eqn : (k+1)+n = k+(n+1) := by omega
      have next : Filled p initial (after m es) (k+1) payload := hm ▸ filled_step reg prior (by omega)
      obtain ⟨rs,hr,hs,hf,hlen,hw,hc⟩ := ih (k+1) (after m es) next (by omega)
      refine ⟨r::rs, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
      · rw [List.replicate_succ, runSegment, he, hn]
        simpa only [r, hn, Option.map_some] using congrArg (Option.map (r :: ·)) hr
      · change endState (some (word k+1)) rs = _
        rw [hn,hs,eqn]
      · change Filled p initial ((es ++ eventLog rs).foldl BurstRAM.update m) _ payload
        rw [List.foldl_append, ← eqn]; exact hf
      · intro s h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨hl,hp⟩
        · exact hw s h
      · rw [RAMBuckets.cost, show r.probes = 4 from hp, hc, Nat.mul_succ]; omega
  simpa only [word, Fin.ofNat_zero, Nat.zero_add] using aux A 0 initial ⟨by simp, fun _ _ ↦ rfl⟩ (by omega)

variable {V H Tag L : Type} {d c n A : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (dd : P.ThickNumbering)

private theorem arc_eq_of_rank {a a' : Arc V H Tag L d c}
    (h : bucketOf P a = bucketOf P a') (r : rankOf P cd dd a = rankOf P cd dd a') : a = a' := by
  rw [rank_at P cd dd h, rank_at P cd dd (a := a') rfl] at r
  exact congrArg Subtype.val ((fiberNumber P cd dd _).injective (Fin.ext r))

variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

private theorem slot_lt {p : Fin 5 → Word w} (layout : Layout p A n d c)
    (a : Arc V H Tag L d c) : rankOf P cd dd a < (p 3).val := by
  apply (fiberNumber P cd dd _ ⟨a,rfl⟩).isLt.trans_le
  apply le_trans _ layout.slots
  cases bucketOf P a with
  | inl b => change 2^c*d/4 ≤ 3*(2^c*d)/4; omega
  | inr b => rfl

private theorem offset_lt {p : Fin 5 → Word w} (layout : Layout p A n d c)
    (a : Arc V H Tag L d c) : offset P cd dd site (p 3).val a < (n*d+n*d)*(p 3).val := by
  have hb := Nat.mul_le_mul_right (p 3).val (bucketIndex site (bucketOf P a)).isLt
  rw [Nat.succ_mul] at hb
  have hs := slot_lt P cd dd layout a
  dsimp [offset]
  omega

theorem output_eq {p : Fin 5 → Word w} {initial : Memory w} {old : Arc V H Tag L d c → ℕ}
    (layout : Layout p A n d c) (h : RankedInput P cd dd arcs site p initial old)
    (a : Arc V H Tag L d c) : (outAddress p initial (arcWord arcs a)).val =
      (p 4).val + offset P cd dd site (p 3).val a := by
  rw [outAddress,h.owners,h.ranks]
  have hs := slot_lt P cd dd layout a
  have fit := layout.rectangle
  have bound := offset_lt P cd dd site layout a
  dsimp [offset] at bound ⊢
  rw [Fin.val_add, Fin.val_add, Fin.val_mul, Fin.val_natCast, Fin.val_natCast,
    Nat.mod_eq_of_lt ((bucketIndex site _).isLt.trans_le layout.bucketsFit),
    Nat.mod_eq_of_lt (hs.trans (p 3).isLt), Nat.mod_add_mod, Nat.mod_eq_of_lt (show (bucketIndex site (bucketOf P a)).val * (p 3).val < 2^w by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem offset_inj {p : Fin 5 → Word w} (layout : Layout p A n d c) :
    Function.Injective (offset P cd dd site (p 3).val) := by
  intro a a' he
  have h := slot_lt P cd dd layout a
  have h' := slot_lt P cd dd layout a'
  unfold offset at he
  have hr := congrArg (· % (p 3).val) he
  rw [Nat.mul_add_mod_of_lt h,Nat.mul_add_mod_of_lt h'] at hr
  rw [hr, Nat.add_right_cancel_iff] at he
  have hq := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt h) he
  exact arc_eq_of_rank P cd dd ((bucketIndex site).injective (Fin.ext hq)) hr

theorem regions_of_layout {p : Fin 5 → Word w} {initial : Memory w} {old : Arc V H Tag L d c → ℕ}
    (layout : Layout p A n d c) (h : RankedInput P cd dd arcs site p initial old) : Regions p initial A := by
  have eqv (j : ℕ) (hj : j < A) :
      (outAddress p initial (word j)).val = (p 4).val + offset P cd dd site (p 3).val (arcs.symm ⟨j,hj⟩) := by
    simpa [arcWord] using output_eq P cd dd arcs site layout h (arcs.symm ⟨j,hj⟩)
  constructor
  · intro t j hj l hl
    have ht := layout.sourceFits t
    have hr := offset_lt P cd dd site layout (arcs.symm ⟨l,hl⟩)
    rw [eqv l hl, source, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    rcases layout.apart t with hs | hs <;> omega
  · intro j hj l hl e
    have he := congrArg Fin.val e
    rw [eqv j hj, eqv l hl, Nat.add_left_cancel_iff] at he
    have ha := offset_inj P cd dd site layout he
    exact congrArg Fin.val (arcs.symm.injective ha)

end CompressorRecords.BundleWidthScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

namespace Run

variable {X T start} {m : Memory w} (r : Run X T start m)

private theorem after_append (mem : Memory w) (x y : List (Report w)) :
    after mem (eventLog (x++y)) = after (after mem (eventLog x)) (eventLog y) := by
  simp only [eventLog,List.flatMap_append,after,List.foldl_append]

theorem post_reports : after m (eventLog r.reports) = r.post := by
  simp only [reports,after_append,r.greedy.post_reports]
  rfl

end Run

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkMotifAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute role-table identifiers in dense CD piece order

A source port gives its residual lane by division by the old degree and
reduction modulo the lane radix. Append this lane to its normalized CD key
and scatter the resulting word by classified owner and sorted rank. The
preceding rectangle receives the thick wires' auxiliary words. The CD
rectangle has one entry for every motif and no holes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.MotifAbsolute

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open BundleLists BundleKeys BundleWidthScatter

variable {w : ℕ}

theorem native (p : Fin 7 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 25 (M.program.start i) m [] = some ⟨events p m i,some (i+1)⟩ := by
  change execute ((template visit 0).instantiate w p).program (1+visit.length)
    ⟨_,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template, run_eq_trace]
  rfl

theorem run (p : Fin 7 → Word w) (initial : Memory w) (A : ℕ) (reg : Regions (columns p) initial A) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 25 (some 0) initial (List.replicate A []) = some rs ∧
      endState (some 0) rs = some (word A) ∧ Filled (columns p) initial (after initial (eventLog rs)) A (payload p) ∧
      rs.length = A ∧ (∀ r ∈ rs, r.events.length = 24 ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*A := by
  apply scatter_values _ _ _ (columns p) initial A reg (payload p)
  exact fun m i ↦ ⟨events p m i,native p m i,rfl,rfl,rfl⟩

variable {V H Tag L : Type} {d c n : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]

theorem denseIndex_val (P : PackingData V H Tag L d c) (site : Site V Tag L ≃ Fin n)
    (cd : P.BundleNumbering) (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d) (x : P.MotifFiber b) :
    (denseIndex P site cd x.1).val = (portIndex site b).val*pieceCount d c + (cd b x).val := by
  rcases x with ⟨x,hx⟩
  subst b
  change _ + _ * _ = _ * _ + _
  ac_rfl

variable {a g N : ℕ} (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin N)

local notation "P" => orderedDyadicPacking G order
local notation "D" => 2^a
local notation "C" => Shrink.colors a
local notation "J" => Shrink.J a
local notation "A" => (N*2^(packingLaneBits a g))*D
local notation "B" => numBundles N a g
local notation "Q" => pieceCount D C
local notation "arcs" => oldArcOrder (a := a) (g := g) order
local notation "sites" => Shrink.packedIndex (a := a) (g := g) order

private theorem lane_value (e : OldArc V a g) :
    (arcs e).val / D % 2^g = (bitWordFinEquiv g e.1.1.2.2).val := by
  rw [oldArcOrder_val, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt e.1.2.isLt, Nat.add_zero]
  let high := Shrink.join a (Shrink.join C (order e.1.1.1).val (bitWordFinEquiv C e.2.1).val)
    (bitWordFinEquiv a e.2.2).val
  let tag := (bitWordFinEquiv J e.1.1.2.1).val
  let lane := (bitWordFinEquiv g e.1.1.2.2).val
  change (high*2^(J+g) + (tag*2^g+lane)) % 2^g = lane
  rw [pow_add, show high*(2^J*2^g)+(tag*2^g+lane) = (high*2^J+tag)*2^g+lane by ring,
    Nat.mul_add_mod_of_lt (Fin.isLt _)]

theorem payload_motif (p : Fin 7 → Word w) (hd : (p 5).val = D) (hl : (p 6).val = 2^g)
    (ha : A ≤ 2^w) (e : (P).Motif) :
    payload p (arcWord arcs e.1) (word (keyAt order false e.1)) = word ((absoluteIndex G order e.1).val) := by
  let i := arcWord (w := w) arcs e.1
  have hi : i.val = (arcs e.1).val := Nat.mod_eq_of_lt ((arcs e.1).isLt.trans_le ha)
  have divVal : (BinaryOp.div.eval i (p 5)).val = i.val/(p 5).val := Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt i.isLt)
  have hmod : BinaryOp.mod.eval (BinaryOp.div.eval i (p 5)) (p 6) =
      word (bitWordFinEquiv g e.1.1.1.2.2).val := by
    change Fin.ofNat _ ((BinaryOp.div.eval i (p 5)).val % (p 6).val) = _
    rw [divVal,hi,hd,hl,lane_value order e.1]
  have hr : p 6 = word (2^g) := Fin.ext (by rw [← hl]; exact (Nat.mod_eq_of_lt (p 6).isLt).symm)
  change word _ * p 6 + BinaryOp.mod.eval (BinaryOp.div.eval i (p 5)) (p 6) = _
  rw [hmod,hr]
  change _ = word (Slots.oldArcIndex P order (bitWordFinEquiv J) (bitWordFinEquiv g) e.1).val
  rw [oldArcIndex_eq_key_lane G order]
  apply Fin.ext
  simp [word, Fin.val_add, Fin.val_mul, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod]

/-- A single physical scan emits every requested absolute motif identifier
into its dense rank cell. Its frame preserves every address outside occupied
CD and thick scratch cells. -/
theorem graph_run (p : Fin 7 → Word w) (initial : Memory w) (cd : (P).BundleNumbering) (dd : (P).ThickNumbering)
    (denseBase : Word w) (layout : BundleWidthScatter.Layout (columns p) A (N*(2^J*2^g)) D C)
    (hd : (p 5).val = D) (hl : (p 6).val = 2^g) (stride : ((columns p) 3).val = Q)
    (dense : denseBase.val = ((columns p) 4).val + B*Q) (read : Inputs G order p initial cd dd) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 25 (some 0) initial (List.replicate A []) = some rs ∧
      endState (some 0) rs = some (word A) ∧ Filled (columns p) initial (after initial (eventLog rs)) A (payload p) ∧
      rs.length = A ∧ (∀ r ∈ rs, r.events.length = 24 ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*A ∧
      Directory G order cd denseBase (after initial (eventLog rs)) := by
  let q := columns p
  let old := fun e ↦ (width q initial (arcWord arcs e)).val
  have hcols : RankedInput P cd dd arcs sites q initial old := ⟨read.owners,read.ranks,fun _ ↦ rfl⟩
  have ha : A ≤ 2^w := by have := layout.sourceFits 0; omega
  have hcard := Fintype.card_congr ((arcs).symm.trans (absoluteIndex G order))
  simp only [Fintype.card_fin] at hcard
  obtain ⟨rs,hr,he,hf,hln,hw,hc⟩ := run p initial A (regions_of_layout P cd dd arcs sites layout hcols)
  refine ⟨rs,hr,he,hf,hln,hw,hc,fun i ↦ ?_⟩
  let m := (denseIndex P sites cd).symm i
  let b := (P).bundle m
  let x : (P).MotifFiber b := ⟨m,rfl⟩
  have hx : (denseIndex P sites cd x.1).val = i.val := congrArg Fin.val ((denseIndex P sites cd).apply_symm_apply i)
  have hdense := (denseIndex_val P sites cd b x).symm.trans hx
  have dest := output_eq P cd dd arcs sites layout hcols x.1.1
  change (outAddress q initial (arcWord arcs x.1.1)).val = (q 4).val +
    ((bucketIndex sites (bucketOf P x.1.1)).val*(q 3).val + rankOf P cd dd x.1.1) at dest
  rw [bucketOf_motif P x.1, rank_motif P cd dd x, show (bucketIndex sites (.inr ((P).bundle x.1))).val = B+
    (portIndex sites b).val from rfl, stride, Nat.add_mul, Nat.add_assoc, hdense, ← Nat.add_assoc, ← dense] at dest
  have hs := hf.readback (arcs x.1.1).val (arcs x.1.1).isLt
  change after initial (eventLog rs) (outAddress q initial (arcWord arcs x.1.1)).val =
    payload p (arcWord arcs x.1.1) (initial (source q 2 (arcWord arcs x.1.1)).val) at hs
  rw [dest, read.keys x.1, payload_motif G order p hd hl ha x.1] at hs
  have fit := (absoluteIndex G order x.1.1).isLt.trans_le (hcard ▸ ha)
  exact (congrArg Fin.val hs).trans (Nat.mod_eq_of_lt fit)

end CompressorRecords.MotifAbsolute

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

local notation "N" => Fintype.card X.Base
local notation "Z" => ShrinkInput.plan X start

variable (h : Reads X shape step origin pub state m start T)

/-- The old gather rectangle ends at the rank column. The other two inputs
(owner and key) end before that rectangle. This establishes the scatter's
frame without allocating another pair of rectangles. -/
theorem absolute_layout (fit : (Z).stop < 2^w) :
    BundleWidthScatter.Layout (MotifAbsolute.columns (absoluteBank Z w)) (Z).A
      (N*(2^(Shrink.J a)*2^g)) (2^a) (Shrink.colors a) := by
  have scalar := (Z).scalarFits Fintype.card_pos fit
  have stride : (MotifAbsolute.columns (absoluteBank Z w) 3).val = (Z).Q := Nat.mod_eq_of_lt scalar.2.2.1
  have bound : (Z).ranks+(Z).A < 2^w := fit
  have rect : (Z).gathered+((Z).B+(Z).B)*(Z).Q = (Z).ranks := by
    change (Z).gathered+((Z).B+(Z).B)*(Z).Q = (Z).gathered+(2*(Z).B)*(Z).Q
    rw [two_mul]
  have ho : (Z).owner+(Z).A ≤ (Z).gathered := by
    simp only [ShrinkRankSpace.Shape.owner,ShrinkRankSpace.Shape.gathered,ShrinkRankSpace.Shape.ids,
      ShrinkRankSpace.Shape.counts]
    omega
  have hk : (Z).key+(Z).A ≤ (Z).gathered := by
    simp only [ShrinkRankSpace.Shape.key,ShrinkRankSpace.Shape.gathered,ShrinkRankSpace.Shape.ids,
      ShrinkRankSpace.Shape.counts]
    omega
  have buckets := scalar.2.1
  have out : (MotifAbsolute.columns (absoluteBank Z w) 4).val = (Z).gathered := Nat.mod_eq_of_lt (by omega)
  have ownVal : (Fin.ofNat (2^w) (Z).owner).val = (Z).owner := Nat.mod_eq_of_lt (by omega)
  have keyVal : (Fin.ofNat (2^w) (Z).key).val = (Z).key := Nat.mod_eq_of_lt (by omega)
  have rankVal : (Fin.ofNat (2^w) (Z).ranks).val = (Z).ranks := Nat.mod_eq_of_lt (by omega)
  refine ⟨stride.ge,?_,?_,?_,?_⟩
  · change (Z).B+(Z).B ≤ 2^w; omega
  · intro i; fin_cases i
    · change (Fin.ofNat (2^w) (Z).owner).val+(Z).A ≤ _; rw [ownVal]; omega
    · change (Fin.ofNat (2^w) (Z).ranks).val+(Z).A ≤ _; rw [rankVal]; omega
    · change (Fin.ofNat (2^w) (Z).key).val+(Z).A ≤ _; rw [keyVal]; omega
  · rw [stride,out]; change (Z).gathered+((Z).B+(Z).B)*(Z).Q ≤ _; omega
  · intro i; rw [stride,out]; fin_cases i
    · left; change (Fin.ofNat (2^w) (Z).owner).val+_ ≤ _; rwa [ownVal]
    · right
      change (Z).gathered+((Z).B+(Z).B)*(Z).Q ≤ (Fin.ofNat (2^w) (Z).ranks).val
      rw [rankVal,rect]
    · left; change (Fin.ofNat (2^w) (Z).key).val+_ ≤ _; rwa [keyVal]

end Readback

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing absolute motif identifiers after the width and AB scans

The old gathered-key rectangle is available after ranking. The final scan
reads the retained classifier keys, owners and ranks, and replaces the two
halves of this rectangle with the thick auxiliary words and dense CD arc IDs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM PrimedStackRAM Compression Compression.PackingData BundleKeys BundleWidthScatter
open scoped Classical Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BundleWidthScatter (offset_lt)

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : ShrinkInput.Run X T start m)

local notation "Z" => ShrinkInput.plan X start
local notation "A" => ShrinkRankSpace.Shape.A (ShrinkInput.plan X start)
local notation "B" => ShrinkRankSpace.Shape.B (ShrinkInput.plan X start)
local notation "Q" => ShrinkRankSpace.Shape.Q (ShrinkInput.plan X start)
local notation "p" => absoluteBank Z w
local notation "cols" => MotifAbsolute.columns (absoluteBank Z w)
local notation "arcOrder" => BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex

/-- The old classifier and rank cells still contain the data for each original
outgoing port. The width and AB stages all ran above these addresses. -/
theorem absolute_inputs (fit : (Z).stop < 2^w) :
    MotifAbsolute.Inputs X.slots X.baseIndex p r.post X.shrinkNumber X.shrinkOrder := by
  have val := (Z).values T (ShrinkInput.placementBank X T start) Fintype.card_pos fit
  have space := absolute_layout X (start := start) fit
  have endBefore (t : Fin 3) : (cols (t.castAdd 2)).val+A ≤ ShrinkInput.widthBase X start := by
    change _ ≤ (Z).ranks+A
    fin_cases t
    · change (Fin.ofNat (2^w) (Z).owner).val+A ≤ _
      rw [show (Fin.ofNat (2^w) (Z).owner).val = _ from val.owner]
      apply Nat.add_le_add_right
      unfold ShrinkRankSpace.Shape.owner ShrinkRankSpace.Shape.ranks ShrinkRankSpace.Shape.gathered
        ShrinkRankSpace.Shape.ids ShrinkRankSpace.Shape.counts
      omega
    · change (Fin.ofNat (2^w) (Z).ranks).val+A ≤ _
      rw [val.ranks]
    · change (Fin.ofNat (2^w) (Z).key).val+A ≤ _
      rw [show (Fin.ofNat (2^w) (Z).key).val = _ from val.key]
      apply Nat.add_le_add_right
      unfold ShrinkRankSpace.Shape.key ShrinkRankSpace.Shape.ranks ShrinkRankSpace.Shape.gathered
        ShrinkRankSpace.Shape.ids ShrinkRankSpace.Shape.counts
      omega
  have read (t : Fin 3) (e : OldArc X.Base a g) :
      r.post (source cols t (arcWord arcOrder e)).val =
        r.rankPost ((cols (t.castAdd 2)).val + (arcOrder e).val) := by
    have hi : (arcOrder e).val < A := (arcOrder e).isLt
    have hb := endBefore t
    have hr := space.sourceFits t
    rw [source,arcWord,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
    exact r.afterRank _ (by omega)
  constructor
  · intro e; rw [read]
    exact r.ranking.owners e
  · intro e; rw [read]
    by_cases h : X.packingData.thick (sourcePosition e) ∧ X.packingData.thick (sourcePosition (X.packingData.actual e))
    · let x : X.packingData.ThickFiber e.1 := ⟨⟨e,h⟩,rfl⟩
      rw [show rankOf X.packingData X.shrinkNumber X.shrinkOrder e = (X.shrinkOrder e.1 x).val from
        rank_thick X.packingData X.shrinkNumber X.shrinkOrder x]
      exact r.ranking.thick _ x
    · let y : X.packingData.Motif := ⟨e,h⟩
      let x : X.packingData.MotifFiber (X.packingData.bundle y) := ⟨y,rfl⟩
      rw [show rankOf X.packingData X.shrinkNumber X.shrinkOrder e = (X.shrinkNumber _ x).val from
        rank_motif X.packingData X.shrinkNumber X.shrinkOrder x]
      exact r.ranking.motifs _ x
  · intro e; rw [read]
    have hk := r.ranking.ranked.keys e.val
    rw [show BundleRAM.bothThick X.slots X.baseIndex e.val = false from decide_eq_false e.property] at hk
    exact hk

theorem run_absolute (fit : (Z).stop < 2^w) : ∃ rs, AbsoluteRun r rs := by
  have layout := absolute_layout X (start := start) fit
  have hinput := absolute_inputs r fit
  have hv := (Z).values T (ShrinkInput.placementBank X T start) Fintype.card_pos fit
  have scalars := (Z).scalarFits Fintype.card_pos fit
  have hd : (p 5).val = 2^a := Nat.mod_eq_of_lt scalars.2.2.2.1
  have hl : (p 6).val = 2^g := Nat.mod_eq_of_lt scalars.2.2.2.2.1
  have stride : (cols 3).val = Q := hv.stride
  have out : (cols 4).val = (Z).gathered := hv.gathered
  have rect : (Z).gathered+(B+B)*Q = (Z).ranks := by
    change (Z).gathered+(B+B)*Q = (Z).gathered+(2*B)*Q
    rw [two_mul]
  have room : (Z).ranks+A < 2^w := fit
  have hhead : (absoluteHead Z w).val = (cols 4).val+B*Q := by
    rw [out]
    have h := Nat.le_add_left (B*Q) (B*Q)
    rw [Nat.add_mul] at rect
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨rs,hn,he,hf,hc,hw,charge,dir⟩ := MotifAbsolute.graph_run X.slots X.baseIndex
    p r.post X.shrinkNumber X.shrinkOrder (absoluteHead Z w) layout hd hl stride hhead hinput
  refine ⟨rs,hn,he,hc,hw,charge,dir,?_⟩
  let old := fun e ↦ (BundleWidthScatter.width cols r.post (arcWord arcOrder e)).val
  have ranked : RankedInput X.packingData X.shrinkNumber X.shrinkOrder arcOrder sites cols r.post old :=
    ⟨hinput.owners,hinput.ranks,fun _ ↦ rfl⟩
  intro addr ha
  apply hf.frame
  intro i hi
  let e := (arcOrder).symm ⟨i,hi⟩
  have he : (arcOrder e).val = i := congrArg Fin.val ((arcOrder).apply_symm_apply _)
  have eqn := output_eq X.packingData X.shrinkNumber X.shrinkOrder arcOrder sites layout ranked e
  have bound := offset_lt X.packingData X.shrinkNumber X.shrinkOrder sites layout e
  unfold arcWord at eqn
  rw [he,out,stride] at eqn
  rw [stride] at bound
  change _ < (B+B)*Q at bound
  omega

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkInputUpperFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The upper frame of the pre-selection input scans

The complete greedy, placement, ranking and width scans access the old
incidence data and the freshly allocated input arena. Their stores preserve
every address at or above the arena's exclusive end.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput.Run

open BurstRAM Compression SourceTransport

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : ShrinkInput.Run X T start m)

/-- Bounds on all sixteen deterministic input segments before the absolute-ID
scatter. The old width and incidence columns can be anywhere below the arena. -/
theorem input_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) (room : stop X start < 2^w) :
    LogAccess (fun x ↦ lo ≤ x ∧ x < stop X start) (fun x ↦ start ≤ x ∧ x < stop X start) r.reports := by
  let rd := fun x ↦ lo ≤ x ∧ x < stop X start
  let wr := fun x ↦ start ≤ x ∧ x < stop X start
  have endGreedy : GreedyArena.greedyStop start (Fintype.card X.Base) a ≤ stop X start := by
    obtain ⟨_,a,b,c⟩ := range_bounds X start
    exact a.trans (b.trans c)
  have g (s : GreedyVisit.Stage) : LogAccess rd wr (GreedyVisit.packetReports r.greedy s) :=
    (GreedyVisit.packet_access r.greedy lo low s).mono
      (fun _ h ↦ ⟨h.1,h.2.trans_le endGreedy⟩) (fun _ h ↦ ⟨h.1,h.2.trans_le endGreedy⟩)
  have greedy : LogAccess rd wr r.greedy.reports := (((((g .extract).append (g .zero)).append
    (g .colorPrepare)).append (g .colorRead)).append (g .tagPrepare)).append (g .tagRead)
  obtain ⟨sites,clear,cls,app,gather,rank⟩ := r.preparation_footprints lo low room
  obtain ⟨_,abs⟩ := ShrinkBundlePlan.run_absolute r ((range_bounds X start).2.2.2.trans_lt room)
  obtain ⟨scatter,thick,cd,pieces,_⟩ := ShrinkBundlePlan.Scheduled.width_footprints r abs lo (low 5) room
  have classified := ((greedy.append sites.2).append clear.2).append cls.2
  have ranked := ((classified.append app.2).append gather.2).append rank.2
  exact (((ranked.append scatter.2).append thick.2).append cd.2).append pieces.2


theorem post_upper (room : stop X start < 2^w) (addr : ℕ) (high : stop X start ≤ addr) : r.post addr = m addr := by
  rw [← r.post_reports]
  exact after_outside m (r.input_access 0 (fun _ ↦ Nat.zero_le _) room).2 (fun h ↦ high.not_gt h.2)

end CompressorRecords.ShrinkInput.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGeometryHeadRetention
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Header retention through the selected shrinking geometry

After the substep publishes its two headers, the input scans, absolute-ID
scatter, gather, term writer and selected child-directory construction run
in table zero. Their interval bounds preserve the current header below the
table and every cell at or beyond the successor header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkGeometryHeadBanks

open BurstRAM Compression BlockHeaderRun DescriptorSpace PairSimulation.TraversalRows
open PortRefresh.TraversalHeaders ShrinkSlots
open scoped Fin.CommRing

set_option maxHeartbeats 1600000

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (sel : SelectedScore.Selection B X) (base positions blocks : ℕ)
local notation "lay" => BlockProgram.layout B base positions blocks
variable (old new : Fin (BlockProgram.layout B base positions blocks).levels)
local notation "start" => tableBase lay old (0 : Fin 6)
local notation "z" => ShrinkInput.plan X start
local notation "stop" => ShrinkInput.stop X start
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "num" => ShrinkTermSelection.bundles X * ShrinkTermSelection.ranks (ShrinkBlockInputs.a i)
local notation "top" => levelStart lay new

/-- The original chronological reports preserve the lower and upper frame
of the active shrinking level, uniformly in the selected terms. -/
theorem beforeOutput_table_frame {headPost : Memory w} {fuel : ℕ}
    (p : ShrinkBranch.Prefix X (packedIncidence lay w old (DemandRAM.oldCount X)) start fuel headPost)
    (v : ShrinkBranch.Selected B X (packedIncidence lay w old (DemandRAM.oldCount X)) start
      10 (B.shrink.selectorBits : Word w) fuel headPost p sel)
    (sites : X.positions ≤ positions) (room : endAddress lay < 2^w) :
    ∀ j, j < start ∨ start+tableWords lay ≤ j → v.beforeOutput j = headPost j := by
  let T := packedIncidence lay w old (DemandRAM.oldCount X)
  obtain ⟨inputFit,termFit,selectedFit,_⟩ :=
    BlockLevelFit.shrink (w := w) (L := lay) B base positions blocks old rfl i X sites room
  have stopFit : stop < 2^w := inputFit.word
  have termEnd : stop+2*num+num*10 ≤ start+tableWords lay := termFit.within
  have termRoom : stop+2*num+num*10 < 2^w := termFit.word
  have tv : (term).val = stop+2*num := Nat.mod_eq_of_lt ((Nat.le_add_right ..).trans_lt termRoom)
  have dv : (ShrinkInput.pairBank X T start 5 : Word w).val = stop := Nat.mod_eq_of_lt stopFit
  have countEq := ShrinkTermSelection.motifCount_eq X
  have widthBound : (10 : Word w).val ≤ 10 := Nat.mod_le ..
  have fits : (term).val + ShrinkTermInputs.motifCount X * (10 : Word w).val ≤ start+tableWords lay := by
    rw [tv,countEq]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ widthBound) _).trans termEnd
  have inputRanges := ShrinkInput.range_bounds X start
  have early : start ≤ (z).gathered := by
    refine (inputRanges.1.trans inputRanges.2.1).trans ?_
    change ShrinkInput.rankBase X start ≤ ((ShrinkInput.rankBase X start+2*(z).A)+2*(z).B)+(z).rectangleSize
    exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have ranks : (z).ranks ≤ stop := (Nat.le_add_right (z).ranks (z).A).trans inputRanges.2.2.2
  intro j outside
  rcases outside with low | high
  · have below : j < stop := low.trans_le (inputRanges.1.trans (inputRanges.2.1.trans
      (inputRanges.2.2.1.trans inputRanges.2.2.2)))
    exact (v.lowerFrame j below).trans ((p.absoluteRun.frame j (.inl (low.trans_le early))).trans (p.input.below j low))
  · have selected : SelectedFinish.stop X term 10 ≤ j := selectedFit.within.trans high
    have gathered : (ShrinkInput.pairBank X T start 5 : Word w).val + 2*num ≤ j := by rw [dv]; exact (Nat.le_add_right ..).trans (termEnd.trans high)
    exact (v.postTerm.geometry.frame j (.inr selected)).trans
      ((v.termRun.frame j (.inr (fits.trans high))).trans
      ((p.gatherRun.frame j (.inr gathered)).trans
      ((p.absoluteRun.frame j (.inr (ranks.trans ((Nat.le_add_right ..).trans (dv ▸ gathered))))).trans
        (p.input.post_upper stopFit j ((Nat.le_add_right ..).trans (dv ▸ gathered))))))

/-- The successor's header starts beyond the end of the current scratch table. -/
theorem beforeOutput_frame_oai (next : old.val+1 = new.val) {headPost : Memory w} {fuel : ℕ}
    (p : ShrinkBranch.Prefix X (packedIncidence lay w old (DemandRAM.oldCount X)) start fuel headPost)
    (v : ShrinkBranch.Selected B X (packedIncidence lay w old (DemandRAM.oldCount X)) start
      10 (B.shrink.selectorBits : Word w) fuel headPost p sel)
    (sites : X.positions ≤ positions) (room : endAddress lay < 2^w) :
    ∀ j, j < start ∨ top ≤ j → v.beforeOutput j = headPost j := by
  intro j outside
  apply beforeOutput_table_frame B i X sel base positions blocks old p v sites room j
  refine outside.imp id (fun high ↦ ?_)
  exact (tableEnd_le_nextLevel lay old (0 : Fin 6)).trans (next.symm ▸ high)

end CompressorRecords.ShrinkGeometryHeadBanks

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkGeometryHeadBanks.beforeOutput_frame_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkGeometryHeadBanks.beforeOutput_frame_oai.{u_1}
