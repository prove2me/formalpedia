-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.finish_after_sweep_at
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:29:02.004911+00:00
-- url     : https://prove2.me/submissions/4dfb420c-46f9-43f7-a15b-fd988bf92fa8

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
import Theorems.hex_c4.hex_46.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkSlots_next_run
import Theorems.hex_ae.hex_87.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkSlots_writeMates

section
-- module Solutions.OAIQ684.VPVNP_ShrinkPayload
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.Slots.incidentBaseEquiv_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared payloads of the shrinking step

Each surviving motif wire in §7.2 is divided into contiguous strings. Its
subdivision labels are numbered at the base by lane-zero motif IDs and then
lifted at the absolute lane of the source role. A padding slot has a unique
empty string. Thus summing shared output-slot assignments is equivalent to
summing one shared word on each original surviving motif wire.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open SurvivingSlots ShrinkPayload

variable {V H Tag L : Type*} {c d d' pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (layout : Bool) (subdiv : Fin 4 → ℕ)
variable (width : P.Motif → Fin 4 → ℕ)
variable (outgoing : PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad ≃ (V × Tag) × Fin d')

/-- All padding arcs have zero width. -/
theorem shrinkSlotWidth_padding (z : (V × Tag) × Fin pad) (g : L) :
    P.shrinkSlotWidth layout subdiv width outgoing (outgoing (.inr z),g) = 0 := by
  change classWidth subdiv width ((P.shrinkArcEquiv layout subdiv outgoing).symm
    (P.shrinkArcEquiv layout subdiv outgoing (.inr (z,g)))) = 0
  simp [classWidth]

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential generation of the endpoint owner table

The genuine-field and padding-field workers each scan a consecutive interval of
endpoint IDs. This pass lifts a single worker's native RAM execution to the
whole interval. The single-call proof may read any cell outside the completed
prefix, since all those cells still contain their initial words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwnerPass

open BurstRAM

variable {w : ℕ} {C : Type*}

/-- Running the worker with successive persistent cursors fills exactly the
specified interval of the table. Both the probe count and the instruction
trace length per call are exact. -/
theorem run (P : Program w C) (fuel probes ticks base start count : ℕ)
    (value : ℕ → Word w) (initial : Memory w) (fit : base + start + count ≤ 2 ^ w)
    (visit : Visit P fuel probes ticks base start count value initial) :
    ∃ rs, runSegment P fuel (some (Fin.ofNat _ start)) initial (List.replicate count []) = some rs ∧
      endState (some (Fin.ofNat _ start)) rs = some (Fin.ofNat _ (start + count)) ∧
      (∀ i, start ≤ i → i < start + count → after initial (eventLog rs) (base + i) = value i) ∧
      (∀ a, a < base + start ∨ base + start + count ≤ a → after initial (eventLog rs) a = initial a) ∧
      rs.length = count ∧ (∀ r ∈ rs, r.probes = probes ∧ r.events.length = ticks) ∧
      RAMBuckets.cost Report.probes rs = (1 + probes) * count := by
  induction count with
  | zero =>
    exact ⟨[], rfl, rfl, by omega, fun _ _ => rfl, rfl, by simp, by simp [RAMBuckets.cost]⟩
  | succ count ih =>
    obtain ⟨rs, hr, hs, hfilled, hframe, hlen, hwork, hcost⟩ :=
      ih (by omega) (fun i lo hi mem frame => visit i lo (by omega) mem frame)
    let k := start + count
    let mem := after initial (eventLog rs)
    obtain ⟨es, he, hw, hp, ht⟩ :=
      visit k (by dsimp [k]; omega) (by dsimp [k]; omega) mem
        (fun a ha => hframe a (by simpa only [k, Nat.add_assoc] using ha))
    let r : Report w := ⟨es, some (Fin.ofNat _ (k + 1))⟩
    have haddr : (Fin.ofNat (2 ^ w) (base + k)).val = base + k :=
      Nat.mod_eq_of_lt (by dsimp [k]; omega)
    have hm : after initial (eventLog (rs ++ [r])) =
        writeMemory mem (Fin.ofNat _ (base + k)) (value k) := by
      simpa only [eventLog, List.flatMap_append, List.flatMap_singleton, after, List.foldl_append, r,
        mem] using hw
    have hprobes : r.probes = probes := hp
    refine ⟨rs ++ [r], ?_, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
    · rw [List.replicate_succ', PrimedSchedule.runSegment_append, hr]
      simp only [Option.bind_some, hs, runSegment, Option.map_some]
      change (match execute P fuel (P.start (Fin.ofNat _ k)) mem [] with
        | none => none | some t => some [t]).map (rs ++ ·) = some (rs ++ [r])
      rw [he]
      rfl
    · rw [endState_append]
      change some (Fin.ofNat _ (k + 1)) = _
      rw [show k + 1 = start + (count + 1) by dsimp [k]; omega]
    · intro i lo hi
      rw [hm, writeMemory, haddr]
      by_cases eq : i = k
      · simp [eq]
      · rw [ite_eq_right (fun h => eq (Nat.add_left_cancel h))]
        exact hfilled i lo (by dsimp [k] at eq; omega)
    · intro a ha
      rw [hm, writeMemory, haddr, ite_eq_right (by dsimp [k]; omega)]
      exact hframe a (by omega)
    · intro t h
      rcases List.mem_append.mp h with h | h
      · exact hwork t h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨hp, ht⟩
    · rw [RAMBuckets.cost_append, hcost, RAMBuckets.cost, hprobes, RAMBuckets.cost, Nat.mul_succ]
      omega

end CompressorRecords.SlotOwnerPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two native endpoint-owner scans

The genuine scan reads the role, the chosen site, the CD indicator, and the
subdivision count. The padding scan reads the cyclic successor of a site.
Disjointness of those inputs from the output interval suffices to compute
both scans from the original descriptor memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ} {C : Type*}

/-- Start a sequential output worker at zero and package its interval and frame. -/
theorem filled_run (P : Program w C) (fuel probes ticks count : ℕ)
    (base : Word w) (value : ℕ → Word w) (initial : Memory w) (fit : base.val+count ≤ 2^w)
    (visit : SlotOwnerPass.Visit P fuel probes ticks base.val 0 count value initial) :
    ∃ rs, FilledRun P fuel probes ticks count base value initial rs := by
  obtain ⟨rs,hr,hs,hf,ho,hl,hc,hcost⟩ :=
    SlotOwnerPass.run P fuel probes ticks base.val 0 count value initial (by simpa using fit) visit
  exact ⟨rs, hr, by simpa using hs, fun i hi => hf i (Nat.zero_le i) (by simpa using hi),
    fun a ha => ho a (by simpa using ha), hl, hc, hcost⟩

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePreparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- The clearing segment starts from arbitrary memory and writes each visited
cell once. All addresses outside its interval retain their original contents. -/
theorem clearPass_run (base : Word w) (n : ℕ) (hfit : base.val + n ≤ 2^w)
    (hlen : n < 2^w) (mem : Memory w) :
    let M := (template clearOps 0).instantiate w (fun _ => base)
    ∃ rs, runSegment M.program 8 (some 0) mem (List.replicate n []) = some rs ∧
      (∀ x, base.val ≤ x → x < base.val + n → after mem (eventLog rs) x = 0) ∧
      (∀ x, (x < base.val ∨ base.val + n ≤ x) → after mem (eventLog rs) x = mem x) ∧
      endState (some 0) rs = some (Fin.ofNat (2^w) n) ∧ rs.length = n ∧
      ∀ r ∈ rs, r.probes = 1 ∧ r.events.length + 1 = 8 := by
  let M := (template clearOps 0).instantiate w (fun _ => base)
  induction n with
  | zero => exact ⟨[], rfl, fun _ _ _ => by omega, fun _ _ => rfl, rfl, rfl, by simp⟩
  | succ n ih =>
    let i := Fin.ofNat (2^w) n
    have hi : i.val = n := Nat.mod_eq_of_lt (by omega)
    have ha : (base + i).val = base.val + n := by
      rw [Fin.val_add, hi, Nat.mod_eq_of_lt (by omega)]
    have he : i + 1 = Fin.ofNat (2^w) (n+1) := by
      apply Fin.ext
      rw [Fin.val_add, hi, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2^w by omega)]
      rfl
    obtain ⟨rs,hr,hzero,hout,hend,hℓ,hcost⟩ := ih (by omega) (by omega)
    let r := clearReport base i
    have hm : after mem (eventLog (rs ++ [r])) =
        writeMemory (after mem (eventLog rs)) (base + i) 0 := by
      simp only [eventLog, List.flatMap_append, after, List.foldl_append]
      rfl
    refine ⟨rs ++ [r], ?_, ?_, ?_, ?_, by simp [hℓ], ?_⟩
    · rw [List.replicate_succ', PrimedSchedule.runSegment_append, hr]
      simp only [Option.bind_some, hend, runSegment, clearVisit_native, Option.map_some]
      rfl
    · intro x h₁ h₂
      rw [hm]
      by_cases hx : x = base.val + n
      · simp [writeMemory, ha, hx]
      · simpa [writeMemory, ha, hx] using hzero x h₁ (by omega)
    · intro x hx
      rw [hm]
      simpa [writeMemory, ha, show x ≠ base.val + n by omega] using hout x (by omega)
    · rw [endState_append]
      change some (i + 1) = _
      rw [he]
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hcost _ h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨rfl,rfl⟩

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBaseLookup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting the base target and lane displacement from the endpoint arrays

The packed graph is a lift. At source lane zero the destination lane is the
base arc displacement. Unpacking the destination rectangular slot therefore
recovers both base-table words needed by the next substep, for real and dummy
arcs alike.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotSchedule

open Compression Compression.PackingData Compression.SurvivingSlots Slots BurstRAM

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

theorem baseId_atLane (layout : Bool) (z : PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad) (g : L) :
    paddedBaseId P subdiv (atLane P subdiv layout z g) = z := by
  cases z with
  | inl a =>
    let e := P.survivingLaneEquiv layout subdiv
    have hb (i : Id P.Motif subdiv) : (e i).1 = baseId P subdiv i := by cases i; rfl
    change Sum.inl (baseId P subdiv (e.symm (a,g))) = _
    rw [← hb, e.apply_symm_apply]
  | inr p => rfl

theorem endpoints_atLane (layout : Bool) (z : PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad) (g : L) :
    let i := atLane P subdiv layout z g
    let src := paddedSource (endpoint (P.roleBase layout) (sourceRole layout)) z
    let dst := paddedTarget (endpoint (P.roleBase layout) (targetRole layout)) (cycleTags tags) z
    let shift := paddedShift (P.roleDisplacement layout (sourceRole layout) (targetRole layout)) z
    actualEnd P subdiv tags layout false i = (src.1,src.2,g) ∧
      actualEnd P subdiv tags layout true i = (dst.1,dst.2,g+shift) := by
  cases z with
  | inl a => exact P.survivingLane_endpoints layout subdiv a g
  | inr p => exact ⟨rfl, by change (_, _, g) = (_, _, g+0); rw [add_zero]; rfl⟩

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerAux
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native initialization of the auxiliary endpoint owner tables

One eight-cell scan writes the selected layout's A, B, and D column offsets.
Another scan rotates the tag digit of each site, keeping its vertex and lane.
Both tables are produced by fixed straight-line programs, using one write per
cell and no external reads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners.Aux

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.SurvivingSlots Slots SlotSchedule

variable {w : ℕ}

private theorem val_wd {i : ℕ} (hi : i < 2^w) : (wd (w := w) i).val = i := Nat.mod_eq_of_lt hi

private theorem add_wd (a b : ℕ) : wd (w := w) a + wd b = wd (a+b) :=
  Fin.ext (Nat.add_mod a b (2^w)).symm

private theorem mul_wd (a b : ℕ) : wd (w := w) a * wd b = wd (a*b) :=
  Fin.ext (Nat.mul_mod a b (2^w)).symm

private theorem wd_val (b : Word w) : wd b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)

private theorem div_wd {a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    div (wd (w := w) a) (wd b) = wd (a/b) := by
  change Fin.ofNat _ ((wd a : Word w).val/(wd b : Word w).val) = _
  rw [val_wd ha, val_wd hb]

private theorem mod_wd {a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    mod (wd (w := w) a) (wd b) = wd (a%b) := by
  change Fin.ofNat _ ((wd a : Word w).val%(wd b : Word w).val) = _
  rw [val_wd ha, val_wd hb]

private theorem oneWrite_after (n : ℕ) (a v : Word w) (m : Memory w) :
    after m (oneWrite n a v) = writeMemory m a v := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem oneWrite_work (n : ℕ) (a v : Word w) :
    countProbes (oneWrite n a v) = 1 ∧ (oneWrite n a v).length = n+2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [oneWrite, List.replicate_succ, List.cons_append, countProbes, List.length_cons]
    exact ⟨ih.1, by change (oneWrite n a v).length+1 = _; omega⟩

theorem role_native (p : Fin 2 → Word w) (m : Memory w) (i : Word w) :
    let M := (template roleCode 0).instantiate w p
    execute M.program 26 (M.program.start i) m [] = some
      ⟨oneWrite 23 (p 1+i) (roleValue (p 0) i), some (i+1)⟩ := by
  let M := (template roleCode 0).instantiate w p
  change execute M.program (1+roleCode.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]; rfl

open scoped Fin.CommRing in
/-- The program implements the selected layout's outgoing and incoming roles
on all eight entries of the finite role table. -/
theorem roleValue_eq (layout : Bool) (t : Fin 4) (s : Fin 2) (hw : 8 ≤ 2^w) :
    roleValue (wd (w := w) layout.toNat) (wd (2*t.val+s.val)) =
      wd (roleOffset (endRole layout (decide (s=1)) t)) := by
  have h2 : 2 < 2^w := by omega
  have hs : s.val < 2 := s.isLt
  have ht : t.val < 4 := t.isLt
  have hfield : 2*t.val+s.val < 2^w := by omega
  have hlt : t.val < 2^w := by omega
  have modField : (2*t.val+s.val)%2 = s.val := by omega
  have divField : (2*t.val+s.val)/2 = t.val := by omega
  change choose (mod (wd _) (wd 2)) (choose (div (div (wd _) (wd 2)) (wd 2)) _
    (choose (mod (div (wd _) (wd 2)) (wd 2)) _ _))
    (choose (xor (mod (div (wd _) (wd 2)) (wd 2)) (div (div (wd _) (wd 2)) (wd 2))) _ _) = _
  rw [div_wd hfield h2, mod_wd hfield h2, modField, divField, div_wd hlt h2, mod_wd hlt h2]
  have hx : xor (wd (w := w) (t.val%2)) (wd (t.val/2)) = wd ((t.val%2) ^^^ (t.val/2)) := by
    change Fin.ofNat _ ((wd (t.val%2) : Word w).val ^^^ (wd (t.val/2) : Word w).val) = _
    rw [val_wd (by omega : t.val%2 < 2^w), val_wd (by omega : t.val/2 < 2^w)]
  rw [hx]
  fin_cases t <;> fin_cases s <;> cases layout <;>
    simp [endRole, sourceRole, targetRole, roleOffset, choose, wd]

theorem next_native (p : Fin 3 → Word w) (m : Memory w) (i : Word w) :
    let M := (template nextCode 0).instantiate w p
    execute M.program 19 (M.program.start i) m [] = some
      ⟨oneWrite 16 (p 2+i) (nextValue p i), some (i+1)⟩ := by
  let M := (template nextCode 0).instantiate w p
  change execute M.program (1+nextCode.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]; rfl

variable {V Tag L : Type*} {N J nL : ℕ}
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- Numeric cycle with the same original vertex and lane even when the tag wraps. -/
theorem nextValue_eq (p : Fin 3 → Word w) (b : Fin (N*(J*nL)))
    (hl : (p 0).val = nL) (ht : (p 1).val = J) (fit : N*(J*nL) ≤ 2^w) :
    let site := siteIndex vertices tags lanes
    nextValue p (wd b.val) = wd (site (dummyEnd tags true (site.symm b))).val := by
  intro site
  obtain ⟨⟨v,t,l⟩,rfl⟩ := site.surjective b
  let vertex := (vertices v).val
  let tag := (tags t).val
  let lane := (lanes l).val
  have hi : (site (v,t,l)).val = (vertex*J+tag)*nL+lane := by
    change lane+nL*tag+(J*nL)*vertex = _; ring
  have htag : tag < J := (tags t).isLt
  have hlane : lane < nL := (lanes l).isLt
  have hcap := (site (v,t,l)).isLt.trans_le fit
  have hlw : nL < 2^w := hl ▸ (p 0).isLt
  have htw : J < 2^w := ht ▸ (p 1).isLt
  have hp0 : p 0 = wd nL := hl ▸ (wd_val (p 0)).symm
  have hp1 : p 1 = wd J := ht ▸ (wd_val (p 1)).symm
  have lower (b m u : ℕ) (hu : u < m) : (b*m+u)/m = b := by
    rw [Nat.mul_comm b m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.add_zero]
  have hb : vertex*J+tag < 2^w := by
    have := (Nat.div_le_self (site (v,t,l)).val nL).trans_lt hcap
    rwa [hi, lower _ _ _ hlane] at this
  rw [Equiv.symm_apply_apply]
  change nextValue p (wd (site (v,t,l)).val) = wd (site (v,tags.symm (finRotate J (tags t)),l)).val
  have he : (site (v,tags.symm (finRotate J (tags t)),l)).val =
      (vertex*J+(finRotate J (tags t)).val)*nL+lane := by
    change lane+nL*(tags (tags.symm _)).val+(J*nL)*vertex = _
    rw [tags.apply_symm_apply]; ring
  let := (tags t).neZero
  rw [he, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  simp only [nextValue, hp0, hp1, hi]
  rw [div_wd (hi ▸ hcap) hlw, mod_wd (hi ▸ hcap) hlw, lower _ _ _ hlane, Nat.mul_add_mod_of_lt hlane,
    div_wd hb htw, mod_wd hb htw, lower _ _ _ htag, Nat.mul_add_mod_of_lt htag]
  change (wd vertex * wd J + mod (wd tag + wd 1) (wd J))*wd nL+wd lane = _
  rw [add_wd, mod_wd (by omega : tag+1 < 2^w) htw, mul_wd, add_wd, mul_wd, add_wd]

private theorem direct_run {C : Type*} (P : Program w C) (fuel n count : ℕ) (base : Word w)
    (value : Word w → Word w) (initial : Memory w) (fit : base.val+count ≤ 2^w)
    (visit : ∀ (m : Memory w) (i : Word w), execute P fuel (P.start i) m [] =
      some ⟨oneWrite n (base+i) (value i), some (i+1)⟩) :
    ∃ rs, FilledRun P fuel 1 (n+2) count base (fun i => value (wd i)) initial rs := by
  apply filled_run _ _ _ _ _ _ _ _ fit
  intro i _ _ m _
  have hnext : wd (w := w) i + 1 = wd (i+1) := add_wd i 1
  have hadd : base + wd i = wd (base.val+i) := by
    simpa only [wd_val] using add_wd (w := w) base.val i
  exact ⟨_, (visit m (wd i)).trans (by rw [hnext]), (oneWrite_after ..).trans (by rw [hadd]),
    (oneWrite_work ..).1, (oneWrite_work ..).2⟩

/-- Fill the finite role table. Its final cells are the role offsets needed
by the selected layout, with the outgoing cell first in each pair. -/
theorem roles_run (layout : Bool) (p : Fin 2 → Word w) (initial : Memory w)
    (hl : p 0 = wd layout.toNat) (fit : (p 1).val+8 ≤ 2^w) :
    let P := ((template roleCode 0).instantiate w p).program
    ∃ rs, FilledRun P 26 1 25 8 (p 1) (fun i => roleValue (p 0) (wd i)) initial rs ∧
      ∀ (t : Fin 4) (s : Fin 2), (after initial (eventLog rs) ((p 1).val+(2*t.val+s.val))).val =
        roleOffset (endRole layout (decide (s=1)) t) := by
  intro P
  obtain ⟨rs,hr⟩ := direct_run P 26 23 8 (p 1) (roleValue (p 0)) initial fit (role_native p)
  refine ⟨rs,hr,fun t s => ?_⟩
  have hi : 2*t.val+s.val < 8 := by have := t.isLt; have := s.isLt; omega
  rw [hr.filled _ hi, hl, roleValue_eq _ _ _ (by omega), val_wd (by have := role_lt' (endRole layout (decide (s=1)) t); omega)]
where
  role_lt' (r : PackedRole) : roleOffset r < 3 := by cases r <;> decide

/-- Build the entire cyclic successor table directly from the two radices.
The result satisfies the input predicate used by the native dummy worker. -/
theorem next_run (p q : Fin 3 → Word w) (initial : Memory w)
    (hl : (p 0).val = nL) (ht : (p 1).val = J) (pad : ℕ) (hp : (q 0).val = pad)
    (start : q 1 = p 2) (hw : 2 < 2^w) (fit : (p 2).val+N*(J*nL) ≤ 2^w) :
    let P := ((template nextCode 0).instantiate w p).program
    ∃ rs, FilledRun P 19 1 18 (N*(J*nL)) (p 2) (fun i => nextValue p (wd i)) initial rs ∧
      DummyTables vertices tags lanes pad q (after initial (eventLog rs)) := by
  intro P
  obtain ⟨rs,hr⟩ := direct_run P 19 16 _ (p 2) (nextValue p) initial fit (next_native p)
  refine ⟨rs,hr,hw,hp,start ▸ fit,fun b => ?_⟩
  rw [start, hr.filled _ b.isLt, nextValue_eq vertices tags lanes p b hl ht (by omega)]
  exact val_wd ((siteIndex vertices tags lanes _).isLt.trans_le (by omega))

end CompressorRecords.SlotOwners.Aux

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing widths in canonical outgoing-port order

Look up an outgoing slot's absolute field in the sorted incidence row. Its
numeric arc identifier identifies the old arc, role edge and subdivision.
Read the corresponding split-width cell. A dummy uses a masked zero offset
and writes zero independently of the value read there.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem events_after (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) = writeMemory m (p 7+i) (width p m i) := rfl

theorem events_work (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 42 ∧ countProbes (events p m i) = 3 := ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem visit_trace (p : Fin 8 → Word w) (m : Memory w) (i : Word w) (regs : Regs w 12) :
    ∃ rs, trace p i visit regs m = some (events p m i, rs, after m (events p m i)) ∧ rs 0=i+1 := by
  rw [events_after]
  simp (config := {decide := true}) [visit,trace,Op.effect,Function.update,events,splitAddr,width,
    offset,keep,arc,row,divW,modW,BinaryOp.eval]
  repeat' apply And.intro
  all_goals rfl

theorem native (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 43 (M.program.start i) m [] = some ⟨events p m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hv⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate w p
  change execute M.program (1+visit.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template,run_eq_trace,ht]; simp [hv]

private theorem div_val (x y : Word w) : (divW x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)
private theorem mod_val (x y : Word w) : (modW x y).val = x.val % y.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)

private theorem keep_eq (p : Fin 8 → Word w) (a : Word w) (fit : a.val+1 < 2^w) :
    keep p a = if a.val < (p 4).val then 1 else 0 := by
  have h1 : (1 : Word w).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have hs : (a+1).val=a.val+1 := by rw [Fin.val_add,h1,Nat.mod_eq_of_lt fit]
  change Fin.ofNat _ ((divW (p 4) (a+1)).val/(divW (p 4) (a+1)).val) = _
  rw [div_val,hs]
  by_cases h : a.val < (p 4).val
  · rw [ite_eq_left h,Nat.div_self (Nat.div_pos h (Nat.zero_lt_succ _))]; rfl
  · rw [ite_eq_right h,Nat.div_eq_of_lt (by omega : (p 4).val < a.val+1)]; rfl

theorem row_val (p : Fin 8 → Word w) (i : Word w) (hw : 2 < 2^w)
    (hr : (p 5).val+rowNumber (p 0).val i.val < 2^w) :
    (row p i).val = (p 5).val+rowNumber (p 0).val i.val := by
  have htwo : (2 : Word w).val=2 := Nat.mod_eq_of_lt hw
  simp only [row,Fin.val_add,Fin.val_mul,div_val,mod_val,htwo,Nat.mod_mul_mod,Nat.mod_add_mod,Nat.add_mod_mod]
  exact Nat.mod_eq_of_lt hr

/-- A genuine field reads its old arc's split-width word. A dummy reads a
safe fixed address and supplies zero irrespective of that word. -/
theorem width_eq (p : Fin 8 → Word w) (m : Memory w) (i : Word w) (hw : 2 < 2^w)
    (hr : (p 5).val+rowNumber (p 0).val i.val < 2^w) :
    let a := (m ((p 5).val+rowNumber (p 0).val i.val)).val/2
    let idx := splitNumber (p 1).val (p 2).val (p 3).val a
    (a < (p 4).val → (p 6).val+idx < 2^w) →
      (splitAddr p m i).val = (if a < (p 4).val then (p 6).val+idx else (p 6).val) ∧
      width p m i = if a < (p 4).val then m ((p 6).val+idx) else 0 := by
  intro a idx hf
  have htwo : (2 : Word w).val = 2 := Nat.mod_eq_of_lt hw
  have ha : (arc p m i).val = a := by rw [arc,div_val,htwo,row_val p i hw hr]
  have hab : a+1 < 2^w := by
    dsimp only [a]
    have := (m ((p 5).val+rowNumber (p 0).val i.val)).isLt
    omega
  have hk := keep_eq p (arc p m i) (ha ▸ hab)
  rw [ha] at hk
  by_cases h : a < (p 4).val
  · rw [ite_eq_left h] at hk
    have off : (offset p (arc p m i)).val = idx := by
      simp only [offset, Fin.val_add,Fin.val_mul,div_val,mod_val,htwo,Nat.mod_mul_mod,Nat.mul_mod_mod,
        Nat.mod_add_mod,ha]
      exact Nat.mod_eq_of_lt (by have := hf h; omega : idx < 2^w)
    have hs : (splitAddr p m i).val = (p 6).val+idx := by
      rw [splitAddr,hk,one_mul,Fin.val_add,off,Nat.mod_eq_of_lt (hf h)]
    simp [width,hk,hs,h]
  · rw [ite_eq_right h] at hk
    simp [splitAddr,width,hk,h]

/-- Full canonical outgoing-width pass, with read-only input regions below
the output head. Each record costs one call, two reads and one write. -/
theorem run (p : Fin 8 → Word w) (m : Memory w) (n : ℕ) (fit : (p 7).val+n ≤ 2^w)
    (hreads : ∀ j < n, let i := Fin.ofNat (2^w) j
      (row p i).val < (p 7).val ∧ (splitAddr p m i).val < (p 7).val) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 43 (some 0) m (List.replicate n []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat _ n) ∧
      (∀ j < n, after m (eventLog rs) ((p 7).val+j) = width p m (Fin.ofNat _ j)) ∧
      (∀ a, a < (p 7).val ∨ (p 7).val+n ≤ a → after m (eventLog rs) a=m a) ∧
      RAMBuckets.cost Report.probes rs = 4*n := by
  intro M
  obtain ⟨rs, hr,hc,hf,hframe,_,_,hcost⟩ := SlotOwnerPass.run M.program 43 3 42 (p 7).val 0 n
    (fun i ↦ width p m (Fin.ofNat _ i)) m (by simpa using fit) (by
      intro j _ hj mem frame
      let i := Fin.ofNat (2^w) j
      obtain ⟨hrow,hsplit⟩ := hreads j (by simpa using hj)
      have hR : mem (row p i).val = m (row p i).val := frame _ (.inl (by omega))
      have ha : arc p mem i = arc p m i := congrArg (fun x ↦ divW x 2) hR
      have hs : splitAddr p mem i = splitAddr p m i := by unfold splitAddr; rw [ha]
      have value : width p mem i = width p m i := by
        have hv := frame (splitAddr p m i).val (.inl (by omega))
        simp only [width,ha,hs,hv]
      have hnext : i+1 = Fin.ofNat _ (j+1) := by apply Fin.ext; simp [i,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]
      have haddr : p 7+i = Fin.ofNat _ ((p 7).val+j) := by apply Fin.ext; simp [i,Fin.val_add,Nat.add_mod_mod]
      exact ⟨events p mem i, by rw [native,hnext], by rw [events_after,haddr,value], (events_work ..).2,(events_work ..).1⟩)
  exact ⟨rs,hr,by simpa using hc,fun j hj ↦ hf j (Nat.zero_le j) (by simpa using hj),
    fun a ha ↦ hframe a (by omega),by simpa using hcost⟩

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width lookup on the sorted shrinking output

The split array is indexed by original old arc (including its lane), role-edge
type, and local subdivision. The canonical outgoing array is indexed by the new
site and its local slot. The two lookups refer to the same selected motif.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule BurstRAM PrimedStackRAM

variable {V H Tag L : Type} {d c N J nL degree pad w : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

theorem SplitRows.congr_below {oldWidth : P.Motif → Fin 4 → ℕ} {base stop : ℕ} {m m' : Memory w}
    (split : SplitRows P subdiv vertices tags lanes oldWidth base m)
    (room : base+(oldBaseArcCount N J d c*nL)*4*(∑t,subdiv t) ≤ stop) (frame : ∀ a < stop, m' a=m a) :
    SplitRows P subdiv vertices tags lanes oldWidth base m' := by
  intro i
  rw [frame _ (by have := splitOffset_lt P subdiv vertices tags lanes i; omega)]
  exact split i

private theorem divLow {n : ℕ} (x : Fin n) (h : ℕ) : (x.val+n*h)/n=h := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.isLt),Nat.div_eq_of_lt x.isLt,Nat.zero_add]
private theorem modLow {n : ℕ} (x : Fin n) (h : ℕ) : (x.val+n*h)%n=x.val := by simp [Nat.mod_eq_of_lt x.isLt]

/-- Reading the digits of a genuine absolute ID produces its exact split-row offset. -/
theorem splitNumber_genuine (i : Id P.Motif subdiv) :
    splitNumber nL (∑ t,subdiv t) (oldBaseArcCount N J d c)
        (arcAddress P subdiv vertices tags lanes pad (.inl i)).val =
      ((oldArcIndex P vertices tags lanes i.2.1.val).val*4+i.1.val)*(∑ t,subdiv t)+i.2.2.val := by
  let old := P.baseMotifIndex vertices tags (P.baseMotif i.2.1)
  let g := lanes (P.sourceLane i.2.1)
  let j := i.2.2.castLE (Finset.single_le_sum (fun t _ ↦ Nat.zero_le (subdiv t)) (Finset.mem_univ i.1))
  have hk : (relativeKey P subdiv vertices tags i).val = j.val + (∑ t,subdiv t)*(old.val+(oldBaseArcCount N J d c)*i.1.val) := by
    change j.val+(∑ t,subdiv t)*old.val+(oldBaseArcCount N J d c*(∑ t,subdiv t))*i.1.val=_
    ring
  have ha : (arcAddress P subdiv vertices tags lanes pad (.inl i)).val = g.val + nL*(relativeKey P subdiv vertices tags i).val := rfl
  have hold : (oldArcIndex P vertices tags lanes i.2.1.val).val = g.val+nL*old.val := rfl
  rw [splitNumber,ha,divLow,modLow,hk,divLow,modLow,divLow,modLow,hold]
  change _ = ( _ * 4 + i.1.val)*(∑ t,subdiv t)+j.val
  ring

private theorem width_atLane (layout : Bool) (oldWidth : P.Motif → Fin 4 → ℕ)
    (outgoing : PaddedId (V×Tag) (Id P.BaseMotif subdiv) pad ≃ (V×Tag)×Fin degree)
    (z : PaddedId (V×Tag) (Id P.BaseMotif subdiv) pad) (g : L) :
    P.shrinkSlotWidth layout subdiv oldWidth outgoing (outgoing z,g) =
      Sum.elim (fun i : Id P.Motif subdiv ↦ splitWidth (oldWidth i.2.1 i.1) (subdiv i.1) i.2.2)
        (fun _ ↦ 0) (atLane P subdiv layout z g) := by
  cases z with
  | inr p => exact P.shrinkSlotWidth_padding layout subdiv oldWidth outgoing p g
  | inl z =>
    let e := P.survivingLaneEquiv layout subdiv
    have h := P.shrinkSlotWidth_genuine layout subdiv oldWidth outgoing (e.symm (z,g))
    rw [P.shrinkArcEquiv_genuine] at h
    change P.shrinkSlotWidth layout subdiv oldWidth outgoing
      ((outgoing (.inl (e (e.symm (z,g))).1)),(e (e.symm (z,g))).2) = _ at h
    rwa [e.apply_symm_apply] at h

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L] [Module (ZMod 2) Tag]

/-- One actual outgoing slot: both read addresses are inside their allocated
input regions and the written word is the width used in the semantic shrinking step. -/
theorem readback (layout : Bool) (oldWidth : P.Motif → Fin 4 → ℕ)
    (hc : 2 ≤ c) (hφ : P.slots.ValidTagOffsets P.tagShift P.offset)
    (hd : survivingDegree d c subdiv ≤ degree) (hJ : 1 < J) (p : Fin 8 → Word w) (m : Memory w)
    (hdg : (p 0).val=degree) (hl : (p 1).val=nL) (hs : (p 2).val=∑ t,subdiv t)
    (hb : (p 3).val=oldBaseArcCount N J d c) (hg : (p 4).val=keyCount N J d c subdiv*nL)
    (hw : 2 < 2^w) (hrow : (p 5).val+((N*(J*nL))*2)*degree ≤ (p 7).val)
    (hsplit : (p 6).val+(oldBaseArcCount N J d c*nL)*4*(∑t,subdiv t) ≤ (p 7).val)
    (hs0 : (p 6).val < (p 7).val) (e : ((V×Tag)×L)×Fin degree) (split : SplitRows P subdiv vertices tags lanes oldWidth (p 6).val m) :
    let pad := degree-survivingDegree d c subdiv
    let D := slotDirectory P subdiv vertices tags lanes layout (pad := pad)
    let hD := fun b ↦ (slotDirectory_degree P subdiv vertices tags lanes hc layout b).trans (Nat.add_sub_of_le hd)
    let := P.slotIdentifierOrder vertices tags subdiv
    let I := P.regularizedSlotIndexing hc hφ layout subdiv hd tags hJ
    let cursor := Fin.ofNat (2^w) (portIndex vertices tags lanes e).val
    (∀ x, m ((p 5).val+(sortedFields D degree hD x).val) = Fin.ofNat _ (D.address x).val) →
    RecordCount N J nL d c pad subdiv*2 ≤ 2^w →
      (row p cursor).val < (p 7).val ∧ (splitAddr p m cursor).val < (p 7).val ∧
      width p m cursor = Fin.ofNat _ (P.shrinkSlotWidth layout subdiv oldWidth I.outgoing ((e.1.1,e.2),e.1.2)) := by
  intro pad D hD order I cursor tab fits
  let p₀ := (e.1.1,e.2)
  let z := I.outgoing.symm p₀
  let i := atLane P subdiv layout z e.1.2
  have hz : paddedBaseId P subdiv i = z := baseId_atLane P subdiv layout z e.1.2
  have hsrc : I.outgoing z = p₀ := I.outgoing.apply_symm_apply p₀
  have hend := (endpoints_atLane P subdiv tags layout z e.1.2).1
  have hpos : actualEnd P subdiv tags layout false i = (e.1.1.1,e.1.1.2,e.1.2) :=
    hend.trans (congrArg (fun b : V×Tag ↦ (b.1,b.2,e.1.2)) ((I.src_eq z).symm.trans (congrArg Prod.fst hsrc)))
  let owner := siteIndex vertices tags lanes (e.1.1.1,e.1.1.2,e.1.2)
  have hcursorBound : (portIndex vertices tags lanes e).val < ((N*(J*nL))*2)*degree :=
    (portIndex vertices tags lanes e).isLt.trans_le (Nat.mul_le_mul_right degree (by omega))
  have hv : cursor.val = (portIndex vertices tags lanes e).val := Nat.mod_eq_of_lt (by have := (p 7).isLt; omega)
  have hrect : rowNumber (p 0).val cursor.val = (sortedFields D degree hD (i,0)).val := by
    have h := rectangular_slot P subdiv vertices tags lanes hc hφ layout hd hJ i 0
    change (sortedFields D degree hD (i,0)).val = (I.outgoing (paddedBaseId P subdiv i)).2.val+degree*(D.owner (i,0)).val at h
    rw [hz,hsrc] at h
    change (sortedFields D degree hD (i,0)).val = e.2.val+degree*(0+2*(siteIndex vertices tags lanes (actualEnd P subdiv tags layout false i)).val) at h
    rw [h,hpos,hv,hdg]
    change rowNumber degree (e.2.val+degree*owner.val) = e.2.val+degree*(0+2*owner.val)
    rw [rowNumber,divLow,modLow]; ring
  have hlt : (p 5).val+rowNumber (p 0).val cursor.val < (p 7).val := by
    rw [hrect]; have hi : (sortedFields D degree hD (i,0)).val < ((N*(J*nL))*2)*degree := (sortedFields D degree hD (i,0)).isLt; omega
  have hfa : (m ((p 5).val+rowNumber (p 0).val cursor.val)).val/2 = (arcAddress P subdiv vertices tags lanes pad i).val := by
    rw [hrect,tab,Fin.val_ofNat,Nat.mod_eq_of_lt ((D.address (i,0)).isLt.trans_le fits)]
    exact divLow (0 : Fin 2) (arcAddress P subdiv vertices tags lanes pad i).val
  have hwidth := width_atLane P subdiv layout oldWidth I.outgoing z e.1.2
  rw [hsrc] at hwidth
  change P.shrinkSlotWidth layout subdiv oldWidth I.outgoing ((e.1.1,e.2),e.1.2) = Sum.elim _ _ i at hwidth
  have hwval := width_eq p m cursor hw (hlt.trans (p 7).isLt)
  dsimp only at hwval
  rw [hfa,hl,hs,hb,hg] at hwval
  refine ⟨(row_val p cursor hw (hlt.trans (p 7).isLt)).trans_lt hlt,?_⟩
  cases he : i with
  | inr x =>
    have ge : ¬ (arcAddress P subdiv vertices tags lanes pad (.inr x)).val < keyCount N J d c subdiv*nL := by
      change ¬ keyCount N J d c subdiv*nL + _ < _; omega
    rw [he] at hwval hwidth
    obtain ⟨haddr,hvalue⟩ := hwval (fun bad ↦ (ge bad).elim)
    exact ⟨by simpa only [ite_eq_right ge,haddr] using hs0, by rw [hwidth]; exact hvalue.trans (ite_eq_right ge)⟩
  | inl j =>
    have real : (arcAddress P subdiv vertices tags lanes pad (.inl j)).val < keyCount N J d c subdiv*nL :=
      (finProdFinEquiv (relativeKey P subdiv vertices tags j,lanes (P.sourceLane j.2.1))).isLt
    rw [he] at hwval hwidth
    rw [splitNumber_genuine] at hwval
    let old := oldArcIndex P vertices tags lanes j.2.1.val
    let idx := (old.val*4+j.1.val)*(∑ t,subdiv t)+j.2.2.val
    have ho := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt old.isLt)
    rw [Nat.succ_mul] at ho
    have ht : old.val*4+j.1.val+1 ≤ (oldBaseArcCount N J d c*nL)*4 := by have := j.1.isLt; omega
    have hu := Nat.mul_le_mul_right (∑t,subdiv t) ht
    rw [Nat.succ_mul] at hu
    have hj : j.2.2.val < ∑t,subdiv t := j.2.2.isLt.trans_le
      (Finset.single_le_sum (fun t _ ↦ Nat.zero_le (subdiv t)) (Finset.mem_univ j.1))
    have hi : (p 6).val+idx < (p 7).val := by dsimp only [idx]; omega
    obtain ⟨haddr,hvalue⟩ := hwval (fun _ ↦ hi.trans (p 7).isLt)
    rw [ite_eq_left real] at haddr hvalue
    exact ⟨haddr.trans_lt hi, hvalue.trans (by rw [hwidth]; exact split j)⟩

/-- Every canonical outgoing width is written once, including all zero-width
slots and the dummy tail. -/
theorem write_all (layout : Bool) (oldWidth : P.Motif → Fin 4 → ℕ)
    (hc : 2 ≤ c) (hφ : P.slots.ValidTagOffsets P.tagShift P.offset)
    (hd : survivingDegree d c subdiv ≤ degree) (hJ : 1 < J) (p : Fin 8 → Word w) (m : Memory w)
    (hdg : (p 0).val=degree) (hl : (p 1).val=nL) (hs : (p 2).val=∑ t,subdiv t)
    (hb : (p 3).val=oldBaseArcCount N J d c) (hg : (p 4).val=keyCount N J d c subdiv*nL)
    (hw : 2 < 2^w) (hrow : (p 5).val+((N*(J*nL))*2)*degree ≤ (p 7).val)
    (hsplit : (p 6).val+(oldBaseArcCount N J d c*nL)*4*(∑t,subdiv t) ≤ (p 7).val)
    (hs0 : (p 6).val < (p 7).val) (split : SplitRows P subdiv vertices tags lanes oldWidth (p 6).val m)
    (room : (p 7).val+(N*(J*nL))*degree ≤ 2^w) :
    let pad := degree-survivingDegree d c subdiv
    let D := slotDirectory P subdiv vertices tags lanes layout (pad := pad)
    let hD := fun b ↦ (slotDirectory_degree P subdiv vertices tags lanes hc layout b).trans (Nat.add_sub_of_le hd)
    let := P.slotIdentifierOrder vertices tags subdiv
    let I := P.regularizedSlotIndexing hc hφ layout subdiv hd tags hJ
    let M := (template visit 0).instantiate w p
    let n := (N*(J*nL))*degree
    (∀ x, m ((p 5).val+(sortedFields D degree hD x).val) = Fin.ofNat _ (D.address x).val) →
    RecordCount N J nL d c pad subdiv*2 ≤ 2^w →
    ∃ rs, runSegment M.program 43 (some 0) m (List.replicate n []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat _ n) ∧
      (∀ e, after m (eventLog rs) ((p 7).val+(portIndex vertices tags lanes e).val) =
        Fin.ofNat _ (P.shrinkSlotWidth layout subdiv oldWidth I.outgoing ((e.1.1,e.2),e.1.2))) ∧
      (∀ addr, addr < (p 7).val ∨ (p 7).val+n ≤ addr → after m (eventLog rs) addr=m addr) ∧
      RAMBuckets.cost Report.probes rs = 4*n := by
  intro pad D hD order I M n tab hspace
  have step e := readback P subdiv vertices tags lanes layout oldWidth hc hφ hd hJ p m hdg hl hs hb hg
    hw hrow hsplit hs0 e split tab hspace
  let ord := portIndex vertices tags lanes (degree := degree)
  obtain ⟨rs,hr,cursor,written,frame,cost⟩ := run p m n room (fun j hj ↦ by
    let e := ord.symm ⟨j,hj⟩
    have hi : (portIndex vertices tags lanes e).val = j := congrArg Fin.val (ord.apply_symm_apply ⟨j,hj⟩)
    obtain ⟨a,b,_⟩ := step e
    rw [hi] at a b; exact ⟨a,b⟩)
  exact ⟨rs,hr,cursor,fun e ↦ (written _ (ord e).isLt).trans (step e).2.2,frame,cost⟩

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBuildInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the input tables for the selected slot directory

Four independent one-call phases publish the subdivision lengths. The following
scans write the selected roles, compute the cyclic site successor and clear every
append counter. The old arc and split-width rows precede the newly allocated
tables and survive all seven phases.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Preparation

open Compression Compression.PackingData SlotOwners SlotLevel Slots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The four one-call phases restart their local cursor and publish one value each. -/
theorem publish_run (base : ℕ) (values : Fin 4 → ℕ) (mem : Memory w) (i : Fin 4) :
    let P := ((BlockPlanner.publish (.lit (base+i.val)) (.lit (values i))).worker.table.instantiate
      w (publishBank base values w i)).program
    runSegment P 7 (some 0) mem [[]] = some [published base values w i] := by
  intro P
  have he := (BlockPlanner.publish_native (.lit (base+i.val)) (.lit (values i))
    (publishBank base values w i) 0 mem).1
  change execute P 7 (P.start 0) mem [] = some ⟨_,some (0+1)⟩ at he
  simp only [runSegment,he,Option.map_some,List.cons.injEq,Option.some.injEq,and_true]
  simp only [zero_add]
  rfl

private theorem published_after (base : ℕ) (values : Fin 4 → ℕ) (mem : Memory w)
    (fit : base+4 ≤ 2^w) (addr : ℕ) :
    let final := after mem (eventLog (List.ofFn (published base values w)))
    (∀ i : Fin 4, addr = base+i.val → final addr = word (values i)) ∧
      (addr < base ∨ base+4 ≤ addr → final addr = mem addr) := by
  have val (i : Fin 4) : (word (w := w) (base+i.val)).val = base+i.val :=
    Nat.mod_eq_of_lt (by have := i.isLt; omega)
  let update (m : Memory w) (i : Fin 4) := writeMemory m (word (base+i.val)) (word (values i))
  change (∀ i : Fin 4, addr = base+i.val →
    update (update (update (update mem 0) 1) 2) 3 addr = _) ∧
    (addr < base ∨ base+4 ≤ addr → update (update (update (update mem 0) 1) 2) 3 addr = _)
  simp only [update,writeMemory]
  rw [val 3,val 2,val 1,val 0]
  simp only [Fin.val_zero, show (1 : Fin 4).val = 1 by rfl,
    show (2 : Fin 4).val = 2 by rfl, show (3 : Fin 4).val = 3 by rfl]
  constructor
  · rintro i rfl
    fin_cases i <;> simp +arith
  · intro ha
    repeat rw [ite_eq_right (by omega)]

private theorem cost_one (rs : List (Report w)) (hp : ∀ r ∈ rs, r.probes = 1) :
    RAMBuckets.cost Report.probes rs = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [RAMBuckets.cost,hp r (by simp),ih (fun q hq ↦ hp q (by simp [hq])),List.length_cons,Nat.mul_succ]
    omega

variable {a b g : ℕ} (X : State a (packingLaneBits a g))

/-- Preservation of both previously materialized slot inputs under the
preparation program's frame, including every selected split-width cell. -/
theorem preserve_rows (h : Heads) (layout : Bool) (splitHead : ℕ)
    (width : X.packingData.Motif → Fin 4 → ℕ) (mem out : Memory w) :
    let s := levelShape (b := b) X
    let split := SlotWidthScan.SplitRows X.packingData s.subdivisions X.baseIndex
      (bitWordFinEquiv (Shrink.J a)) (bitWordFinEquiv g) width splitHead
    h.oldArc+4*DemandRAM.absoluteCount X ≤ h.role →
    splitHead+DemandRAM.absoluteCount X*4*(∑ t,s.subdivisions t) ≤ h.role →
    (∀ addr < h.role, out addr = mem addr) →
    DemandRAM.RoleColumns X layout h.oldArc mem → split mem →
    DemandRAM.RoleColumns X layout h.oldArc out ∧ split out := by
  intro s split oldRoom splitRoom frame cols widths
  refine ⟨⟨?_,?_⟩, SlotWidthScan.SplitRows.congr_below _ _ _ _ _ widths splitRoom frame⟩
  · intro e
    have he : (DemandRAM.absoluteIndex X e).val < DemandRAM.absoluteCount X := (DemandRAM.absoluteIndex X e).isLt
    rw [frame _ (by omega),cols.cd]
  · intro e u
    have he : (DemandRAM.absoluteIndex X e.val).val < DemandRAM.absoluteCount X := (DemandRAM.absoluteIndex X e.val).isLt
    have hu : roleOffset u < 3 := by cases u <;> decide
    rw [frame _ (by omega),cols.packed]

/-- The prepared memory supplies both owner workers and all zero append counters.
Every external cell before the role table or beyond the counters retains its
initial value. The older split-width rows can therefore use the same frame. -/
theorem run (h : Heads) (layout : Bool) (mem : Memory w) :
    let s := levelShape (b := b) X
    let tags := bitWordFinEquiv (Shrink.J a)
    let lanes := bitWordFinEquiv g
    DemandRAM.RoleColumns X layout h.oldArc mem →
    h.oldArc+4*DemandRAM.absoluteCount X ≤ h.role → h.role+8 ≤ h.nextSite →
    h.nextSite+sites s ≤ h.subdivisions → h.subdivisions+4 ≤ h.scratch → rowsHead s h < 2^w →
    s.lanes < 2^w → s.tags < 2^w → (∑ t,s.subdivisions t) < 2^w → s.newDegree < 2^w →
    ∃ r : Reports w, r.Native s h layout mem ∧ r.Cursors s ∧
      GenuineTables X.packingData s.subdivisions X.baseIndex tags lanes layout (bank s h w .genuineOwners) (r.final mem) ∧
      DummyTables X.baseIndex tags lanes (pad s) (bank s h w .dummyOwners) (r.final mem) ∧
      (∀ u : Word w, u.val < owners s+fields s → r.final mem (h.scratch+fields s+u.val) = 0) ∧
      (∀ addr, addr < h.role ∨ rowsHead s h ≤ addr → r.final mem addr = mem addr) ∧
      RAMBuckets.cost Report.probes r.all = 24+2*sites s+2*(owners s+fields s) := by
  intro s tags lanes cols oldRoom roleRoom nextRoom subRoom fit laneFit tagFit sumFit degreeFit
  let cnt := owners s+fields s
  let start := h.scratch+fields s
  have room : start+cnt < 2^w := fit
  let p := published h.subdivisions s.subdivisions w
  let m₁ := after mem (eventLog (List.ofFn p))
  let rb := roleBank h layout w
  let cb := cyclicBank s h w
  let gb := bank s h w .genuineOwners
  let db := bank s h w .dummyOwners
  have oldSize : DemandRAM.absoluteCount X = oldBaseArcCount s.bases s.tags s.oldDegree s.colors * s.lanes := rfl
  have lanePos : 0 < s.lanes := Nat.two_pow_pos _
  have baseLe := Nat.le_mul_of_pos_right (oldBaseArcCount s.bases s.tags s.oldDegree s.colors) lanePos
  rw [← oldSize] at baseLe
  have scratchLe : h.scratch ≤ start := Nat.le_add_right ..
  have roleVal : (rb 1).val = h.role := Nat.mod_eq_of_lt (by omega : h.role < 2^w)
  have nextVal : (cb 2).val = h.nextSite := Nat.mod_eq_of_lt (by omega : h.nextSite < 2^w)
  have subVal : (gb 5).val = h.subdivisions := Nat.mod_eq_of_lt (by omega : h.subdivisions < 2^w)
  have oldVal : (gb 3).val = h.oldArc := Nat.mod_eq_of_lt (by omega : h.oldArc < 2^w)
  have clrVal : (word (w := w) start).val = start := Nat.mod_eq_of_lt (by omega)
  obtain ⟨rs,roleRun,roleData⟩ := Aux.roles_run layout rb m₁ rfl (by rw [roleVal]; omega)
  let m₂ := after m₁ (eventLog rs)
  have padFit : pad s < 2^w := (Nat.sub_le ..).trans_lt degreeFit
  obtain ⟨ns,nextRun,nextData⟩ := Aux.next_run X.baseIndex tags lanes cb db m₂
    (Nat.mod_eq_of_lt laneFit) (Nat.mod_eq_of_lt tagFit) (pad s) (Nat.mod_eq_of_lt padFit)
    rfl (by omega) (by rw [nextVal]; change h.nextSite+sites s ≤ _; omega)
  let m₃ := after m₂ (eventLog ns)
  obtain ⟨cs,clearRun,clearData,clearFrame,clearCursor,clearLength,clearWork⟩ :=
    SliceRAM.clearPass_run (word start) cnt (by rw [clrVal]; omega) (by omega) m₃
  rw [clrVal] at clearData clearFrame
  let r : Reports w := ⟨p,rs,ns,cs⟩
  have final : r.final mem = after m₃ (eventLog cs) := by
    simp only [r,Reports.final,Reports.all,eventLog,List.flatMap_append,after,List.foldl_append,m₃,m₂,m₁]
  have roleFrame (x : ℕ) (hx : x < h.role ∨ h.role+8 ≤ x) : m₂ x = m₁ x :=
    roleRun.frame x (roleVal ▸ hx)
  have nextFrame (x : ℕ) (hx : x < h.nextSite ∨ h.nextSite+sites s ≤ x) : m₃ x = m₂ x :=
    nextRun.frame x (nextVal ▸ hx)
  have finalFrame (x : ℕ) (hx : x < h.role ∨ rowsHead s h ≤ x) : r.final mem x = mem x := by
    change x < h.role ∨ start+cnt ≤ x at hx
    rw [final,clearFrame x (by omega),nextFrame x (by omega),roleFrame x (by omega)]
    exact (published_after _ _ mem (by omega) x).2 (by omega)
  have roles : (gb 4).val = h.role := roleVal
  have dummyHead : (db 1).val = h.nextSite := nextVal
  refine ⟨r, ⟨fun i ↦ publish_run _ _ _ i,roleRun.executed,nextRun.executed,clearRun⟩,
    ⟨fun _ ↦ rfl,roleRun.cursor,nextRun.cursor,clearCursor⟩, ?_, ?_, ?_, finalFrame, ?_⟩
  · refine ⟨Nat.mod_eq_of_lt laneFit,Nat.mod_eq_of_lt sumFit,
      Nat.mod_eq_of_lt (show oldBaseArcCount s.bases s.tags s.oldDegree s.colors < 2^w by omega),
      Nat.mod_eq_of_lt (show owners s < 2^w by dsimp only [cnt] at room; omega),
      by rw [oldVal,← oldSize]; omega, by rw [roles]; omega, by rw [subVal]; omega, ?_, ?_, ?_, ?_⟩
    · intro t u
      have idx : 2*t.val+u.val < 8 := by have := t.isLt; have := u.isLt; omega
      rw [roles,final,clearFrame _ (by omega),nextFrame _ (by omega),← roleVal]
      exact roleData t u
    · intro t
      have ht := t.isLt
      rw [subVal,final,clearFrame _ (by omega),nextFrame _ (by omega),roleFrame _ (by omega)]
      have cell : m₁ (h.subdivisions+t.val) = word (s.subdivisions t) :=
        (published_after h.subdivisions s.subdivisions mem (by omega) _).1 t rfl
      rw [cell]
      exact Nat.mod_eq_of_lt ((Finset.single_le_sum (fun i _ ↦ Nat.zero_le (s.subdivisions i))
        (Finset.mem_univ t)).trans_lt sumFit)
    · intro e
      have he : (DemandRAM.absoluteIndex X e).val < DemandRAM.absoluteCount X := (DemandRAM.absoluteIndex X e).isLt
      rw [oldVal]
      change (r.final mem (h.oldArc+4*(DemandRAM.absoluteIndex X e).val+3)).val = _
      rw [finalFrame _ (.inl (by omega))]
      exact cols.cd e
    · intro e u
      have he : (DemandRAM.absoluteIndex X e.val).val < DemandRAM.absoluteCount X := (DemandRAM.absoluteIndex X e.val).isLt
      have hu : roleOffset u < 3 := by cases u <;> decide
      rw [oldVal]
      change (r.final mem (h.oldArc+4*(DemandRAM.absoluteIndex X e.val).val+roleOffset u)).val = _
      rw [finalFrame _ (.inl (by omega))]
      exact cols.packed e u
  · refine ⟨nextData.twoFits,nextData.padCount,nextData.nextFits,?_⟩
    intro i
    have hi : i.val < sites s := i.isLt
    rw [final,clearFrame _ (.inl (by rw [dummyHead]; omega))]
    exact nextData.nextSite i
  · intro u hu
    rw [final]
    exact clearData _ (by omega) (by change u.val < cnt at hu; omega)
  · have pc : RAMBuckets.cost Report.probes (List.ofFn p) = 8 := by
      rw [cost_one _ (by intro rep hr; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr; rfl),List.length_ofFn]
    have cc := cost_one cs (fun rep hr ↦ (clearWork rep hr).1)
    rw [clearLength] at cc
    simp only [r,Reports.all,RAMBuckets.cost_append,pc,roleRun.cost,nextRun.cost,cc]
    rfl

end CompressorRecords.ShrinkSlots.Preparation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOutputLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The six shared columns of a shrinking output

The sorted slot pass already writes the base mate and displacement. Allocate
the base inverse, actual forward and inverse, and outgoing widths in the
following address ranges. Their lengths are the actual numbers of base or
lifted slots. The full six-column directory then supplies subsequent passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open SlotLevel BurstRAM Compression Slots

variable (s : Shape) (h : Heads)

private theorem add_index {w n : ℕ} (base : ℕ) (i : Fin n) (bound : base+n ≤ 2^w) :
    ((Fin.ofNat (2^w) base : Word w)+Fin.ofNat _ i.val).val=base+i.val := by
  have hi := i.isLt
  rw [Fin.val_add,Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : base < 2^w),
    Nat.mod_eq_of_lt (by omega : i.val < 2^w),Nat.mod_eq_of_lt (by omega)]

/-- The numeric arrays are precisely the common incidence directory expected
by the next cursor, shrink or refresh calculation. -/
theorem Stored.represents {s : Shape} {h : Heads} {a l w : ℕ} {Y : State a l} {m : Memory w}
    (data : Stored s h Y m) (hb : Fintype.card Y.Base*2^a=baseArcs s)
    (ha : Fintype.card Y.Base*2^l*2^a=actualCount s) (fit : finish s h < 2^w) :
    (directory s h w).Represents Y m := by
  have h₁ : targetsHead s h+baseArcs s=shiftsHead s h := rfl
  have h₂ : shiftsHead s h+baseArcs s=inverseBaseHead s h := rfl
  have h₃ : inverseBaseHead s h+baseArcs s=outHead s h := rfl
  have h₄ : outHead s h+actualCount s=inHead s h := rfl
  have h₅ : inHead s h+actualCount s=widthHead s h := rfl
  have h₆ : widthHead s h+actualCount s=finish s h := rfl
  constructor <;> intro e <;> simp only [IncidenceDirectory.basePort_number,IncidenceDirectory.actualPort_number,
    directory,CursorRAM.encode] <;> rw [add_index _ _ (by omega)]
  · exact data.baseOut e
  · exact data.baseIn e
  · exact data.shift e
  · exact data.actualOut e
  · exact data.actualIn e
  · exact data.width e

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected shrinking state's canonical width column

The graph and slot order read by the width writer are those used in the
selected compression branch. The old-arc-indexed split words are mapped to
the outgoing ports of the next state in its stored base order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {a b g w : ℕ}
  {δ factor : ℝ}
  {k : Type*}
  [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.instDecidableEqBase_p1
/-- Re-association of base, tag and remaining lane in the two mixed-radix
implementations produces the same canonical port number. -/
theorem portIndex_next (e : ((X.shrinkNext B ready sel).Base × BitWord g) × Fin (2^b)) :
    (SlotWidthScan.portIndex X.baseIndex (bitWordFinEquiv (packingTagBits (2^a))) (bitWordFinEquiv g) e).val =
      (IncidenceDirectory.actualOrder (X.shrinkNext B ready sel) e).val := by
  let v := (X.baseIndex e.1.1.1).val
  let t := (bitWordFinEquiv (packingTagBits (2^a)) e.1.1.2).val
  let l := (bitWordFinEquiv g e.1.2).val
  let J := 2^packingTagBits (2^a)
  change e.2.val+2^b*(l+2^g*t+(J*2^g)*v) = e.2.val+2^b*(l+2^g*(t+J*v))
  ring

/-- Actual native width scan in state coordinates. Its input split rows can
be the simultaneously established rows of `ShrinkSliceSweep.graph_run`. -/
theorem width_run (h : Heads) (splitHead : ℕ) (m : Memory w) :
    let s := levelShape (b := b) X
    let l := selectedLayout X B sel
    let P := X.packingData
    let tags := bitWordFinEquiv (packingTagBits (2^a))
    let lanes := bitWordFinEquiv g
    let D := slotDirectory P s.subdivisions X.baseIndex tags lanes l (pad := pad s)
    let hD := fun v ↦ (slotDirectory_degree P s.subdivisions X.baseIndex tags lanes (two_le_packingColors a) l v).trans
      (Nat.add_sub_of_le ready.degree_budget)
    let p := widthBank s h splitHead w
    let M := (template SlotWidthScan.visit 0).instantiate w p
    let Y := X.shrinkNext B ready sel
    2 < 2^w → 2^b < 2^w → 2^g < 2^w → (∑t,s.subdivisions t) < 2^w →
    oldBaseArcCount s.bases s.tags s.oldDegree s.colors < 2^w →
    splitHead+(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes)*4*(∑ t,s.subdivisions t) ≤ h.scratch →
    finish s h < 2^w → SlotWidthScan.SplitRows P s.subdivisions X.baseIndex tags lanes (branchWidth X B sel) splitHead m →
    (∀ x, m (rowsHead s h+(sortedFields D (2^b) hD x).val) = Fin.ofNat _ (D.address x).val) →
    ∃ rs, runSegment M.program 43 (some 0) m (List.replicate (actualCount s) []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat _ (actualCount s)) ∧
      (∀ e, after m (eventLog rs) (widthHead s h+(IncidenceDirectory.actualOrder Y e).val) =
        Fin.ofNat _ (Y.width ((e.1.1,e.2),e.1.2))) ∧
      (∀ addr, addr < widthHead s h ∨ finish s h ≤ addr → after m (eventLog rs) addr=m addr) ∧
      RAMBuckets.cost Report.probes rs = 4*actualCount s := by
  intro s l P tags lanes D hD p M Y hw hdw hlw hsw hbw room fit split rows
  have hrow : rowsHead s h+owners s*s.newDegree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right s.newDegree (Nat.le_add_right (owners s) (fields s))) _
  have hheads : h.scratch ≤ rowsHead s h ∧ inverseHead s h+fields s ≤ widthHead s h ∧ widthHead s h+actualCount s=finish s h := by
    refine ⟨(Nat.le_add_right h.scratch (fields s)).trans (Nat.le_add_right _ _), ?_, rfl⟩
    change targetsHead s h ≤ widthHead s h
    calc
      targetsHead s h ≤ shiftsHead s h := Nat.le_add_right _ _
      _ ≤ inverseBaseHead s h := Nat.le_add_right _ _
      _ ≤ outHead s h := Nat.le_add_right _ _
      _ ≤ inHead s h := Nat.le_add_right _ _
      _ ≤ widthHead s h := Nat.le_add_right _ _
  have hgen : keyCount s.bases s.tags s.oldDegree s.colors s.subdivisions*s.lanes ≤ fields s := by
    unfold fields RecordCount; omega
  have hP0 : (p 0).val=2^b := Nat.mod_eq_of_lt hdw
  have hP1 : (p 1).val=2^g := Nat.mod_eq_of_lt hlw
  have hP2 : (p 2).val=∑t,s.subdivisions t := Nat.mod_eq_of_lt hsw
  have hP3 : (p 3).val=oldBaseArcCount s.bases s.tags s.oldDegree s.colors := Nat.mod_eq_of_lt hbw
  have hP4 : (p 4).val=keyCount s.bases s.tags s.oldDegree s.colors s.subdivisions*s.lanes :=
    Nat.mod_eq_of_lt (by omega : keyCount s.bases s.tags s.oldDegree s.colors s.subdivisions*s.lanes < 2^w)
  have hP5 : (p 5).val=rowsHead s h := Nat.mod_eq_of_lt (by omega : rowsHead s h < 2^w)
  have hP6 : (p 6).val=splitHead := Nat.mod_eq_of_lt (by omega : splitHead < 2^w)
  have hP7 : (p 7).val=widthHead s h := Nat.mod_eq_of_lt (by omega : widthHead s h < 2^w)
  have hpos : 0 < actualCount s := by
    rw [← (next_counts X B ready sel).2]; positivity
  have hbase : h.scratch < widthHead s h := by
    simp only [widthHead,inHead,outHead,inverseBaseHead,stopAddress,shiftsHead,targetsHead,inverseHead,rowsHead]; omega
  obtain ⟨rs,hr,hc,output,frame,cost⟩ := SlotWidthScan.write_all P s.subdivisions X.baseIndex tags lanes l
    (branchWidth X B sel) (two_le_packingColors a) (orderedDyadicPacking_validTags X.slots X.baseIndex)
    ready.degree_budget (Nat.one_lt_two_pow (Nat.succ_pos _).ne') p m hP0 hP1 hP2 hP3 hP4 hw
    (by rw [hP5,hP7]; change rowsHead s h+owners s*s.newDegree ≤ widthHead s h; omega)
    (by rw [hP6,hP7]; exact room.trans hbase.le) (by rw [hP6,hP7]; omega) (hP6 ▸ split)
    (by rw [hP7]; change widthHead s h+actualCount s ≤ 2^w; omega)
    (fun x ↦ hP5 ▸ rows x) (by change fields s ≤ 2^w; omega)
  refine ⟨rs,hr,hc,?_,?_,cost⟩
  · intro e
    have he := output e
    rw [hP7,portIndex_next X B ready sel] at he
    exact he
  · intro addr ha; exact frame addr (by rw [hP7]; change addr < widthHead s h ∨ widthHead s h+actualCount s ≤ addr; omega)

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFinish
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the selected shrinking state's incidence directory

One native run produces the sorted endpoint and base tables. The following
three scans invert and lift the base matching, and a final scan gathers the
selected split widths. All six output columns use the exact canonical port
numbers of the next compressor state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {a b g w : ℕ}
  {δ factor : ℝ}
  {k : Type*}
  [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.instDecidableEqBase_p3
/-- All nine passes on a prepared shrinking level. The final representation
feeds the ordinary incidence API and retains the source arrays. -/
theorem from_prepared (h : Heads) (splitHead : ℕ) (mem : Memory w) (hdw : 2^b < 2^w) :
    let s := levelShape (b := b) X
    let l := selectedLayout X B sel
    let P := X.packingData
    let tags := bitWordFinEquiv (packingTagBits (2^a))
    let lanes := bitWordFinEquiv g
    let g₀ := bank s h w .genuineOwners
    let d₀ := bank s h w .dummyOwners
    let Y := X.shrinkNext B ready sel
    GenuineTables P s.subdivisions X.baseIndex tags lanes l g₀ mem →
    DummyTables X.baseIndex tags lanes (pad s) d₀ mem →
    SlotWidthScan.SplitRows P s.subdivisions X.baseIndex tags lanes (branchWidth X B sel) splitHead mem →
    h.oldArc+4*(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes) ≤ h.scratch →
    h.role+8 ≤ h.scratch → h.subdivisions+4 ≤ h.scratch → h.nextSite+sites s ≤ h.scratch →
    splitHead+(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes)*4*(∑t,s.subdivisions t) ≤ h.scratch →
    finish s h < 2^w → (∀ u : Word w, u.val < owners s+fields s → mem (h.scratch+fields s+u.val)=0) →
    ∃ r : Passes w, r.Native s h splitHead mem ∧ r.Cursors s ∧ (directory s h w).Represents Y (r.final mem) ∧
      (∀ addr, addr < h.scratch ∨ finish s h ≤ addr → r.final mem addr=mem addr) ∧
      RAMBuckets.cost Report.probes r.all = 6*genuineCount s+3*dummyCount s+5*fields s+
        3*(owners s*2^b)+8*baseArcs s+12*actualCount s := by
  intro s l P tags lanes g₀ d₀ Y hg hp split ho hr hs hn hsplit fit zero
  have h₀ : targetsHead s h+baseArcs s=shiftsHead s h := rfl
  have h₁ : shiftsHead s h+baseArcs s=inverseBaseHead s h := rfl
  have h₂ : inverseBaseHead s h+baseArcs s=outHead s h := rfl
  have h₃ : outHead s h+actualCount s=inHead s h := rfl
  have h₄ : inHead s h+actualCount s=widthHead s h := rfl
  have h₅ : widthHead s h+actualCount s=finish s h := rfl
  have hpre : h.scratch ≤ rowsHead s h := by unfold rowsHead; omega
  have hrect : rowsHead s h+owners s*s.newDegree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
  have htargets : inverseHead s h+fields s=targetsHead s h := rfl
  have hstop : stopAddress s h=inverseBaseHead s h := rfl
  obtain ⟨slot, sn, sc, tab, forward, sf, costS⟩ := next_run X B ready sel h mem hdw hg hp ho hr hs hn (by change stopAddress s h < 2^w; omega) zero
  let m₁ := slot.final mem
  obtain ⟨nb,na⟩ := next_counts X B ready sel
  change Fintype.card Y.Base*2^b=baseArcs s at nb
  change Fintype.card Y.Base*2^g*2^b=actualCount s at na
  have hlw : 2^g < 2^w := hg.laneCount ▸ (g₀ 0).isLt
  obtain ⟨mate,mn,mc,mates,mf,costM⟩ := writeMates Y s h m₁ forward nb na rfl rfl hdw hlw fit
  let m₂ := mate.final m₁
  have split' := SlotWidthScan.SplitRows.congr_below P s.subdivisions X.baseIndex tags lanes (m' := m₂)
    split hsplit (fun addr haddr ↦ (mf addr (Or.inl (by omega))).trans (sf addr (Or.inl haddr)))
  have oldRows (e) := tab.bySlot e
  obtain ⟨ws,wn,wc,widths,wf,costW⟩ := width_run X B ready sel h splitHead m₂ hp.twoFits hdw hlw
    (hg.subdivCount ▸ (g₀ 1).isLt) (hg.baseCount ▸ (g₀ 2).isLt) hsplit fit split' (fun e ↦ by
      let D := slotDirectory P s.subdivisions X.baseIndex tags lanes l (pad := pad s)
      have hD (v) : Fintype.card {x // D.owner x=v} = s.newDegree :=
        (slotDirectory_degree P s.subdivisions X.baseIndex tags lanes (two_le_packingColors a) l v).trans (Nat.add_sub_of_le ready.degree_budget)
      have he : (sortedFields D s.newDegree hD e).val < owners s*s.newDegree := (sortedFields D s.newDegree hD e).isLt
      exact (mf (rowsHead s h+(sortedFields D s.newDegree hD e).val) (Or.inl (by omega))).trans (oldRows e))
  let r : Passes w := ⟨slot,mate,ws⟩
  change ∀ addr, addr < widthHead s h ∨ finish s h ≤ addr → r.final mem addr=m₂ addr at wf
  have done : Stored s h Y (r.final mem) := by
    constructor
    · intro e; have he := (IncidenceDirectory.baseOrder Y e).isLt
      exact (wf _ (Or.inl (by omega))).trans (mates.forward.mate e)
    · intro e; have he := (IncidenceDirectory.baseOrder Y e).isLt
      exact (wf _ (Or.inl (by omega))).trans (mates.baseIn e)
    · intro e; have he := (IncidenceDirectory.baseOrder Y e).isLt
      exact (wf _ (Or.inl (by omega))).trans (mates.forward.displacement e)
    · intro e; have he := (IncidenceDirectory.actualOrder Y e).isLt
      exact (wf _ (Or.inl (by omega))).trans (mates.actualOut e)
    · intro e; have he := (IncidenceDirectory.actualOrder Y e).isLt
      exact (wf _ (Or.inl (by omega))).trans (mates.actualIn e)
    · exact widths
  refine ⟨r,⟨sn,mn,wn⟩,⟨sc,mc,wc⟩,done.represents nb na fit,?_,?_⟩
  · intro addr ha
    have hsf : addr < h.scratch ∨ stopAddress s h ≤ addr := by omega
    exact (wf addr (by omega)).trans ((mf addr (by omega)).trans (sf addr hsf))
  · change RAMBuckets.cost Report.probes ((slot.all++mate.all)++ws) = _
    change RAMBuckets.cost Report.probes slot.all = 6*genuineCount s+3*dummyCount s+5*fields s+3*(owners s*2^b)+5*baseArcs s at costS
    change RAMBuckets.cost Report.probes ws = 4*actualCount s at costW
    rw [RAMBuckets.cost_append,RAMBuckets.cost_append,costS,costM,costW]; ring

end CompressorRecords.ShrinkSlots.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete shrinking slot and incidence construction from the selected rows

The demand-role scan supplies the CD indicator and three packed role sites
on each old arc. The term/slice scan supplies each genuine subdivision width.
Beginning with those rows, native preparation, ordering, inversion and width
scans construct all six incidence columns for the very next compressor state.
The scratch and output counters may initially contain arbitrary words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {a b g w : ℕ} {δ factor : ℝ} {k : Type*} [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

private noncomputable local instance instDecidableEqBase_r805f9f_1 : DecidableEq X.Base := Classical.decEq _
/-- Convert the simultaneous natural-number width readback of the selected
slice sweep to the word representation used by the ordered incidence passes. -/
theorem splitRows_of_values (subdiv : Fin 4 → ℕ) (base : ℕ) (mem : Memory w)
    (width : X.packingData.Motif → Fin 4 → ℕ)
    (values : ∀ m t (j : Fin (subdiv t)),
      (mem (base + (((oldArcIndex X.packingData X.baseIndex (bitWordFinEquiv (packingTagBits (2^a)))
        (bitWordFinEquiv g) m.val).val * 4 + t.val) * (∑ e, subdiv e) + j.val))).val =
        splitWidth (width m t) (subdiv t) j) :
    SlotWidthScan.SplitRows X.packingData subdiv X.baseIndex (bitWordFinEquiv (packingTagBits (2^a)))
      (bitWordFinEquiv g) width base mem := by
  intro i
  apply Fin.ext
  rw [Fin.val_ofNat, ← values i.2.1 i.1 i.2.2, Nat.mod_eq_of_lt (mem _).isLt]

/-- Construct the complete shared incidence directory in arbitrary initial
scratch memory. Source word bounds are the live radices of the level.
The frame covers every earlier input and every later reserved address. -/
theorem build (h : Heads) (splitHead : ℕ) (mem : Memory w) :
    let s := levelShape (b := b) X
    let layout := selectedLayout X B sel
    let tags := bitWordFinEquiv (packingTagBits (2^a))
    let lanes := bitWordFinEquiv g
    let splits := SlotWidthScan.SplitRows X.packingData s.subdivisions X.baseIndex tags lanes (branchWidth X B sel) splitHead
    DemandRAM.RoleColumns X layout h.oldArc mem → splits mem →
    h.oldArc+4*DemandRAM.absoluteCount X ≤ h.role →
    splitHead+(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes)*4*(∑ t,s.subdivisions t) ≤ h.role →
    h.role+8 ≤ h.nextSite → h.nextSite+sites s ≤ h.subdivisions → h.subdivisions+4 ≤ h.scratch →
    finish s h < 2^w → s.lanes < 2^w → s.tags < 2^w → (∑t,s.subdivisions t)<2^w → s.newDegree<2^w →
    ∃ r : Construction w, r.Native s h splitHead layout mem ∧ r.Cursors s ∧
      (directory s h w).Represents (X.shrinkNext B ready sel) (r.final mem) ∧
      DemandRAM.RoleColumns X layout h.oldArc (r.final mem) ∧ splits (r.final mem) ∧
      (∀ addr, addr < h.role ∨ finish s h ≤ addr → r.final mem addr=mem addr) ∧
      RAMBuckets.cost Report.probes r.all = (24+2*sites s+2*(owners s+fields s))+
        (6*genuineCount s+3*dummyCount s+5*fields s+3*(owners s*2^b)+8*baseArcs s+12*actualCount s) := by
  intro s layout tags lanes splits roles split oldRoom splitRoom roleRoom nextRoom subRoom fit lw tw sw dw
  have hr : h.scratch ≤ rowsHead s h := by unfold rowsHead; omega
  have hs : rowsHead s h ≤ finish s h := by
    calc
      _ ≤ inverseHead s h := Nat.le_add_right _ _
      _ ≤ targetsHead s h := Nat.le_add_right _ _
      _ ≤ shiftsHead s h := Nat.le_add_right _ _
      _ ≤ inverseBaseHead s h := Nat.le_add_right _ _
      _ ≤ outHead s h := Nat.le_add_right _ _
      _ ≤ inHead s h := Nat.le_add_right _ _
      _ ≤ widthHead s h := Nat.le_add_right _ _
      _ ≤ finish s h := Nat.le_add_right _ _
  obtain ⟨prep,hp,cursor,gTable,dTable,zero,fp,prepCost⟩ := Preparation.run (b := b) X h layout mem roles
    oldRoom roleRoom nextRoom subRoom (hs.trans_lt fit) lw tw sw dw
  let mp := prep.final mem
  have split' : splits mp := SlotWidthScan.SplitRows.congr_below _ _ _ _ _ split splitRoom (fun addr ha ↦ fp addr (Or.inl ha))
  have oldRoom' : h.oldArc+4*(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes) ≤ h.scratch := by
    change h.oldArc+4*DemandRAM.absoluteCount X ≤ h.scratch; omega
  obtain ⟨result,native,cursors,rep,fr,cost⟩ := from_prepared X B ready sel h splitHead mp dw gTable dTable
    split' oldRoom' (by omega) subRoom (nextRoom.trans (by omega)) (splitRoom.trans (by omega)) fit zero
  let r : Construction w := ⟨prep,result⟩
  have frame (addr : ℕ) (ha : addr < h.role ∨ finish s h ≤ addr) : r.final mem addr=mem addr :=
    (fr addr (by change addr<h.scratch ∨ finish s h≤addr; omega)).trans
      (fp addr (by change addr<h.role ∨ rowsHead s h ≤ addr; omega))
  obtain ⟨oldCols,oldWidths⟩ := Preparation.preserve_rows (b := b) X h layout splitHead (branchWidth X B sel)
    mem (r.final mem) oldRoom splitRoom (fun addr ha ↦ frame addr (Or.inl ha)) roles split
  refine ⟨r,⟨hp,native⟩,⟨cursor,cursors⟩,rep,oldCols,oldWidths,frame,?_⟩
  exact (RAMBuckets.cost_append Report.probes prep.all result.all).trans (congrArg₂ (·+·) prepCost cost)

end CompressorRecords.ShrinkSlots.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocation of a selected shrinking pass

Place the surviving width rectangle beyond the current role table, term
rows and retained directories. Dense interval records follow that rectangle.
The slot constructor then uses fresh consecutive heads for roles, cyclic
successors, subdivision counts and the ordered-slot workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion SlotLevel ShrinkSlots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkSliceSweep

variable {a b g w : ℕ} (X : State a (packingLaneBits a g))

variable {k : Type*} [_root_.Field k] {factor δ : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (sel : X.ShrinkSelection F) (term : Word w) (stride role retained : ℕ)

theorem role_room : role + 4*absoluteCount X ≤ widthBase X term.val stride role retained :=
  (le_max_left ..).trans (le_max_right ..)

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkOutputBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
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
local notation "sh" => levelShape (b := b) X
local notation "T" => splitBank (b := b) X F sel term stride role retained
local notation "h" => slotHeads (b := b) X term.val stride role retained
local notation "cutoff" => widthBase X term.val stride role retained
local notation "side" => selectedLayout X F sel
local notation "sizeAt" => selected X.packingData X.shrinkNumber sitesOrd T F X.packingWidth sel

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.instDecidableEqBase_p0
private theorem roles_frame (mem out : Memory w) (roles : DemandRAM.RoleColumns X side role mem)
    (eqn : ∀ x < cutoff, out x = mem x) : DemandRAM.RoleColumns X side role out := by
  have bound (arc) (j : ℕ) (hj : j < 4) : role + 4*(DemandRAM.absoluteIndex X arc).val+j < cutoff := by
    have hi := (DemandRAM.absoluteIndex X arc).isLt
    have stopRole := role_room X term stride role retained
    change (DemandRAM.absoluteIndex X arc).val < absoluteCount X at hi
    omega
  constructor
  · intro arc; rw [eqn _ (bound arc 3 (by decide))]; exact roles.cd arc
  · intro arc r; rw [eqn _ (bound arc.val (roleOffset r) (by cases r <;> decide))]; exact roles.packed arc r

set_option maxHeartbeats 1600000 in
/-- The surviving sweep's absolute width rows are the input of the native
slot passes. Their interval records and the earlier directories survive. -/
theorem finish_after_sweep_at_oai (slotStart : ℕ) (gap : (h).role ≤ slotStart)
    (endFit : finish sh (heads sh role slotStart) < 2^w) (wide : 10 ≤ stride) (hw : FitsWords (b := b) X F term stride role retained)
    (mem out : Memory w) (roles : DemandRAM.RoleColumns X side role mem)
    (images : ∀ i, Image ((T).row i) (sizeAt i) out)
    (values : ∀ (m : X.packingData.Motif) (t : Fin 4) (j : Fin ((T).subdiv t)),
      (out ((T).widthBase+((oldArcIndex X.packingData X.baseIndex (bitWordFinEquiv (Shrink.J a))
        (bitWordFinEquiv g) m.val).val*4+t.val)*(T).stride+j.val)).val =
          splitWidth (X.packingData.termWidths F X.shrinkNumber X.packingWidth sel m (T).layout t) ((T).subdiv t) j)
    (oldFrame : ∀ x, x < cutoff ∨ (T).last ≤ x → out x = mem x) :
    ∃ r, Constructed X F ready sel term stride role retained mem out r slotStart := by
  let fit := fits X F sel term stride role retained ready wide hw.room
  have sr := Build.splitRows_of_values X (sh).subdivisions cutoff out (branchWidth X F sel) (fun m t j => by
    have hl : (T).layout = side := rfl
    have hv := values m t j
    rw [hl] at hv
    rw [← Nat.add_assoc]
    exact hv)
  have kept := roles_frame X F sel term stride role retained mem out roles (fun x hx => oldFrame x (.inl hx))
  have roleRoom : role+4*absoluteCount X ≤ (h).role :=
    (role_room X term stride role retained).trans (width_le_slots X term stride role retained)
  have splitRoom : cutoff+(oldBaseArcCount (sh).bases (sh).tags (sh).oldDegree (sh).colors*(sh).lanes)*4*
      (∑ t,(sh).subdivisions t) ≤ (h).role := Nat.le_add_right ..
  obtain ⟨r,native,cursors,inc,ro,sp,slotFrame,slotCost⟩ :=
    Build.build X F ready sel (heads sh role slotStart) cutoff out kept sr (roleRoom.trans gap) (splitRoom.trans gap)
      le_rfl le_rfl le_rfl endFit
      hw.lanes hw.tags hw.profile hw.degree
  refine ⟨r,⟨kept,native,cursors,inc,ro,sp,?_,?_,slotCost⟩⟩
  · intro i
    apply (images i).keep
    intro x hx
    exact slotFrame x (.inl (lt_of_not_ge fun he => hx ((T).rowOutside fit i x (.inr (gap.trans he)))))
  · intro x hx
    have hle := width_le_slots (b := b) X term stride role retained
    have he : (h).role ≤ finish sh (heads sh role slotStart) := gap.trans (by
      dsimp [finish, widthHead, inHead, outHead, inverseBaseHead, stopAddress, shiftsHead, targetsHead, inverseHead, rowsHead, heads]
      omega)
    exact (slotFrame x (hx.imp (fun p => p.trans_le (hle.trans gap)) id)).trans
      (oldFrame x (hx.imp id (fun p => he.trans p)))

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.finish_after_sweep_at_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.finish_after_sweep_at_oai.{u_1}
