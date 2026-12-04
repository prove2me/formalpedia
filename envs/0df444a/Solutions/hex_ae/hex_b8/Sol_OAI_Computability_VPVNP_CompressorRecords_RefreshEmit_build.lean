-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.build
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:49:42.727949+00:00
-- url     : https://prove2.me/submissions/5d45cd27-5e10-45eb-99cf-0ad3da46fce3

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
import Mathlib.Data.Nat.Choose.Bounds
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
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016
import Definitions.hex_4a.hex_0e.Def_OAIQ684E036
import Theorems.hex_f6.hex_f3.Thm_OAI_Computability_VPVNP_CompressorRecords_RefreshBefore_run
import Theorems.hex_5e.hex_ba.Thm_OAI_Computability_VPVNP_CompressorRecords_RefreshCore_build_split
import Theorems.hex_9a.hex_24.Thm_OAI_Computability_VPVNP_CompressorRecords_RefreshEmit_after_core
import Theorems.hex_00.hex_11.Thm_OAI_Computability_VPVNP_CompressorRecords_SourceOnline_Group_append

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem storeCode_length (fs : List (Fin r)) :
    (fs.flatMap (storeCode (k := k))).length = 2*fs.length := by
  induction fs with
  | nil => rfl
  | cons x xs ih => simp [storeCode, ih, Nat.mul_succ]

theorem code_length (R : Recipe r k g) : R.code.length = R.lines.length + 2*(g+3)+4 := by
  simp only [Recipe.code, List.length_append, List.length_map, storeCode_length, fields_length,
    List.length_cons, List.length_nil]
  omega

end CompressorRecords.RowRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalStageSize
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor storage along the compression schedule

The descriptor arena begins with the cursor input sites, followed by one row
for every output site of every selected elementary pass. The selected pass
origins identify those counts with the actual shrink and refresh outputs.
Neither pass increases the number of sites.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open NetworkKernel LocalHistory Compression CompressorRecords

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (castOrders)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

variable {k : Type*} [Field k] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → A) (hf : B.IsSolution f)

theorem levelLayer_count (v : SelectedLevel B f hf) :
    (levelLayer B f hf v).count = v.outputSites := by
  change ((v.pass.output_eq v.term).symm ▸ siteOrder (v.pass.next v.term) :
    Order (v.pass.step.term v.term).output.Site).length = v.outputSites
  have h {N M : Network} (e : N = M) (s : Order M.Site) :
      (e.symm ▸ s : Order N.Site).length = s.length := by cases e; rfl
  rw [h (v.pass.output_eq v.term)]
  change (siteOrder (v.pass.next v.term)).length = Fintype.card (v.pass.next v.term).network.Site
  simpa only [Fintype.card_fin] using Fintype.card_congr (siteOrder (v.pass.next v.term)).entries

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

private theorem span (L : Layout) (i : ℕ) :
    levelStart L i + L.shape.scalarFields ≤ levelStart L (i+1) := by
  change levelsBase L + i*levelWords L + L.shape.scalarFields ≤ levelsBase L + (i+1)*levelWords L
  have h : L.shape.scalarFields ≤ levelWords L := by unfold levelWords levelHeaderWords; omega
  rw [Nat.succ_mul]; omega

private theorem fit_fields (L : Layout) (i : Fin L.levels) (fit : endAddress L < 2^w) :
    levelStart L i + L.shape.scalarFields < 2^w := (span L i).trans_lt (level_room L fit i)

private theorem address_val (L : Layout) (i n : ℕ) (h : levelStart L i+n < 2^w) :
    (header w L i+(n : Word w)).val = levelStart L i+n := by
  change (((levelStart L i : ℕ) : Word w)+(n : Word w)).val = _
  rw [← Nat.cast_add, Fin.val_natCast,Nat.mod_eq_of_lt h]

private theorem keep_counts {base : Word w} {m out : Memory w} {V D lanes : ℕ}
    (h : DescriptorHeads.CountsAt base m V D lanes)
    (keep : ∀ i : Fin 3, out (base+(i.val : Word w)).val = m (base+(i.val : Word w)).val) :
    DescriptorHeads.CountsAt base out V D lanes := by
  have h₀ : out base.val = m base.val := by simpa using keep 0
  have h₁ : out (base+1).val = m (base+1).val := by simpa using keep 1
  have h₂ : out (base+2).val = m (base+2).val := by simpa using keep 2
  exact ⟨h₀.trans h.vertices,h₁.trans h.degree,h₂.trans h.replicas⟩

private theorem keep_present {p : Scalars.Pass a b} {V l : ℕ} {base : Word w} {m out : Memory w}
    (input : Scalars.Present p V l base m)
    (keep : ∀ j : Fin 6, out (base+(j.val : Word w)).val = m (base+(j.val : Word w)).val) :
    Scalars.Present p V l base out := by
  intro j
  change (out (base+(j.val : Word w)).val).val = _
  rw [keep]
  exact input j

variable (v : SelectedLevel B f hf)

/-- All completed earlier levels and the schedule directory keep their exact
word values throughout this three-visit substep. -/
theorem Substep.before {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    {m : Memory w} (run : Substep v L i j six m) (next : i.val+1 = j.val) (x : ℕ)
    (hx : x < levelStart L i) : finalMemory v L i j m x = m x := by
  have le := levelStart_mono L (show i.val ≤ j.val by omega)
  exact run.outside x (.inl hx) (.inl (by omega)) (.inl (by omega))

/-- Immutable scalar cells beyond the six mutable fields survive all three
visits. These include the saved parameter bank and the arena-base word. -/
theorem Substep.firstScalarTail {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    {m : Memory w} (run : Substep v L i j six m) (next : i.val+1 = j.val) (x : ℕ)
    (lo : 6 ≤ x) (hi : x < L.shape.scalarFields) :
    finalMemory v L i j m (levelStart L 0+x) = m (levelStart L 0+x) := by
  have sep : levelStart L 0+L.shape.scalarFields ≤ levelStart L 1 := span L 0
  have nj := levelStart_mono L (show 1 ≤ j.val by omega)
  apply run.outside
  · by_cases eqn : i.val = 0
    · exact .inr (by rw [eqn]; omega)
    · have oi := levelStart_mono L (show 1 ≤ i.val by omega)
      exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)

/-- The original eight cursor parameters stay available at the first header
even when the current substep relabels level zero itself. -/
theorem Substep.cursorFrame {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    {m : Memory w} (run : Substep v L i j six m) (next : i.val+1 = j.val)
    (fourteen : 14 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w) :
    (Frame.data (header w L 0+6) (finalMemory v L i j m) : Fin 8 → Word w) =
      Frame.data (header w L 0+6) m := by
  funext t
  let z : Fin L.levels := ⟨0,by have := i.isLt; omega⟩
  have hroom : levelStart L 0+L.shape.scalarFields < 2^w := fit_fields L z fit
  have addr : (header w L 0+6+(t.val : Word w)).val = levelStart L 0+(6+t.val) := by
    rw [show header w L 0+6+(t.val : Word w) = header w L 0+((6+t.val : ℕ) : Word w) by
      simp [add_assoc]]
    exact address_val L 0 _ (by have := t.isLt; omega)
  change finalMemory v L i j m (header w L 0+6+(t.val : Word w)).val = _
  change _ = m (header w L 0+6+(t.val : Word w)).val
  rw [addr]
  exact run.firstScalarTail v next (6+t.val) (by omega) (by have := t.isLt; omega)

theorem reports_after (L : Layout) (i j : ℕ) (m : Memory w) :
    after m (eventLog (reports v L i j m)) = finalMemory v L i j m := by
  simp [reports,eventLog,after,List.foldl_append,finalMemory,outputMemory,inputMemory]

end CompressorRecords.BlockHeaderRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadata
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (storeLog)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (eval_cost)

open PairSimulation.TraversalRoles PairSimulation.TraversalRows

/-- The prefix word advanced by the metadata worker is precisely the
ordinary DFS address of the next layer in the selected traversal. -/
theorem next_layerBase (cap start : ℕ) (layers : List TaggedLayer) (i : Fin layers.length) :
    ((layerBase cap start layers i.val : ℕ) : Word w) +
        ((cap+2 : ℕ) : Word w)*(layers[i].layer.count : Word w) =
      ((layerBase cap start layers (i.val+1) : ℕ) : Word w) := by
  have h : layerBase cap start layers (i.val+1) = layerBase cap start layers i.val +
      (cap+2)*layers[i].layer.count := by
    simp only [layerBase,words,List.take_succ_eq_append_getElem i.isLt,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.mul_add,Nat.add_assoc]
    rfl
  simp only [h,Nat.cast_add,Nat.cast_mul]

theorem producingRole_code {k : Type*} [_root_.Field k] {S : Compression.BlockSchedule k} {B : S.Templates}
    {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
    (v : SelectedLevel B f hf) : (producingRole v.origin).code = (tagLevel B f hf v).code := by
  obtain ⟨a,l,b,g,X,p,o,z,bits⟩ := v
  cases o <;> rfl

end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshBlockPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree-refresh phase list of a fixed compressor block

All phases share the same runtime input and allocation formulas. The
finite graph fixes each ROM pair and each local expander slot in the
program text. Six final scans copy the verified output columns to the
published incidence heads for the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshBlockPlan

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open PhaseRecipe BlockPlanner DescriptorSpace LevelFields
open PortRefresh LevelRecipe

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem visits_length (F : DescriptorSpace.Shape) (step : ℕ) (arena : Fin F.tables) :
    (visits B F step arena).length = 12+(shape B).ties+(shape B).ports*(shape B).dH+(shape
      B).degree := by
  simp [visits,LevelRecipe.order]; omega

end CompressorRecords.RefreshBlockPlan

end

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
-- module Solutions.OAIQ684.VPVNP_CompressorBlockCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Capacity of the concrete online program

The dimensions used by the static phase compiler cover all of the selected
substeps. The exact chronological directory and its six tables fit within
the polynomial word bound and within the square pair workspace. Both length
thresholds are independent of the coefficient specialization and branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockProgram

open BurstRAM Compression DescriptorSpace CursorBounds CursorNetwork Filter

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem refresh_length :
    let s := RefreshBlockPlan.shape B
    (refresh B).length = 24 + s.ties + s.ports*s.dH + s.degree := by
  intro s
  unfold refresh
  simp only [List.length_append, BlockHeaderPlan.substep_length, List.length_cons, List.length_nil,
    termPointers_length, BlockMetadata.visits]
  rw [RefreshBlockPlan.visits_length B (geometry B) S.steps (0 : Fin 6)]
  dsimp only [s]
  omega

end CompressorRecords.BlockProgram

end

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDeterminism
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniqueness of a native degree-refresh execution

The initial memory and the selected branch tapes determine all reports. The two
ordered scans run a deterministic table at each tie or slot and thread its memory
into the next table. Thus splitting a full execution into native phases does not
introduce additional computational paths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry NewSlots

variable {bits a a₀ g dH t n : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}

/-- A fixed sequence of demand scans has one report list. -/
theorem DemandScan.Runs.deterministic {p : Fin t → DemandScan.Params bits} {order : List (Fin t)}
    {m : Memory bits} {rs ss : List (Report bits)}
    (left : DemandScan.Runs p n order m rs) (right : DemandScan.Runs p n order m ss) : rs = ss := by
  induction left generalizing ss with
  | nil => cases right; rfl
  | cons j head tail ih =>
    cases right with
    | cons _ head' tail' =>
      obtain rfl := Option.some.inj (head.symm.trans head')
      exact congrArg (_ ++ ·) (ih tail')

variable {X : State a (a+g)} {E : RegularArcGraph (Fin (2^a)) dH} {hdH : 0 < dH}
  {conn : (arcSupportGraph E.multiplicity).Connected}
  {F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K'}
  {hD : 1 < 2^a} {hd : dH+1 ≤ 2^a₀} {choice : DyadicRefreshChoice X E hdH conn F}
  {q : Fin 8 → W bits} {ties : Fin t ≃ Tie (2^a)} {I : AllSlots.Tables bits}
  {T : IncidenceDirectory bits} {termBase out lanes : W bits} {start stride cap : ℕ} {m : Memory bits}
  {rs ss : List (Report bits)}

local notation "S" => Fintype.card X.Base * 2^a * 2^g * 2^a

/-- The gather, directory, external segment and demand tables determine both the
reports and the final memory of the preparation phase. -/
theorem PrepareRun.deterministic {fit : S ≤ 2^bits} {u v : Memory bits}
    (left : PrepareRun X T q out ties lanes fit m u rs)
    (right : PrepareRun X T q out ties lanes fit m v ss) : rs = ss ∧ u = v := by
  obtain ⟨rg,rd,re,ds,⟨hg,hd',he,_⟩,run,rfl,rfl⟩ := left
  obtain ⟨rg',rd',re',ds',⟨hg',hd'',he',_⟩,run',rfl,rfl⟩ := right
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  obtain rfl := Option.some.inj (hd'.symm.trans hd'')
  obtain rfl := Option.some.inj (he.symm.trans he')
  obtain rfl := DemandScan.Runs.deterministic run run'
  exact ⟨rfl,rfl⟩

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshTraversalHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The scalar relabel and successor publisher retain the old pointers and produce
the new incidence/table heads in the same memory. -/
theorem headBanks_of_substep {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    {rows : ℕ} {m : Memory w} (run : BlockHeaderRun.Substep v L i j six m)
    (order : i.val < j.val) (old : HeadBank L i rows m) :
    HeadBank L i rows (BlockHeaderRun.finalMemory v L i j m) ∧
      HeadBank L j v.outputSlots (BlockHeaderRun.finalMemory v L i j m) := by
  refine ⟨old.keep_pointers ?_, ⟨run.heads.incidence, run.heads.tables⟩⟩
  have span := header_before (L := L) order
  intro n lower upper
  apply run.outside
  all_goals omega

end CompressorRecords.PortRefresh.TraversalHeaders

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCurrentGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The current graph at a selected compression boundary

A boundary carries the actual terminal scalars and the packed incidence
columns of its current state. The initial position count is retained at
level zero. Publishing the next header preserves the current graph's old
incidence columns, even at the first shrinking substep.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CurrentGraph

open BurstRAM Compression DescriptorSpace BlockHeaderRun PortRefresh.TraversalHeaders SourceTransport
open scoped Fin.CommRing

variable {w a g : ℕ}

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (keep_counts)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (keep_present)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (address_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace (incidence_end_le)

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {f : B.Entry → R} {hf : B.IsSolution f}

private theorem cell_val (L : Layout) {i j : ℕ} (h : levelStart L i+j < 2^w) :
    (header w L i + (j : Word w)).val=levelStart L i+j := by
  change (((levelStart L i : ℕ) : Word w)+(j : Word w)).val = _
  rw [← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt h]

theorem Startup.keep {L : Layout} {n : ℕ} {m out : Memory w} (s : Startup L n m)
    (room : levelStart L 0+2 < 2^w)
    (keep : ∀ x, startupCell L x → out x=m x) : Startup L n out := by
  obtain ⟨V,D,lanes,old,number⟩ := s.counts
  refine ⟨⟨V,D,lanes,keep_counts old ?_,number⟩,
    (congrArg Fin.val (keep _ ⟨14,by decide,rfl⟩)).trans s.arena,(congrArg Fin.val (keep _ ⟨28,by decide,rfl⟩)).trans s.levels,
    (congrArg Fin.val (keep _ ⟨29,by decide,rfl⟩)).trans s.length⟩
  intro j
  rw [cell_val L (by have := j.isLt; omega)]
  apply keep _ ⟨j.val,?_,rfl⟩
  fin_cases j <;> decide

private theorem graph_keep {L : Layout} (i : Fin L.levels) {X : State a g} {m out : Memory w}
    (scalars : Scalars.Present (.terminal a) (Fintype.card X.Base) g (header w L i) m)
    (heads : HeadBank L i (IncidenceDirectory.slotCount X) m)
    (six : 6 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w)
    (keep : ∀ x, graphCell L i x → out x=m x) :
    Scalars.Present (.terminal a) (Fintype.card X.Base) g (header w L i) out ∧
      HeadBank L i (IncidenceDirectory.slotCount X) out := by
  have room := level_room L fit i
  have span : levelStart L i+6 ≤ levelStart L (i.val+1) := by
    simp only [levelStart,Nat.succ_mul,levelWords,levelHeaderWords]; omega
  refine ⟨keep_present scalars (fun j => ?_),⟨fun c => ?_,fun c => ?_⟩⟩
  · rw [cell_val L (by have := j.isLt; omega)]
    exact keep _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩)
  · apply (keep _ (.inr ⟨Nat.le_add_right ..,?_⟩)).trans (heads.incidence c)
    unfold incidenceStart levelHeaderWords
    have := c.isLt; omega
  · apply (keep _ (.inr ⟨?_,?_⟩)).trans (heads.tables c)
    · unfold tableHead; omega
    · unfold tableHead incidenceStart levelHeaderWords
      have := c.isLt; omega

/-- Replaying the post-header kernels may install the next graph's incidence
columns and traversal metadata. Only its scalar words, pointers and six
startup words are needed to reconstruct the full current boundary. -/
theorem Current.successor {L : Layout} {n : ℕ} (v : SelectedLevel B f hf) (old new : Fin L.levels)
    {m out : Memory w} (cur : Current L old v.input n m) (next : old.val+1=new.val)
    (fields : 30 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w)
    (sub : Substep v L old new (by omega) m)
    (rep : (packedIncidence L w new (IncidenceDirectory.slotCount (v.pass.next v.term))).Represents (v.pass.next v.term) out)
    (frame : ∀ x, graphCell L new x ∨ startupCell L x → out x=finalMemory v L old new m x) :
    Current L new (v.pass.next v.term) n out := by
  have bank := (headBanks_of_substep sub (by omega) cur.heads).2
  have slots : v.outputSlots=IncidenceDirectory.slotCount (v.pass.next v.term) := by
    rw [SelectedLevel.outputSlots,SelectedLevel.outputSites,State.positions,Fintype.card_prod,
      Fintype.card_congr (bitWordFinEquiv _),Fintype.card_fin]
  obtain ⟨term,heads⟩ := graph_keep new sub.output (slots ▸ bank) (by omega) fit (fun x h => frame x (.inl h))
  obtain ⟨V,D,lanes,cnt,hpos⟩ := cur.startup.counts
  have afterStartup : Startup L n (finalMemory v L old new m) :=
    ⟨⟨V,D,lanes,keep_counts cnt sub.firstCounts,hpos⟩,
      (congrArg Fin.val (sub.firstScalarTail v next 14 (by decide) (by omega))).trans cur.startup.arena,
      (congrArg Fin.val (sub.firstScalarTail v next 28 (by decide) (by omega))).trans cur.startup.levels,
      (congrArg Fin.val (sub.firstScalarTail v next 29 (by decide) (by omega))).trans cur.startup.length⟩
  have hspan : levelStart L 0+2 ≤ levelStart L 1 := by
    simp only [levelStart,Nat.zero_mul,Nat.add_zero,Nat.one_mul,levelWords,levelHeaderWords]; omega
  have hi : 1 ≤ L.levels := by have := old.isLt; omega
  exact ⟨term,heads,rep,afterStartup.keep (hspan.trans_lt ((levelStart_mono L hi).trans_lt fit)) (fun x h => frame x (.inr h))⟩

end CompressorRecords.CurrentGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCurrentGraphFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the original cursor frame at all selected boundaries -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CurrentGraph

open BurstRAM Compression DescriptorSpace BlockHeaderRun SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {L : Layout} {m out : Memory w}

theorem frame_keep (room : levelStart L 0+13 < 2^w) (same : ∀ x, frameCell L x → out x=m x) :
    (Frame.data (header w L 0+6) out : Fin 8 → Word w)=Frame.data (header w L 0+6) m := by
  funext j
  change out (header w L 0+6+(j.val : Word w)).val = m (header w L 0+6+(j.val : Word w)).val
  apply same
  have addr : (header w L 0+6+(j.val : Word w)).val=levelStart L 0+(6+j.val) := by
    rw [show header w L 0+6+(j.val : Word w)=((levelStart L 0+(6+j.val) : ℕ) : Word w) by
      simp [header,add_assoc]]
    exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
  rw [addr]
  unfold frameCell
  have := j.isLt; omega

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {f : B.Entry → R} {hf : B.IsSolution f}

theorem frame_publish (v : SelectedLevel B f hf) {old new : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    (run : Substep v L old new six m) (next : old.val+1=new.val)
    (fields : 14 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w) :
    (Frame.data (header w L 0+6) (finalMemory v L old new m) : Fin 8 → Word w)=Frame.data (header w L 0+6) m :=
  run.cursorFrame v next fields fit

end CompressorRecords.CurrentGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedDirectoryHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placement directories in the final memory of a selected branch

A pass publishes its preimage arrays and input-header fields in its own
level and advances the successor's DFS base and role. Replaying subsequent
passes preserves the completed levels, including the occurrence-specific
directory of each selected term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedDirectoryHistory

open BurstRAM Compression DescriptorSpace PairSimulation.LocalHistory
open PairSimulation.TraversalRows PairSimulation.TraversalRoles
open scoped Fin.CommRing

variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)

variable {B f hf} {L : Layout} {base : ℕ} {raw raw' : Memory w}

variable {initial : TaggedLayer} {past : List (SelectedLevel B f hf)} {v : SelectedLevel B f hf}

private theorem layers_append (v : SelectedLevel B f hf) :
    layers B f hf initial (past++[v]) = layers B f hf initial past ++ [⟨levelLayer B f hf v,tagLevel B f hf v⟩] := by
  simp [layers]

/-- Extend the selected history by its actual pass. The new level can also
write the scheduler and the successor state. The proof only uses equality
on strictly earlier levels and the two carried words of its input header. -/
theorem Prefix.append (h : Prefix B f hf initial L base past v.input raw)
    (p : Emission L past.length v raw raw') (wide : 28 ≤ levelWords L)
    (room : levelStart L (past.length+1) ≤ base)
    (agree : ∀ x, levelsBase L ≤ x → x < levelStart L past.length → raw' x = raw x) :
    Prefix B f hf initial L base (past++[v]) (v.pass.next v.term) raw' := by
  obtain ⟨⟨P⟩,count⟩ := h
  let ls := layers B f hf initial past
  let newTag : TaggedLayer := ⟨levelLayer B f hf v,tagLevel B f hf v⟩
  have length : ls.length = past.length+1 := by simp [ls,layers]
  have here (j o : ℕ) (hj : j < past.length) (ho : o < 28) :
      raw' (levelStart L j+o) = raw (levelStart L j+o) := by
    have next := levelStart_mono L (show j+1 ≤ past.length from hj)
    have span : levelStart L j+levelWords L = levelStart L (j+1) := by
      simp only [levelStart,Nat.succ_mul,Nat.add_assoc]
    exact agree _ (by unfold levelStart; omega) (by omega)
  have oldStored (j : Fin past.length) : Stored L base j.val past[j] raw' := by
    let d := (P.dirs j).transport (m' := raw') (by
      intro x hx
      have ⟨hc,hr,_⟩ := (P.dirs j).regions
      have lower := P.lower j
      have upper := (P.within j).trans (levelStart_mono L j.isLt)
      rcases hx with hx|hx|hx <;> exact (agree x (by omega) (by omega)).symm)
    obtain ⟨hn,hc,hr,hk⟩ := P.directory j
    exact ⟨d,P.within j,P.lower j,(here j.val 21 j.isLt (by decide)).trans (P.old j),
      (here j.val 22 j.isLt (by decide)).trans hn,(here j.val 24 j.isLt (by decide)).trans hc,
      (here j.val 25 j.isLt (by decide)).trans hr,(here j.val 26 j.isLt (by decide)).trans hk⟩
  let ds (j : Fin (past++[v]).length) : Stored L base j.val (past++[v])[j] raw' := by
    by_cases old : j.val < past.length
    · simp only [Fin.getElem_fin,List.getElem_append_left old]
      exact oldStored ⟨j.val,old⟩
    · have hi : j.val < past.length+1 := by simpa using j.isLt
      have eqn : j.val = past.length := by omega
      simp only [Fin.getElem_fin]
      rw [List.getElem_concat_length eqn j.isLt,eqn]
      exact ⟨{ p.dir with inputEnd := p.dir.inputEnd.trans room },p.dir.inputEnd,p.lower,p.old,p.directory⟩
  refine ⟨⟨⟨fun j => (ds j).dir,fun j => (ds j).within,fun j => (ds j).lower,?_,?_,
    fun j => (ds j).old,fun j => (ds j).directory⟩⟩,?_⟩
  · intro j hj
    have bound : j ≤ ls.length := by simpa only [length,List.length_append,List.length_singleton] using hj
    rw [layers_append]
    change _ = (layerBase B.recordLimit base (ls++[newTag]) j : Word w)
    rw [layerBase,List.take_append_of_le_length bound]
    change _ = (layerBase B.recordLimit base ls j : Word w)
    rcases lt_trichotomy j past.length with hj|rfl|hj
    · exact (here j 14 hj (by decide)).trans (P.current j hj.le)
    · exact p.keepBase.trans (P.current _ le_rfl)
    · have hj' : j = past.length+1 := by omega
      subst j
      let i : Fin ls.length := ⟨past.length,by omega⟩
      change ls[i].layer.count = v.input.positions at count
      exact p.nextBase.trans (by rw [P.current _ le_rfl,← count]; exact BlockMetadata.next_layerBase _ _ ls i)
  · intro j
    have jfit : j.val < (ls++[newTag]).length := by simpa only [layers_append] using j.isLt
    have index : (layers B f hf initial (past++[v]))[j] = (ls++[newTag])[j.val]'jfit :=
      by simp only [Fin.getElem_fin,layers_append]; rfl
    rw [index]
    by_cases old : j.val < ls.length
    · rw [List.getElem_append_left old]
      let i : Fin ls.length := ⟨j.val,old⟩
      rcases lt_or_eq_of_le (show j.val ≤ past.length by omega) with hj|hj
      · exact (here j.val 27 hj (by decide)).trans (P.role i)
      · exact (hj ▸ p.keepRole : raw' (levelStart L j.val+27) = raw (levelStart L j.val+27)).trans (P.role i)
    · have jle : j.val < ls.length+1 := by simpa using jfit
      have jeq : j.val = ls.length := by omega
      rw [List.getElem_concat_length jeq jfit,jeq,length,p.nextRole,BlockMetadata.producingRole_code]
  · simp only [currentCount,layers_append,List.length_append,List.length_singleton]
    rw [List.getElem_concat_length (by simp [layers])]
    exact levelLayer_count B f hf v

open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

end CompressorRecords.SelectedDirectoryHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCurrentResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The graph and selected directory history at a calendar boundary

At each selected pass, the resident memory contains both the earlier
placement directories and the six incidence columns of the current graph.
Publishing the pass adds its occurrence to the history and installs the next
graph. Agreement on the data region carries both records to the memory of
the scheduled online worker.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CurrentResident

open BurstRAM Compression DescriptorSpace PairSimulation.LocalHistory PairSimulation.TraversalRows
open PairSimulation.TraversalRoles BlockHeaderRun
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (fit_fields)

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) {w : ℕ}

variable {B f hf} {initial : TaggedLayer} {L : Layout} {base n a g : ℕ}
variable {initialFrame : Fin 8 → Word w} {past : List (SelectedLevel B f hf)}
variable {X : State a g} {m out : Memory w}

/-- Append one selected occurrence. Its output incidence data and its
history directory are read at the same post-memory. -/
theorem append {v : SelectedLevel B f hf}
    (h : resident B f hf initial L base n initialFrame past v.input m)
    (emission : SelectedDirectoryHistory.Emission L past.length v m out)
    (wide : 28 ≤ levelWords L) (room : levelStart L (past.length + 1) ≤ base)
    (previous : ∀ x, levelsBase L ≤ x → x < levelStart L past.length → out x = m x)
    (next : CurrentGraph.Current L (past.length + 1) (v.pass.next v.term) n out)
    (frame : Frame.data (header w L 0 + 6) out = initialFrame) :
    resident B f hf initial L base n initialFrame (past ++ [v]) (v.pass.next v.term) out := by
  exact ⟨h.1.append emission wide room previous,
    by simpa only [List.length_append, List.length_singleton] using next, frame⟩

/-- Recover the next resident graph from the concrete scalar substep, six
new incidence columns, the emitted traversal directory, and the physical
memory frame of this pass. -/
theorem append_substep {v : SelectedLevel B f hf} (old new : Fin L.levels)
    (oldAt : past.length = old.val) (newAt : old.val + 1 = new.val)
    (h : resident B f hf initial L (endAddress L) n initialFrame past v.input m)
    (fields : 30 ≤ L.shape.scalarFields) (fit : endAddress L < 2 ^ w)
    (sub : Substep v L old new (by omega) m)
    (emission : SelectedDirectoryHistory.Emission L past.length v m out)
    (columns : (packedIncidence L w new
      (IncidenceDirectory.slotCount (v.pass.next v.term))).Represents
      (v.pass.next v.term) out)
    (graph : ∀ x, CurrentGraph.graphCell L new x ∨ CurrentGraph.startupCell L x
      ∨ CurrentGraph.frameCell L x →
      out x = finalMemory v L old new m x)
    (previous : ∀ x, levelsBase L ≤ x → x < levelStart L past.length → out x = m x) :
    resident B f hf initial L (endAddress L) n initialFrame (past ++ [v])
      (v.pass.next v.term) out := by
  have current : CurrentGraph.Current L old v.input n m := by rw [← oldAt]; exact h.2.1
  have successor := current.successor v old new newAt fields fit sub columns
    (fun x hx => graph x (hx.imp_right Or.inl))
  have index : past.length + 1 = new.val := by omega
  have wide : 28 ≤ levelWords L := by unfold levelWords levelHeaderWords; omega
  have room := levelStart_mono L
    (show past.length + 1 ≤ L.levels from by rw [index]; exact new.isLt.le)
  have pos : 0 < L.levels := (Nat.zero_le _).trans_lt old.isLt
  have span := fit_fields L ⟨0, pos⟩ fit
  change levelStart L 0 + L.shape.scalarFields < 2 ^ w at span
  apply append h emission wide room previous (by rw [index]; exact successor)
  exact (CurrentGraph.frame_keep (by omega) (fun x hx => graph x (.inr (.inr hx)))).trans
    ((CurrentGraph.frame_publish v sub newAt (by omega) fit).trans h.2.2)

end CompressorRecords.CurrentResident

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedPayloadHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the data of each selected pass for native site reads

The completed pass owns all the tables of its input level. Its selected
output graph lives in the successor incidence bank. Later passes can
replace the successor scalars and scratch tables while preserving that
bank. Each stored occurrence keeps the memory image in which its physical
parser data was produced and an agreement on both regions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPayloadHistory

open BurstRAM Compression DescriptorSpace SourceTransport
variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)

private theorem array_mono (L : Layout) : Monotone (arrayBase L) := by
  intro i j h
  exact Nat.add_le_add_right (Nat.add_le_add_right (levelStart_mono L h) _) _

private theorem array_before (L : Layout) (i : ℕ) : arrayBase L i ≤ levelStart L (i+1) := by
  simp only [arrayBase,incidenceStart,levelStart,levelWords,Nat.succ_mul,Nat.add_assoc]
  omega

/-- Earlier payloads occupy addresses below the final state's first scratch
table, including the last producing pass's successor incidence. -/
theorem cells_interval {L : Layout} {i n x : ℕ} (hi : i < n) (hx : Cells L i x) :
    levelsBase L ≤ x ∧ x < arrayBase L n := by
  have low (j : ℕ) : levelsBase L ≤ levelStart L j := Nat.le_add_right ..
  have high : levelStart L n ≤ arrayBase L n := by unfold arrayBase incidenceStart; omega
  have edge := levelStart_mono L (show i+1 ≤ n from hi)
  rcases hx with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨(low i).trans a,b.trans_le (edge.trans high)⟩
  · exact ⟨(low _).trans ((Nat.le_add_right ..).trans a),b.trans_le (array_mono L hi)⟩

/-- At the very next pass only its input pointer and incidence bank can
overlap a previous payload. Every older successor already precedes it. -/
theorem cells_before_or_input {L : Layout} {i n x : ℕ} (hi : i < n) (hx : Cells L i x) :
    (levelsBase L ≤ x ∧ x < levelStart L n) ∨ GraphCells L n x := by
  have low := (cells_interval hi hx).1
  rcases hx with ⟨_,b⟩|h
  · exact Or.inl ⟨low,b.trans_le (levelStart_mono L hi)⟩
  · rcases eq_or_lt_of_le (show i+1 ≤ n from hi) with e|e
    · exact Or.inr (e ▸ h)
    · exact Or.inl ⟨low,h.2.trans_le ((array_before L _).trans (levelStart_mono L e))⟩

variable {B f hf} {L : Layout} {data : Data (w := w) B f hf} {past : List (SelectedLevel B f hf)}
variable {m m' : Memory w} {v : SelectedLevel B f hf}

/-- Capture the completed level and retain the selected parser data for
every older occurrence, including the immediately preceding output graph. -/
theorem Past.append (h : Past B f hf L data past m)
    (emitted : data past.length v m')
    (older : ∀ x, levelsBase L ≤ x → x < levelStart L past.length → m' x = m x)
    (input : Agree (GraphCells L past.length) m m') :
    Past B f hf L data (past++[v]) m' := by
  intro j
  by_cases old : j.val < past.length
  · obtain ⟨source,p,same⟩ := h ⟨j.val,old⟩
    simp only [Fin.getElem_fin,List.getElem_append_left old]
    refine ⟨source,p,fun x hx => (same x hx).trans ?_⟩
    rcases cells_before_or_input old hx with ⟨lo,hi⟩|live
    · exact (older x lo hi).symm
    · exact input x live
  · have bound : j.val < past.length+1 := by simpa using j.isLt
    have eqn : j.val = past.length := by omega
    simp only [Fin.getElem_fin]
    rw [List.getElem_concat_length eqn j.isLt,eqn]
    exact ⟨m',emitted,fun _ _ => rfl⟩

end CompressorRecords.SelectedPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDetailedResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected payloads at a compressor boundary

The current incidence graph and placement directories share their memory
with the parser data produced by earlier passes. Appending a selected pass
retains its post-memory as the new snapshot. For older snapshots, only the
completed levels and the current graph's pointer and incidence bank need
to agree with the previous boundary.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DetailedResident

open BurstRAM Compression DescriptorSpace PairSimulation.LocalHistory PairSimulation.TraversalRows
open PairSimulation.TraversalRoles
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) {w : ℕ}

variable {B f hf} {initial : TaggedLayer} {L : Layout} {base n a g : ℕ}
variable {initialFrame : Fin 8 → Word w} {data : SelectedPayloadHistory.Data (w := w) B f hf}
variable {past : List (SelectedLevel B f hf)} {X : State a g} {m out : Memory w}

/-- Both the newly published graph and its parser data are read from the
same post-memory. The predecessor frame keeps the last pass's output graph
as well as the full data of strictly earlier levels. -/
theorem append {v : SelectedLevel B f hf}
    (h : resident B f hf initial L base n initialFrame data past v.input m)
    (next : CurrentResident.resident B f hf initial L base n initialFrame
      (past ++ [v]) (v.pass.next v.term) out)
    (emitted : data past.length v out)
    (previous : ∀ x, levelsBase L ≤ x → x < levelStart L past.length → out x = m x)
    (input : SourceTransport.Agree (SelectedPayloadHistory.GraphCells L past.length) m out) :
    resident B f hf initial L base n initialFrame data (past ++ [v]) (v.pass.next v.term) out :=
  ⟨next, h.2.append emitted previous input⟩

end CompressorRecords.DetailedResident

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledGreedyRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform traffic of the shrinking assignment and level publishers

The greedy run contains all six native projection, preparation and read visits.
At each substep two scalar rows and one array-head row are published.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open Compression BurstRAM Greedy Greedy.WalkLayout
open PhaseRecipe DescriptorSpace

variable {w : ℕ}

private theorem publisherCounts {g : ℕ} (R : FormulaRow g) (p : Fin 5 → Word w)
    (s : Word w) (m : Memory w) :
    let r := R.recipe.report p s m
    execute (R.recipe.table.instantiate w p).program (publisherCap R)
      ((R.recipe.table.instantiate w p).program.start s) m [] = some r ∧
    1+r.probes = publisherRate R ∧ r.events.length+1 = publisherCap R := by
  intro r
  obtain ⟨hl,hp,_⟩ := RowRecipe.report_cost R.recipe p s m
  refine ⟨RowRecipe.execute_row R.recipe p s m [] _ (Nat.lt_succ_self _),?_,?_⟩
  · change 1+(R.recipe.report p s m).probes = _
    rw [hp]; unfold publisherRate; omega
  · change (R.recipe.report p s m).events.length+1 = _
    rw [hl,publisherCap,RowRecipe.code_length]

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshBeforeGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From a current graph boundary to the native refresh selector

The three header publishers and the full demand preparation are one quiet
interval. The header reports are independent of the mathematical term.
At its final memory the physical selector sees the original block demands.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshBefore

open BurstRAM BlockPlanner Schedule DescriptorSpace Compression
open BlockHeaderRun SourceOnline SourceTransport PairSimulation.LocalHistory
open PortRefresh PortRefresh.LevelRecipe
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ScheduledRates (publisherCounts)

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)
variable {w g : ℕ} (base : Word w) (positions blocks t : ℕ) (X : State S.portExponent
    (S.portExponent + g))
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "role" => Scalars.Pass.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent
local notation "origin" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "c₀" => defaultSelection origin
local notation "v" => RefreshPlacement.selectedLevel B f hf X c₀ []

private theorem reports_charge (V : SelectedLevel B f hf) (K : Layout) (m : Memory w) (a b : ℕ) :
    RAMBuckets.cost Report.probes (reports V K a b m) = ScheduledRates.headerRate K.shape
      (Scalars.ofOrigin V.origin) := by
  have x := publisherCounts (inputRow V) (scalarPorts (header w K a)) (header w K a) m
  have y := publisherCounts (outputRow V) (scalarPorts (header w K b)) (header w K a)
    (inputMemory V K a m)
  have z := publisherCounts (DescriptorHeads.publisher K.shape)
    (headPorts (header w K b) (header w K 0)) 0 (outputMemory V K a b m)
  change (1 + _) + ((1 + _) + ((1 + _) + 0)) = _
  simp only [scalarReport,headReport]
  rw [x.2.1,y.2.1,z.2.1]
  exact (by simp only [ScheduledRates.headerRate,inputRow,outputRow,Nat.add_assoc,Nat.add_zero])

theorem header_charge (m : Memory w) (a b : ℕ) :
    RAMBuckets.cost Report.probes (reports v L a b m) = ScheduledRates.headerRate
      (BlockProgram.geometry B) role :=
  reports_charge B f hf v L m a b

end CompressorRecords.RefreshBefore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshBeforeMatch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Aligning the deterministic prefix with every selected refresh

The pre - selection reports depend only on the current graph. Thus the
canonical prefix reaches the identical data memory used by every
selected branch, at the selector's actual ordinal in the repeated block.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshBefore

open BurstRAM BlockPlanner Schedule DescriptorSpace Compression
open BlockHeaderRun SourceOnline SourceTransport PairSimulation.LocalHistory
open PortRefresh PortRefresh.LevelRecipe PortRefresh.NewSlots
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable {B : S.Templates} {f : B.Entry → R} {hf : B.IsSolution f}
variable {w g : ℕ} {base : Word w} {positions blocks t : ℕ} {X : State S.portExponent
    (S.portExponent + g)}
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "fl" => Script.levelsPerBlock scr * t
local notation "cur" => fl + S.steps
local notation "nxt" => fl + (S.steps + 1)
local notation "start" => arrayBase L cur
local notation "T" => packedIncidence L w cur (X.positions * 2 ^ S.portExponent)
local notation "s₀" => RefreshBlockPlan.shape B
local notation "P" => PortRefresh.Allocation.plan X (S.degreeExponent 0) (s₀).dH (s₀).ties
  (s₀).stride start
local notation "ties" => RefreshBlockPlan.order B
local notation "origin" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "v" => RefreshPlacement.selectedLevel B f hf X (defaultSelection origin) []
local notation "hwin" => RefreshHeaders.window B
local notation "pwin" => RefreshPrepare.window B
local notation "log" => (fun xs : List (Packet scr w) ↦ xs.flatMap SourceWalk.Packet.reports)

variable {cap : ℕ} {m : Memory w} {hs ds : List (Packet (BlockProgram.script B) w)}
variable (b : Before B f hf base positions blocks t X cap m hs ds)

theorem Before.start_offset :
    (hwin).before.length = ((List.finRange S.steps).flatMap (BlockProgram.shrink B)).length := by
  change (BlockGroups.refresh B 0).before.length = _
  rw [BlockGroups.refresh_offset]
  simp

include b in
theorem Before.length : (hs ++ ds).length = 6 + (s₀).ties := by
  have hh : (hwin).indices.length = 3 := by
    rw [Window.indices,List.length_ofFn]
    exact BlockHeaderPlan.substep_length ..
  have dd : (pwin).indices.length = 3 + (s₀).ties := by
    rw [Window.indices,List.length_ofFn,List.length_map]
    simp only [RefreshPrepare.stages,List.length_map,List.length_append,List.length_cons,
      List.length_nil,List.length_finRange]
  calc
    (hs ++ ds).length = ((hwin).indices ++ (pwin).indices).length :=
      (List.length_map _).symm.trans (congrArg List.length b.phases)
    _ = 3 + (3 + (s₀).ties) := (List.length_append ..).trans (congrArg₂ Nat.add hh dd)
    _ = 6 + (s₀).ties := by omega

include b in
theorem Before.headers_eq (c : Compression.Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
    (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool) :
    post m hs = finalMemory (RefreshPlacement.selectedLevel B f hf X c sel) L cur nxt m := by
  calc
    post m hs = after m (eventLog (reports v L cur nxt m)) :=
      congrArg (fun rs : List (Report w) ↦ after m (eventLog rs)) b.headerReports
    _ = finalMemory v L cur nxt m := reports_after ..
    _ = _ := rfl

include b in
theorem Before.matches (c : Compression.Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
    (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool) {rs : List
      (Report w)}
    {out : Memory w} {fit : (P).segments ≤ 2 ^ w}
    (other : PrepareRun X T ((P).scratch w) (word (P).demand) ties (word (2 ^ g)) fit
      (finalMemory (RefreshPlacement.selectedLevel B f hf X c sel) L cur nxt m) out rs) :
    log ds = rs ∧ post m (hs ++ ds) = out := by
  rw [← b.headers_eq c sel] at other
  rw [post_append]
  exact PrepareRun.deterministic b.data.run other

include b in
/-- The header fields depend on the input dimensions, which are shared by all terms. -/
theorem Before.counts_for
    (c : Compression.Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
      (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool) :
    let u := RefreshPlacement.selectedLevel B f hf X c sel
    LevelFields.Published L cur u (Scalars.ofOrigin u.origin).expanderDegree (post m hs) :=
  ⟨b.counts.room,b.counts.vertices,b.counts.degree,b.counts.lanes,b.counts.residual,
    b.counts.nextDegree,b.counts.expander⟩

/-- The same three native publishers certify every selected successor's header. -/
theorem Before.header_for
    (c : Compression.Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
      (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool) :
    let u := RefreshPlacement.selectedLevel B f hf X c sel
    Substep u L ⟨cur,b.oldLive⟩ ⟨nxt,b.newLive⟩ (by change 6 ≤ 54; decide) m := by
  intro u
  have published := b.counts_for c sel
  rw [b.headers_eq c sel] at published
  exact ⟨b.headerRun.relabel,b.headerRun.advance,b.headerRun.heads,published,
    b.headerRun.output,b.headerRun.firstCounts,b.headerRun.outside⟩

end CompressorRecords.RefreshBefore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCopyGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The canonical successor incidence of the selected refresh

The fixed block allocates the temporary output in table zero of the old level.
The six actual copy packets read it and populate the new level's incidence
arrays. Every old record and both levels' published heads survive these copies.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshCopyPackets

open BurstRAM BlockPlanner DescriptorSpace Schedule Compression Compression.Refresh
  Compression.DegreeRefresh
open SourceTransport SourceOnline CopyIncidence PortRefresh
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ) (X : State S.portExponent
    (S.portExponent + g))

local notation "s" => RefreshBlockPlan.shape B
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => first + S.steps
local notation "nxt" => first + (S.steps + 1)
local notation "start" => arrayBase L cur
local notation "P" => Allocation.plan X (S.degreeExponent 0) (LevelRecipe.Shape.dH s)
  (LevelRecipe.Shape.ties s) (LevelRecipe.Shape.stride s) start
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "hE" => Nat.two_pow_pos S.expanderExponent
variable (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
local notation "Y" => dyadicRefreshNext X S.graph hE hC B.refresh S.port_order
  (And.right S.degree_bounds) choice
local notation "N" => State.positions Y * 2 ^ (S.degreeExponent 0)

section Frame

variable {B base positions blocks t X choice}

theorem Copied.frame {m : Memory w} {rs : List (Report w)} (copied : Copied B base positions
    blocks t X choice m rs)
    (x : ℕ) (away : x < incidenceStart L nxt ∨ incidenceStart L nxt + 6 * (N) ≤ x) :
    after m (eventLog rs) x = m x := after_outside m copied.write (by omega)

/-- The original typed demands, grid coordinates, repetitions and payloads remain
available to the later selected-branch DFS traversal. -/
theorem Copied.stored {m : Memory w} {rs : List (Report w)}
    (copied : Copied B base positions blocks t X choice m rs) {segmentFit}
    (data : Build.Stored X S.graph hE hC B.refresh choice (RefreshBlockPlan.order B) start
      (s).stride segmentFit m) :
    Build.Stored X S.graph hE hC B.refresh choice (RefreshBlockPlan.order B) start
      (s).stride segmentFit
      (after m (eventLog rs)) := by
  apply data.transfer (a₀ := S.degreeExponent 0) le_rfl copied.stop_fits.le
  intro x _ upper
  have before : (P).supply ≤ (P).stop := by
    unfold Allocation.Plan.stop Allocation.Plan.next Allocation.Plan.reverseSlot
      Allocation.Plan.targetPort
    omega
  exact after_outside m copied.write (fun h => (upper.trans_le
    (before.trans copied.stop_before)).not_ge h.1)

end Frame

end CompressorRecords.RefreshCopyPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPayloadSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical intervals of a selected refresh

The old header and the refresh scratch precede the placement writes.
Both the scratch and placement fit before the live successor header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPayloadHistory

open BurstRAM BlockPlanner Compression DescriptorSpace PortRefresh.Allocation

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (base : Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent+g))

local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "cur" => Script.levelsPerBlock (BlockProgram.script B)*t+S.steps
local notation "start" => arrayBase L cur
local notation "s" => RefreshBlockPlan.shape B
local notation "P" => plan X (S.degreeExponent 0) (PortRefresh.LevelRecipe.Shape.dH s)
  (PortRefresh.LevelRecipe.Shape.ties s) (PortRefresh.LevelRecipe.Shape.stride s) start

/-- The compiled block layout supplies all of the bounds at each live repetition. -/
theorem Space.ofLayout (ht : t < blocks) (size : X.positions ≤ positions)
    (room : endAddress L < 2^w) : Space B base positions blocks t X := by
  have live : cur+1 < (L).levels := by
    have h := Nat.mul_le_mul_left (S.steps+1) ht
    rw [Nat.mul_succ] at h
    change (S.steps+1)*t+S.steps+1 < 1+(S.steps+1)*blocks
    omega
  let level : Fin (L).levels := ⟨cur,by omega⟩
  obtain ⟨scratch,placement⟩ := BlockLevelFit.refresh B base.val positions blocks level rfl X size room
  change BlockLevelFit.Endpoint w L cur 0
    (plan X (S.degreeExponent 0) (s).dH (s).ties (s).stride (start+0*tableWords L)).stop at scratch
  simp only [Nat.zero_mul,Nat.add_zero] at scratch
  have supply : (P).supply ≤ (P).stop := by
    unfold Plan.stop Plan.next Plan.reverseSlot Plan.targetPort
    omega
  have before := tableEnd_le_tableBase L cur (show (0 : Fin 6) < 4 by decide)
  have zero : tableBase L cur (0 : Fin 6) = start := by simp [tableBase]
  exact ⟨live,supply.trans (scratch.within.trans before),Nat.le_add_right ..,
    zero ▸ (Nat.le_add_right _ _).trans (tableEnd_le_nextLevel L cur (0 : Fin 6)),
    placement.next,levelStart_mono L (Nat.zero_le _),scratch.next⟩

end CompressorRecords.RefreshPayloadHistory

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

/-- The selector is the next executed packet after the prefix. Its own
output memory is the source of the suffix, including when either side is empty. -/
theorem split_at_selector {sel : Packet A w} (h : Group A L base cap ordinal total m (xs++sel::ys)) :
    Group A L base cap ordinal total m xs ∧
      Group A L base cap (ordinal+xs.length) total (post m xs) [sel] ∧
      sel.input = post m xs ∧
      Group A L base cap (ordinal+xs.length+1) total sel.output ys := by
  obtain ⟨before,rest⟩ := h.split
  obtain ⟨selected,suffix⟩ := (split (xs := [sel]) (ys := ys) rest)
  have input : sel.input = post m xs := selected.chronological.1
  have returned : post (post m xs) [sel] = sel.output := by
    rw [← input]
    simp only [post,List.flatMap_cons,List.flatMap_nil,List.append_nil,SourceWalk.Packet.output]
  exact ⟨before,selected,input,returned ▸ suffix⟩

end CompressorRecords.SourceOnline.Group

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshGroupSplit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The real refresh group on both sides of its selector

The prefix, singleton selector and suffix consume the original refresh
reports in order. Their online ordinals are consecutive. The prefix is the
choice-independent graph preparation, the singleton contains precisely
the canonical term choice, and each suffix packet consumes empty tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PhaseRecipe BlockPlanner Schedule
open DescriptorSpace PortRefresh PortRefresh.LevelRecipe PortRefresh.Allocation SourceTransport SourceOnline
open PairSimulation.LocalHistory
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent+g))
variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos S.port_order).1 B.refresh)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "W" => BlockGroups.refresh B 1
local notation "ord" => (scr).initial.length+t*(scr).block.length+(W).before.length
local notation "total" => directoryRows L
local notation "Pkt" => SourceOnline.Packet scr w

variable {B f hf base positions blocks t X c}
theorem SelectedSplit.groups {termCap cap : ℕ} {m : Memory w} {pre tail : List Pkt} {sel : Pkt}
    (h : SelectedSplit B f hf base positions blocks t X c termCap cap m pre sel tail) :
    Group scr L base cap ord total m pre ∧ Group scr L base cap (ord+pre.length) total (post m pre) [sel] ∧
      sel.input=post m pre ∧ Group scr L base cap (ord+pre.length+1) total sel.output tail :=
  h.whole.split_at_selector

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshEmitBranchOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinal boundaries of an actual selected refresh

The common header and demand packets reach the same selector ordinal as the
selected native core. Its remaining workers end where the six incidence copies
begin. The nine traversal publications following those copies end the refresh.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.RefreshEmit

open BurstRAM Compression BlockPlanner PassTimeline PortRefresh SourceOnline
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.PublishedHeads (offset_length)

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
variable {f : B.Entry → R} {hf : B.IsSolution f} {g w : ℕ} {base : Word w}
variable {positions blocks t cap termCap : ℕ} {X : State S.portExponent (S.portExponent+g)}
variable {c : Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh}
local notation "scr" => BlockProgram.script B
local notation "sh" => RefreshBlockPlan.shape B
local notation "d" => LevelRecipe.Shape.ports sh
local notation "h" => LevelRecipe.Shape.dH sh
local notation "ties" => LevelRecipe.Shape.ties sh
local notation "deg" => LevelRecipe.Shape.degree sh
local notation "loc" => Located.mk t (Pass.refresh (steps := S.steps))
local notation "start" => Located.first loc B
local notation "ord" => List.length (Script.initial scr)+t*List.length (Script.block scr)
local notation "coreStart" => ord+List.length (Window.before (BlockGroups.refresh B 1))
local notation "copyStart" => ord+List.length (Window.before (BlockGroups.refresh B 2))
local notation "Pkt" => Packet scr w

private theorem header_end : start+3 = coreStart := by
  change ord+((List.finRange S.steps).flatMap (BlockProgram.shrink B)).length+3 = _
  rw [BlockGroups.refresh_offset,Nat.add_assoc]
  rfl

private theorem core_end : coreStart+(6+ties+d*h+deg) = copyStart := by
  have parts := BlockGroups.refreshParts_length B
  have next := offset_length (BlockGroups.refreshParts B) 1 (by rw [parts]; decide)
  have size : ((BlockGroups.refreshParts B)[1]'(by rw [parts]; decide)).length = 6+ties+d*h+deg := by
    change ((LevelRecipe.order sh).map _).length = _
    rw [List.length_map,RefreshCore.stage_split]
    simp only [RefreshPrepare.stages,RefreshCore.afterTerm,List.length_append,List.length_cons,
      List.length_nil,List.length_finRange,List.length_map]
    omega
  rw [size] at next
  rw [BlockGroups.refresh_offset,BlockGroups.refresh_offset]
  change ord+(_+((BlockGroups.refreshParts B).take 1).flatten.length)+_ =
    ord+(_+((BlockGroups.refreshParts B).take 2).flatten.length)
  rw [next]; omega

variable {m m' : Memory w} {hs ds pre rest : List (Packet (BlockProgram.script B) w)}
  {packet : Packet (BlockProgram.script B) w}
variable (before : RefreshBefore.Before B f hf base positions blocks t X cap m hs ds)
variable (split : RefreshCore.SelectedSplit B f hf base positions blocks t X c termCap cap m' pre packet rest)

include before split

/-- Both physical prefixes launch their selector at the same global row. -/
theorem selector_ordinal : start+(hs++ds).length = coreStart+pre.length := by
  have header := header_end (B := B) (t := t)
  rw [before.length,split.preCount]
  omega

/-- The absolute selector, first copy, and one-past-end row of a selected
refresh, with the actual fifteen post-core packets in their original order. -/
theorem branch_ordinals (extra : List Pkt) (count : extra.length = 15) :
    start+(hs++ds).length = coreStart+pre.length ∧
      coreStart+pre.length+1+rest.length = copyStart ∧
      start+(hs++ds).length+1+(rest++extra).length = (loc).finish B := by
  have nr : rest.length = 2+d*h+deg := by
    have num := congrArg List.length split.tailPhases
    simp only [List.length_map,Window.indices,List.length_ofFn] at num
    change rest.length = (RefreshCore.afterTerm B).length at num
    simp only [RefreshCore.afterTerm,List.length_map,List.length_finRange,List.length_append,
      List.length_cons,List.length_nil] at num
    omega
  refine ⟨selector_ordinal before split,?_,?_⟩
  · have endOf := core_end (B := B) (t := t)
    rw [split.preCount,nr]; omega
  · change _ = start+(BlockProgram.refresh B).length
    rw [before.length,List.length_append,count,nr,BlockProgram.refresh_length]
    omega

end CompressorRecords.RefreshEmit

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshEmitCost
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Communication cost of the entire refresh pass

The three header publications, the selected native core, six incidence copies,
and the traversal publications account for all source reports. Their combined
charge is linear in the number of positions of the old graph. Calendar costs
use the number of actual visits in the fixed block.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.RefreshEmit

open BurstRAM BlockPlanner Schedule Compression DescriptorSpace SourceOnline ScheduledTrace
open PortRefresh PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
local notation "scr" => BlockProgram.script B
local notation "role" => Scalars.Pass.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent
local notation "headerRate" => ScheduledRates.headerRate (BlockProgram.geometry B) role
local notation "coreRate" => Build.chargeFactor S.graph (Nat.two_pow_pos S.expanderExponent)
  (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh (LevelRecipe.Shape.ties (RefreshBlockPlan.shape B))
local notation "copyRate" => 18*2^(S.degreeExponent 0)+4

variable {g w : ℕ} (X : State S.portExponent (S.portExponent+g))
local notation "Pkt" => Packet scr w
local notation "logs" => (fun ps : List Pkt ↦ List.flatMap SourceWalk.Packet.reports ps)

variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable (base : Word w) (positions blocks t cap termCap : ℕ)
variable (c : Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh)

/-- The deterministic prefix and the selected prefix may have distinct packet
records. Their reports agree at the actual selector, so the original core
bound pays for the shared prefix exactly once. -/
theorem aggregate {m first : Memory w} {hs ds pre tail copies publications : List Pkt} {term : Pkt}
    (before : RefreshBefore.Before B f hf base positions blocks t X cap m hs ds)
    (same : logs ds = logs pre)
    (core : RefreshCore.Built B base positions blocks t X c termCap first (logs (pre++term::tail)))
    (finish : RAMBuckets.cost Report.probes (logs (copies++publications)) ≤ X.positions*copyRate+27) :
    RAMBuckets.cost Report.probes (logs ((hs++ds)++term::(tail++(copies++publications)))) ≤
      headerRate + coreRate*X.positions + X.positions*copyRate + 27 := by
  have hdr := RefreshBefore.header_charge B f hf base positions blocks X m
    ((scr).levelsPerBlock*t+S.steps) ((scr).levelsPerBlock*t+(S.steps+1))
  have hhdr : RAMBuckets.cost Report.probes (logs hs) = headerRate := by
    rw [before.headerReports]; exact hdr
  have all : logs ((hs++ds)++term::(tail++(copies++publications))) =
      logs hs ++ logs (pre++term::tail) ++ logs (copies++publications) := by
    simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc] at same ⊢
    rw [same]
  rw [all,RAMBuckets.cost_append,RAMBuckets.cost_append,hhdr]
  have c₁ := core.charge
  have c₂ := finish
  omega

end CompressorRecords.RefreshEmit

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPayloadCapture
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Capturing the selected refresh in its final packet memory

The core reports fill the selected segment and term records. Six column
copies install the successor graph, then the placement and publication
packets supply its traversal geometry. The frame of these batches retains
the input graph and the cells of every earlier selected pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPayloadHistory

open BurstRAM BlockPlanner Compression Compression.Refresh Compression.DegreeRefresh
open DescriptorSpace PortRefresh SourceOnline SourceTransport
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (f : B.Entry → R) (hf : B.IsSolution f) (X : State S.portExponent (S.portExponent+g))
local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)
variable (c : DyadicRefreshChoice (a₀ := S.degreeExponent 0) (g := g) X S.graph
  (Nat.two_pow_pos S.expanderExponent) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh) (sel : List Bool)

local notation "Y" => dyadicRefreshNext X S.graph hE hC B.refresh S.port_order (And.right S.degree_bounds) c
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => (first) + S.steps
local notation "nxt" => (cur) + 1
local notation "head" => levelStart L (cur)
local notation "nextHead" => levelStart L (nxt)
local notation "start" => arrayBase L (cur)
local notation "place" => tableBase L (cur) (4 : Fin 6)
local notation "shape" => RefreshBlockPlan.shape B
local notation "P" => Allocation.plan X (S.degreeExponent 0) (LevelRecipe.Shape.dH shape) (LevelRecipe.Shape.ties shape) (LevelRecipe.Shape.stride shape) start
local notation "N" => State.positions Y * 2^(S.degreeExponent 0)
local notation "oldDir" => packedIncidence L w (cur) (X.positions*2^S.portExponent)

/-- The core and the incidence copies agree with their common input below
the scratch and throughout the successor header. -/
theorem core_copy_frame {termCap : ℕ} {m : Memory w} {core copy : List (Report w)}
    (space : Space B base positions blocks t X)
    (built : RefreshCore.Built B base positions blocks t X c termCap m core)
    (copied : RefreshCopyPackets.Copied B base positions blocks t X c (after m (eventLog core)) copy)
    (x : ℕ) (cell : x < start ∨ (nextHead ≤ x ∧ x < incidenceStart L (nxt))) :
    after (after m (eventLog core)) (eventLog copy) x = m x := by
  have high := space.array_before
  have stop := space.scratch_next
  have index : (first)+(S.steps+1) = nxt := (Nat.add_assoc ..).symm
  have boundary : nextHead ≤ incidenceStart L (nxt) := Nat.le_add_right ..
  refine (copied.frame x (.inl (index ▸ (by omega : x < incidenceStart L (nxt))))).trans
    (after_outside m built.writes ?_)
  change ¬ (start ≤ x ∧ x < (P).stop)
  omega

set_option maxHeartbeats 1600000 in
/-- Read back a selected native refresh at the end of all six post-header
groups. The earlier-cell and input-bank equalities extend the preceding
history across exactly these reports. -/
theorem capture {cap termCap n : ℕ} {m : Memory w} {core copy : List (Report w)}
    {tail : List (Packet scr w)}
    (live : t < blocks) (size : X.positions ≤ positions) (room : endAddress L < 2^w)
    (old : (oldDir).Represents X m) (length : m (levelStart L 0+29) = (n : BurstRAM.Word w))
    (bank : TraversalHeaders.HeadBank L (nxt) N m)
    (built : RefreshCore.Built B base positions blocks t X c termCap m core)
    (copied : RefreshCopyPackets.Copied B base positions blocks t X c (after m (eventLog core)) copy)
    (installed : RefreshPlacement.TailResult B base positions blocks t cap f hf X c sel
      (after (after m (eventLog core)) (eventLog copy)) tail) :
    let out := post (after (after m (eventLog core)) (eventLog copy)) tail
    Data B L (cur) n X c out ∧ (∀ x < head, out x = m x) ∧ Agree (SelectedPayloadHistory.GraphCells L (cur)) m out := by
  intro out
  let copiedMem := after (after m (eventLog core)) (eventLog copy)
  have space := Space.ofLayout B base positions blocks t X live size room
  have hdr := space.header_before
  have high := space.array_before
  have placed := space.placement_before
  have scratch := space.scratch_before
  have firstHdr := space.header_first
  have table : start ≤ place := Nat.le_add_right ..
  have nextInc : incidenceStart L (nxt) = nextHead+66 := rfl
  have index : (first)+(S.steps+1) = nxt := (Nat.add_assoc ..).symm
  have unchanged := core_copy_frame B base positions blocks t X c space built copied
  have low (x : ℕ) (hx : x < start) : copiedMem x = m x := unchanged x (.inl hx)
  have nextBank : TraversalHeaders.HeadBank L (nxt) N copiedMem := by
    apply bank.keep
    intro j hj
    change j < 66 at hj
    exact unchanged _ (.inr ⟨Nat.le_add_right .., by omega⟩)
  have geom := installed.geometry n N ((low _ (by omega)).trans length) nextBank
  have frame (x : ℕ) (site : x < place ∨ place+3*X.positions ≤ x)
      (metadata : x < head+15 ∨ head+27 ≤ x) (next14 : x ≠ nextHead+14)
      (next27 : x ≠ nextHead+27) (terms : x < head+36 ∨ head+41 ≤ x) :
      out x = copiedMem x :=
    installed.frame x ⟨site,metadata,next14,next27⟩ terms
  have below (x : ℕ) (hx : x < head) : out x = m x :=
    (frame x (.inl (by omega)) (.inl (by omega)) (by omega) (by omega) (.inl (by omega))).trans
      (low x (by omega))
  have input (x : ℕ) (cell : SelectedPayloadHistory.GraphCells L (cur) x) : out x = m x := by
    change head+54 ≤ x ∧ x < start at cell
    exact (frame x (.inl (by omega)) (.inr (by omega)) (by omega) (by omega) (.inr (by omega))).trans
      (low x cell.2)
  have stored := copied.stored built.stored
  have retained := stored.transfer (a₀ := S.degreeExponent 0) (m' := out) le_rfl copied.stop_fits.le
    (fun x lo hi => by
      have before : x < place := hi.trans_le scratch
      exact frame x (.inl before) (.inr (by omega)) (by omega) (by omega) (.inr (by omega)))
  let curr : Fin (L).levels := ⟨cur, Nat.lt_of_succ_lt space.live⟩
  let succ : Fin (L).levels := ⟨nxt,space.live⟩
  have oldSize : X.positions*2^S.portExponent ≤ slotCapacity L :=
    Nat.mul_le_mul size (le_max_left ..)
  have count := dyadicRefreshNext_positions X S.graph hE hC B.refresh S.port_order (And.right S.degree_bounds) c
  have degree : 2^(S.degreeExponent 0) ≤ slotDegree S :=
    (Finset.le_sup (f := fun j : Fin (S.steps+1) => 2^S.degreeExponent j) (Finset.mem_univ 0)).trans
      (le_max_right ..)
  have capacity : N ≤ slotCapacity L := Nat.mul_le_mul (count.le.trans size) degree
  refine ⟨⟨built.fits,retained,keep_incidence curr X room oldSize old ?_,
    keep_incidence succ Y room capacity (by simpa only [index] using copied.represents) ?_,geom⟩,
    below,fun x hx => (input x hx).symm⟩
  · intro x lo hi
    apply input x
    exact ⟨(show head+54 ≤ incidenceStart L curr from by change head+54 ≤ head+66; omega).trans lo,hi⟩
  · intro x lo _
    change incidenceStart L (nxt) ≤ x at lo
    exact frame x (.inr (by omega)) (.inr (by omega)) (by omega) (by omega) (.inr (by omega))

end CompressorRecords.RefreshPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedPayloadFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frames of the native groups used by the selected payload history

The old incidence bank remains readable during scalar publication,
scratch-array scans, and the final term/data header writes. Consecutive
group frames compose in the actual intermediate memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPayloadHistory

open BurstRAM Compression DescriptorSpace SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {L : Layout} {i : ℕ} {m n out : Memory w}

theorem InputFrame.trans (h : InputFrame L i m n) (h' : InputFrame L i n out) :
    InputFrame L i m out :=
  ⟨fun x lo hi => (h'.earlier x lo hi).trans (h.earlier x lo hi),
    fun x hx => (h.graph x hx).trans (h'.graph x hx)⟩

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
variable {f : B.Entry → R} {hf : B.IsSolution f} {v : SelectedLevel B f hf}

open _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedPayloadHistory (array_before)

theorem InputFrame.substep {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    (p : BlockHeaderRun.Substep v L i j six m) (next : i.val+1 = j.val) :
    InputFrame L i.val m (BlockHeaderRun.finalMemory v L i j m) := by
  refine ⟨fun x _ hi => p.before v next x hi,?_⟩
  have bound := array_before L i
  rw [next] at bound
  intro x hx
  obtain ⟨lo,hi⟩ := hx
  exact (p.outside x (.inr (by omega)) (.inl (by omega)) (.inl (by omega))).symm

end CompressorRecords.SelectedPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshResidentAdvance
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Advancing the resident history through a selected refresh

The header substep publishes the successor scalars and pointers. The native
core, copies and placement fill the graph, directory and selected payload.
Their shared output is the resident memory for the next pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPayloadHistory

open BurstRAM BlockPlanner BlockHeaderRun Compression DescriptorSpace PortRefresh
open SourceOnline SelectedPayloadHistory SelectedDirectoryHistory
open PairSimulation.TraversalRoles
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t : ℕ)
variable (f : B.Entry → R) (hf : B.IsSolution f) (X : State S.portExponent (S.portExponent+g))
variable (c : Refresh.DyadicRefreshChoice (a₀ := S.degreeExponent 0) (g := g) X S.graph
  (Nat.two_pow_pos _) (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "lev" => RefreshPlacement.selectedLevel B f hf X c sel
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "cur" => Script.levelsPerBlock scr*t+S.steps
local notation "nxt" => cur+1
local notation "head" => levelStart L cur
local notation "nextHead" => levelStart L nxt
local notation "start" => arrayBase L cur
local notation "Y" => Refresh.dyadicRefreshNext X S.graph (Nat.two_pow_pos _)
  (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh S.port_order (And.right S.degree_bounds) c

set_option maxHeartbeats 1600000 in
/-- Append the selected refresh to the physical directory, current graph
and payload snapshots, using the reports from all seven groups. -/
theorem advance {cap termCap n : ℕ} {initial : TaggedLayer} {initialFrame : Fin 8 → Word w}
    {past : List (SelectedLevel B f hf)} {before m : Memory w} {core copy : List (Report w)}
    {tail : List (Packet scr w)} (old new : Fin (L).levels)
    (oldAt : old.val = cur) (newAt : new.val = nxt) (index : past.length = cur)
    (live : t < blocks) (size : X.positions ≤ positions) (room : endAddress L < 2^w)
    (stored : CompiledResident.resident B f hf base positions blocks n initial initialFrame past X before)
    (sub : Substep lev L old new (by change 6 ≤ 54; decide) before)
    (headerMemory : m = finalMemory lev L old new before)
    (oldRep : (packedIncidence L w cur (lev).oldSlots).Represents X m)
    (newBank : TraversalHeaders.HeadBank L nxt (lev).outputSlots m)
    (built : RefreshCore.Built B base positions blocks t X c termCap m core)
    (copied : RefreshCopyPackets.Copied B base positions blocks t X c (after m (eventLog core)) copy)
    (installed : RefreshPlacement.TailResult B base positions blocks t cap f hf X c sel
      (after (after m (eventLog core)) (eventLog copy)) tail) :
    CompiledResident.resident B f hf base positions blocks n initial initialFrame
      (past++[lev]) ((lev).pass.next (lev).term) (post (after (after m (eventLog core)) (eventLog copy)) tail) := by
  let mid := after (after m (eventLog core)) (eventLog copy)
  let out := post mid tail
  have adj : old.val+1 = new.val := by omega
  have space := Space.ofLayout B base positions blocks t X live size room
  have hdr := space.header_before
  have high := space.array_before
  have placeEnd := space.placement_before
  have nextInc : incidenceStart L nxt = nextHead+66 := rfl
  have lowFirst : levelStart L 0+29 < head := by
    have firstLevel : 1 ≤ cur := by have := S.steps_pos; omega
    have span : levelStart L 0+29 < levelStart L 1 := by
      change levelsBase L + 0*levelWords L + 29 < levelsBase L + 1*levelWords L
      have width : 29 < levelWords L := by change 29 < 66 + _ + _; omega
      omega
    exact span.trans_le (levelStart_mono L firstLevel)
  have coreFrame := core_copy_frame B base positions blocks t X c space built copied
  have len : m (levelStart L 0+29) = (n : Word w) := by
    rw [headerMemory,sub.firstScalarTail lev adj 29 (by decide) (by change 29 < 54; decide)]
    exact (Fin.cast_val_eq_self _).symm.trans (congrArg (fun z : ℕ => (z : Word w)) stored.1.2.1.startup.length)
  have midLen := (coreFrame _ (.inl (by omega : levelStart L 0+29 < start))).trans len
  obtain ⟨captured,below,oldGraph⟩ := capture B base positions blocks t f hf X c sel
    live size room oldRep len newBank built copied installed
  have hframe : InputFrame L cur before m := by
    rw [headerMemory,← oldAt]
    exact InputFrame.substep sub adj
  have passFrame := hframe.trans (show InputFrame L cur m out from ⟨fun x _ hi => below x hi,oldGraph⟩)
  have kept (j : ℕ) (lower : 6 ≤ j) (upper : j ≤ 27) : mid (head+j) = before (head+j) := by
    apply (coreFrame _ (.inl (by omega))).trans
    rw [headerMemory]
    apply sub.outside
    · right; rw [oldAt]; omega
    · left; rw [newAt]; omega
    · left; rw [newAt]; change head+j < nextHead+54; omega
  obtain ⟨emission,_⟩ := installed.emits
  have emitted : Emission L cur lev before out :=
    emission.prepend (kept 14 (by decide) (by decide)) (kept 27 (by decide) (by decide))
  have currentGraph (x : ℕ) (hx : CurrentGraph.graphCell L new x ∨ CurrentGraph.startupCell L x ∨
      CurrentGraph.frameCell L x) : out x = finalMemory lev L old new before x := by
    rw [← headerMemory]
    rcases hx with graph | ⟨j,hj,rfl⟩ | frame
    · rw [newAt] at graph
      rcases graph with cell | cell
      · change nextHead ≤ x ∧ x < nextHead+6 at cell
        exact (installed.frame x ⟨.inr (by omega),.inr (by omega),by omega,by omega⟩ (.inr (by omega))).trans
          (coreFrame x (.inr ⟨cell.1,by omega⟩))
      · change nextHead+54 ≤ x ∧ x < incidenceStart L nxt at cell
        exact (installed.frame x ⟨.inr (by omega),.inr (by omega),by omega,by omega⟩ (.inr (by omega))).trans
          (coreFrame x (.inr ⟨by omega,cell.2⟩))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      exact below _ (by omega)
    · change levelStart L 0+6 ≤ x ∧ x < levelStart L 0+14 at frame
      exact below x (by omega)
  have counts : IncidenceDirectory.slotCount (Y) = (Y).positions*2^(S.degreeExponent 0) := by
    rw [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv g),Fintype.card_fin]
  have successor := CurrentResident.append_substep (v := lev) old new (index.trans oldAt.symm) adj
    stored.1 (by change 30 ≤ 54; decide) room sub (index ▸ emitted) (by
      change (packedIncidence L w new (IncidenceDirectory.slotCount (Y))).Represents (Y) out
      rw [newAt,counts]
      exact captured.new) currentGraph (by simpa only [index] using passFrame.earlier)
  apply DetailedResident.append stored successor
  · rw [index]
    change CompiledResident.RefreshPayload B base positions blocks n cur X c out
    exact ⟨space.live,size,room,captured,installed.child n midLen⟩
  · simpa only [index] using passFrame.earlier
  · simpa only [index] using passFrame.graph

end CompressorRecords.RefreshPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshEmit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # All seven windows of the physical degree refresh -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshEmit

open BurstRAM BlockPlanner Compression DescriptorSpace PassTimeline Schedule SourceOnline
open ScheduledTrace PairSimulation.TraversalRoles PairSimulation.LocalHistory PortRefresh
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → R) (hf : B.IsSolution f) {g w : ℕ} (base : Word w)
variable (positions blocks t cap n : ℕ) (initial : TaggedLayer) (initialFrame : Fin 8 → Word w)
variable (past : List (SelectedLevel B f hf)) (X : State S.portExponent (S.portExponent + g))

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "fl" => Script.levelsPerBlock scr * t
local notation "cur" => fl + S.steps
local notation "nxt" => fl + (S.steps + 1)
local notation "loc" => Located.mk t (Pass.refresh (steps := S.steps))
local notation "start" => Located.first loc B
local notation "ord" => List.length (Script.initial scr) + t * List.length (Script.block scr)
local notation "hc" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "he" => Nat.two_pow_pos S.expanderExponent
local notation "hd" => And.right S.degree_bounds
local notation "Choice" => Refresh.DyadicRefreshChoice X S.graph he hc B.refresh
local notation "shape" => RefreshBlockPlan.shape B
local notation "sites" => LevelRecipe.Shape.ports shape
local notation "expDeg" => LevelRecipe.Shape.dH shape
local notation "numTies" => LevelRecipe.Shape.ties shape
local notation "o" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "role" => Scalars.Pass.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent
local notation "hr" => ScheduledRates.headerRate (BlockProgram.geometry B) role
local notation "cr" => Build.chargeFactor S.graph he hc B.refresh numTies
local notation "res" =>
  CompiledResident.resident B f hf base positions blocks n initial initialFrame
local notation "P" => SourceOnline.Packet scr w
local notation "logs" => (fun ps : List P => List.flatMap SourceWalk.Packet.reports ps)

variable (encode : Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh → List Bool)
variable (m : Memory w) (termCap : ℕ)
local notation "fits" => termConstant S.graph he hc B.refresh (RefreshBlockPlan.order B) +
  4 * Nat.clog 2 (X.maxWireWidth + 1) ≤ w
local notation "workerBudget" =>
  TermWorker.budget B.refresh numTies (sites * expDeg) w X.maxWireWidth

/-- The common prefix and every selected suffix are constructed by running
the native workers. All post-selector records inhabit the output memory of
that selector, including the completed current graph and traversal history. -/
theorem build_oai (index : past.length = cur) (live : t < blocks) (size : X.positions ≤ positions)
    (fit : endAddress L < 2 ^ w) (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory - 1).val = (levelWords L : Word w))
    (headerClock : scanCap scr (ScheduledRates.headerCap (BlockProgram.geometry B) role) ≤ cap)
    (termClock : scanCap scr (max 64 termCap) ≤ cap) (siteRoom : X.positions < 2 ^ w)
    (degree : slotDegree S < 2 ^ w) (demandWidth : 2 ^ S.portExponent * X.maxWireWidth < 2 ^ w)
    (bits : fits) (nextWidth : ∀ c : Choice,
      (Refresh.dyadicRefreshNext X S.graph he hc B.refresh S.port_order hd c).maxWireWidth < 2 ^ w)
    (budget : workerBudget ≤ termCap) (positive : 0 < termCap) (stored : res past X m) :
    ∃ hs ds term tail, Sources B f hf base positions blocks t cap n initial initialFrame past X
      encode m hs ds term tail := by
  classical
  have curr : CurrentGraph.Current L (cur) X n m := index ▸ stored.1.2.1
  obtain ⟨hs, ds, before⟩ := RefreshBefore.run B f hf base positions blocks t X termCap cap
    m n live size fit rows pitch headerClock termClock curr siteRoom degree demandWidth positive
  have baseEq : start = ord + (RefreshHeaders.window B).before.length := by
    rw [RefreshBefore.Before.start_offset]; rfl
  have first := before.group
  rw [← baseEq] at first
  let headerMem := post m hs
  have entry : RefreshCore.EntryState B base positions blocks t X headerMem :=
    ⟨before.inputHeader, before.headerRows, before.headerPitch⟩
  have clock : scanCap scr 42 ≤ cap := by unfold scanCap at termClock ⊢; omega
  have branch (c : Choice) : ∃ (p : P) (tail : List P),
      SourceOnline.Group scr L base cap (start + (hs ++ ds).length) (directoryRows L)
        (post m (hs ++ ds)) [p] ∧
      SourceOnline.Group scr L base cap (start + (hs ++ ds).length + 1) (directoryRows L)
        p.output tail ∧
      p.stage.choices = List.ofFn (workerTapes o w c) ∧
      (∀ q ∈ tail, q.stage.choices = List.replicate q.stage.choices.length []) ∧
      start + (hs ++ ds).length + 1 + tail.length = (loc).finish B ∧
      res (past ++ [RefreshPlacement.selectedLevel B f hf X c (encode c)])
        (Refresh.dyadicRefreshNext X S.graph he hc B.refresh S.port_order hd c)
        (post p.output tail) ∧
      RAMBuckets.cost Report.probes (logs ((hs ++ ds) ++ p :: tail)) ≤
        hr + cr * X.positions + X.positions * (18 * 2 ^ (S.degreeExponent 0) + 4) + 27 := by
    obtain ⟨pre, p, rest, split, built⟩ := RefreshCore.build_split B f hf base positions blocks t
      X c termCap cap headerMem live size fit entry before.represented bits (nextWidth c)
      budget positive termClock
    let u := RefreshPlacement.selectedLevel B f hf X c (encode c)
    have hheader := before.headers_eq c (encode c)
    have hh := before.header_for c (encode c)
    have counts := before.counts_for c (encode c)
    have align := before.matches c (encode c) (out := post headerMem pre)
      (rs := logs pre) (fit := split.fits) (by rw [← hheader]; exact split.prepare)
    obtain ⟨_, middle, input, suffix⟩ := split.groups
    have ordSel := selector_ordinal before split
    have middle' : SourceOnline.Group scr L base cap (start + (hs ++ ds).length)
        (directoryRows L) (post m (hs ++ ds)) [p] := by
      rw [ordSel, align.2]; exact middle
    let raw := after headerMem (eventLog (logs (pre ++ p :: rest)))
    have rawEq : raw = post p.output rest := by
      change post headerMem (pre ++ p :: rest) = _
      rw [post_append, ← input]
      simp only [post, List.flatMap_cons, SourceWalk.after_append, SourceWalk.Packet.output]
    obtain ⟨copies, pubs, finished⟩ := after_core B base positions blocks t cap f hf X c (encode c)
      termCap headerMem (logs (pre ++ p :: rest)) live size fit clock before.headerRows
      before.headerPitch _ counts before.atOldHeads before.atNewHeads built
    obtain ⟨_, atCopy, finish⟩ := branch_ordinals before split (copies ++ pubs) finished.count
    have joined := suffix.append (by rw [← rawEq, atCopy]; exact finished.group)
    have stateEq : post p.output (rest ++ (copies ++ pubs)) = post (post raw copies) pubs := by
      rw [post_append, ← rawEq, post_append]
    have next : res (past ++ [u]) (u.pass.next u.term)
        (post p.output (rest ++ (copies ++ pubs))) := by
      rw [stateEq]
      exact RefreshPayloadHistory.advance B base positions blocks t f hf X c (encode c)
        ⟨cur, before.oldLive⟩ ⟨nxt, before.newLive⟩ rfl (Nat.add_assoc ..).symm index live size fit
        stored hh hheader before.represented before.atNewHeads built finished.copied
        finished.installed
    refine ⟨p, rest ++ (copies ++ pubs), middle', ?_, split.selTapes, ?_, ?_, next, ?_⟩
    · rw [ordSel]; exact joined
    · intro q hq
      exact (List.mem_append.mp hq).elim (split.tailQuiet q) (finished.quiet q)
    · exact finish
    · exact aggregate B X f hf base positions blocks t cap termCap c before align.1 built
        finished.charge
  choose term tail middle last choices quiet lengths next charge using branch
  exact ⟨hs, ds, term, tail, before, first, middle, last, choices, quiet, lengths, next, charge⟩

end CompressorRecords.RefreshEmit

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.build_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.build_oai.{u_1, u_2}
