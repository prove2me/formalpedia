-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.RefreshCore.build_split
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:38.892454+00:00
-- url     : https://prove2.me/submissions/a98bf8b8-7fcf-45d7-be3e-04e880a54d31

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
-- module Solutions.OAIQ684.VPVNP_BitSlotXor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.assigned_atBundle _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary tag arithmetic on the private RAM

Appendix C's greedy tag assignment uses the additive group of binary vectors.
With the slot numbering of `BitSlotIndex`, vector addition is one native XOR
instruction, including when the tag occupies only the low bits of a RAM word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem xor_head_tail {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (i j : ℕ) :
    (a + 2 ^ n * i) ^^^ (b + 2 ^ n * j) = (a ^^^ b) + 2 ^ n * (i ^^^ j) := by
  rw [← Nat.mod_add_div ((a + 2 ^ n * i) ^^^ (b + 2 ^ n * j)) (2 ^ n)]
  simp only [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, zero_add]

private theorem binary_digit_add (a b : ZMod 2) : (a + b).val = a.val ^^^ b.val := by
  decide +revert

/-- The binary numbering takes coordinatewise addition to XOR of the numbers. -/
theorem bitWordFinEquiv_add_val {j : ℕ} (x y : BitWord j) :
    (bitWordFinEquiv j (x + y)).val = (bitWordFinEquiv j x).val ^^^ (bitWordFinEquiv j y).val := by
  induction j with
  | zero =>
    change 0 = (0 : ℕ) ^^^ 0
    simp
  | succ j ih =>
    rw [bitWordFinEquiv_val, bitWordFinEquiv_val j x, bitWordFinEquiv_val j y,
      xor_head_tail (bitWordFinEquiv j (Fin.tail x)).isLt (bitWordFinEquiv j (Fin.tail y)).isLt]
    change (bitWordFinEquiv j (Fin.tail x + Fin.tail y)).val + 2 ^ j * (x 0 + y 0).val = _
    rw [ih, binary_digit_add]

variable {j w : ℕ}

@[simp] theorem tagWord_zero (hw : j ≤ w) : tagWord hw 0 = 0 := by
  apply Fin.ext
  simpa using bitWordFinEquiv_add_val (0 : BitWord j) 0

/-- Evaluating the native bitwise instruction computes tag addition exactly. -/
@[simp] theorem tagWord_xor (hw : j ≤ w) (x y : BitWord j) :
    BinaryOp.bitXor.eval (tagWord hw x) (tagWord hw y) = tagWord hw (x + y) := by
  apply Fin.ext
  simp only [BinaryOp.eval, Fin.val_ofNat, tagWord_val, bitWordFinEquiv_add_val]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (tagWord hw x).isLt (tagWord hw y).isLt)

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordIncidenceLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared incidence columns between compressor levels

The same slot numbering serves cursor, shrink and refresh states. This module records the
three actual columns independently of the three base columns. A packed six-column layout
assigns each cell a distinct address for the entire state, including at every parallel slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IncidenceDirectory

open BurstRAM Compression CursorRAM

variable {w a l : ℕ}

theorem Layout.packed {T : IncidenceDirectory w} (X : State a l) (start : ℕ)
    (room : start + 6*(Fintype.card X.Base * 2^l * 2^a) ≤ 2^w)
    (bases : ∀ c : Fin 6, (T.column c).val = start + c.val * (Fintype.card X.Base * 2^l * 2^a)) :
    T.Layout X := by
  let N := Fintype.card X.Base * 2^l * 2^a
  change start + 6 * N ≤ 2^w at room
  constructor
  · change N ≤ 2^w; omega
  · intro c d i j hi hj
    change i.val < N at hi
    change j.val < N at hj
    have address (k : Fin 6) (u : Word w) (hu : u.val < N) :
        (T.column k + u).val = start + k.val*N + u.val := by
      have hk := Nat.mul_le_mul_right N k.isLt
      rw [Nat.succ_mul] at hk
      rw [Fin.val_add, bases k, Nat.mod_eq_of_lt (by change start + k.val*N + u.val < _; omega)]
    rw [address _ _ hi, address _ _ hj]
    constructor
    · intro h
      have ha : c.val*N + i.val = d.val*N + j.val := by omega
      have hij : i = j := Fin.ext ((Nat.mul_add_mod_of_lt hi).symm.trans
        ((congrArg (· % N) ha).trans (Nat.mul_add_mod_of_lt hj)))
      subst j
      exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) (Nat.add_right_cancel ha)),rfl⟩
    · rintro ⟨rfl,rfl⟩; rfl

end CompressorRecords.IncidenceDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Writing external segment records during a degree refresh

Appendix E visits the source ports of each bundle consecutively. The directory stores the
translated destination bundle and the port displacement for each source bundle. Each visit
reads the old width and the running total. It writes the offset at both ends, the incoming
width at the translated port, and the new total. The outgoing width remains directly
available in the old-width array. All addresses below are word addresses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem events_work (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 32 ∧ countProbes (events p m i) = 8 := ⟨rfl, rfl⟩

theorem events_after (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) = update p m i := rfl

set_option maxRecDepth 4096 in
private theorem visit_trace (p : Fin 8 → Word w) (m : Memory w) (i : Word w) (r : Regs w 12) :
    ∃ rs, trace p i visit r m = some (events p m i, rs, update p m i) ∧ rs 0 = i + 1 := by
  simp (config := {decide := true}) [visit, events, update, bundle, destination, trace, Op.effect,
    BinaryOp.eval, Function.update]
  rfl

/-- From zeroed call-local memory the fixed table returns the next source identifier.
Its eight probes cover both ends even for a zero-width wire. -/
theorem visit_native (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 33 (M.program.start i) m [] = some ⟨events p m i, some (i + 1)⟩ := by
  obtain ⟨rs, ht, hr⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate w p
  change execute M.program (1 + visit.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hr]

end CompressorRecords.RefreshRAM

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

/-- The list scan agrees with the abstract concatenation offset in the shrinking kernel. -/
theorem orderedField_mem {A : Type*} {n : ℕ} (order : A ≃ Fin n) (w : A → ℕ) (a : A) :
    (⟨(order a).val, fieldStart order w a, w a⟩ : Field) ∈
      fieldsFrom 0 0 (List.ofFn fun i => w (order.symm i)) := by
  let ws := List.ofFn fun i => w (order.symm i)
  have hi : (order a).val < ws.length := by simp [ws]
  have h := List.getElem_mem (l := fieldsFrom 0 0 ws) (n := (order a).val) (by simpa using hi)
  rw [fieldsFrom_get ws 0 0 _ hi] at h
  simpa [ws, fieldStart, ← Fin.ofFn_take_eq_take_ofFn (order a).isLt.le, List.sum_ofFn,
    Fin.take] using h

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefresh
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directly indexed records of the degree-restoring step

A source bundle specifies the old base arc and the remaining lane. Its numbered segments
are in source-port order. At the destination the incoming slot and translated port index
the same segment. We relate the emitted offset and width records to the bit indices of the
actual refresh kernel, including local diagonal checks and the two copies of the off-diagonal
demand. We also give the endpoint and width tables for the external, expander and dummy slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh

variable {V H L : Type} {D dH d₀ : ℕ} [AddCommGroup H] [AddCommGroup L]
variable (G : LiftedSlots V D (H × L)) (port : H ≃ Fin D) (w : (V × Fin D) × (H × L) → ℕ)

/-- The prefix scan of the widths writes the exact record, also when its interval is empty. -/
theorem segment_in_scan (a : Arc (V × L) D) :
    let r := outgoingRecord G port w a
    (⟨a.2.val, r.offset, r.width⟩ : Field) ∈ fieldsFrom 0 0 (List.ofFn (bundleWidths port w a.1)) :=
  orderedField_mem (Equiv.refl _) (bundleWidths port w a.1) a.2

theorem segment_fits (a : Arc (V × L) D) :
    let r := outgoingRecord G port w a
    r.offset + r.width ≤ ∑ k, bundleWidths port w a.1 k := by
  simpa [List.sum_ofFn] using (fieldsFrom_bounds (segment_in_scan G port w a)).2.2.2

variable (P : SlotGraph (Fin D) dH) (hD : 1 < D) (hd : dH + 1 ≤ d₀)

omit [AddCommGroup H] in
theorem slotRecord_spec (internal : (V × L) → Fin D × Fin dH → ℕ) (p : (V × L) × Fin D)
    (c : RefreshSlot dH d₀) :
    let r := slotRecord G port w P hd internal p c
    r.src = (promotedSites p, refreshSlots hd c) ∧
      (degreeRefresh G P hD hd).actualGraph.target r.src = r.dst ∧
      actualWidths hd port w internal ((r.src.1.1,r.src.2),r.src.1.2) = r.width := by
  rcases p with ⟨⟨v,l⟩,i⟩
  rcases c with k | k | k
  · cases Subsingleton.elim k 0
    refine ⟨rfl, degreeRefresh_external G P hD hd (v,i) l, ?_⟩
    simp [slotRecord, actualWidths, refreshedCoordinates, promotedSites, newWidths]
  · refine ⟨rfl, degreeRefresh_internal G P hD hd v i l k, ?_⟩
    simp [slotRecord, actualWidths, refreshedCoordinates, promotedSites, newWidths]
  · refine ⟨rfl, degreeRefresh_padding G P hD hd v i l k, ?_⟩
    simp [slotRecord, actualWidths, refreshedCoordinates, promotedSites, newWidths]

section Numbered

open BurstRAM BurstRAM.PrivateRAM

theorem numbered_val {B : Type*} {n D : ℕ} (order : B × Fin D ≃ Fin n) (b : B × Fin D) (j : Fin D) :
    (numbered order (b,j)).val = (order b).val * D + j.val := by
  change j.val + D * (order b).val = _
  rw [Nat.mul_comm, Nat.add_comm]

variable {a n bits : ℕ} (X : LiftedSlots V (2 ^ a) (BitWord a × L))
  (order : (V × L) × Fin (2 ^ a) ≃ Fin n)

/-- The numerical destination of a segment uses the bundle number, degree and translated port. -/
theorem translated_index (degree target shift : BurstRAM.Word bits)
    (b : (V × L) × Fin (2 ^ a)) (j : Fin (2 ^ a)) (i : BurstRAM.Word bits)
    (hi : i.val = (numbered order (b,j)).val) (hd : degree.val = 2 ^ a)
    (ht : target.val = (order (bundleTarget X b)).val)
    (hs : shift.val =
      (bitWordFinEquiv a (X.displacement (b.1.1,b.2)).1).val) (hfit : n * 2 ^ a ≤ 2 ^ bits) :
    (target * degree + BinaryOp.bitXor.eval (BinaryOp.mod.eval i degree) shift).val =
      (numbered order (oldPortMatching X (bitWordFinEquiv a) (b,j))).val := by
  have hport : i.val % degree.val = j.val := by
    rw [hi, hd, numbered_val, Nat.mul_add_mod_of_lt j.isLt]
  have hport' : (BinaryOp.mod.eval i degree).val = j.val := by
    change (i.val % degree.val) % _ = _
    rw [hport, Nat.mod_eq_of_lt (j.isLt.trans (hd ▸ degree.isLt))]
  have hxor : (bundlePort X (bitWordFinEquiv a) b j).val =
      j.val ^^^ (bitWordFinEquiv a (X.displacement (b.1.1,b.2)).1).val := by
    rw [bundlePort_apply, bitWordFinEquiv_add_val, Equiv.apply_symm_apply]
  have hrow : (order (bundleTarget X b)).val * 2 ^ a + (bundlePort X (bitWordFinEquiv a) b j).val < 2 ^ bits :=
    (numbered_val order (bundleTarget X b) (bundlePort X (bitWordFinEquiv a) b j) ▸
      (numbered order (bundleTarget X b, bundlePort X (bitWordFinEquiv a) b j)).isLt).trans_le hfit
  have hb (x y : BurstRAM.Word bits) : (BinaryOp.bitXor.eval x y).val = x.val ^^^ y.val :=
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)
  rw [oldPortMatching_apply, numbered_val, Fin.val_add, Fin.val_mul,
    hb, hport', hs, ht, hd, ← hxor, Nat.mod_add_mod, Nat.mod_eq_of_lt hrow]

end Numbered

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete external-bundle pass of Appendix E

The segment scan visits all old actual arc numbers in increasing order. Each bundle's
accumulator is independent. Both endpoint arrays receive the prefix in source order and
the incoming array receives the source's width, including at an empty segment. The scan
runs from zeroed bundle totals and preserves the read-only directory and old widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem LiveBundle.lt {p : Fin 8 → Word w} {n : ℕ} {b : Word w} (h : LiveBundle p n b) : b.val < n := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ((Nat.mod_le _ _).trans (Nat.div_le_self ..)).trans_lt hi

/-- At cursor zero only the old tables and zeroed bundle totals need initialization. -/
theorem AtCursor.start {p : Fin 8 → Word w} {n : ℕ} {A : Input w} {m : Memory w}
    (old : ∀ i : Word w, i.val < n → cell p m 1 i = A.width i)
    (target : ∀ b : Word w, LiveBundle p n b → cell p m 2 b = A.target b)
    (shift : ∀ b : Word w, LiveBundle p n b → cell p m 3 b = A.shift b)
    (totals : ∀ b : Word w, LiveBundle p n b → cell p m 4 b = 0) : AtCursor p n A m 0 :=
  ⟨old, target, shift, totals, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

/-- Under the one-word width bound the two offset cells carry the exact natural prefix. -/
theorem AtCursor.exact {p : Fin 8 → Word w} {n k : ℕ} {A : Input w} {m : Memory w}
    (h : AtCursor p n A m k) (legal : Legal p n A) (hk : k ≤ n) (i : Word w) (hi : i.val < k) :
    (cell p m 5 i).val = prefixTotal p A i.val (bundle p i) ∧
      (cell p m 6 (A.dest p i)).val = prefixTotal p A i.val (bundle p i) ∧
      cell p m 7 (A.dest p i) = A.width i := by
  obtain ⟨out,inc,len⟩ := h.done i hi
  have fit := (Nat.le_add_right _ _).trans_lt (legal.total_lt i (hi.trans_le hk))
  exact ⟨(congrArg Fin.val out).trans (Nat.mod_eq_of_lt fit),
    (congrArg Fin.val inc).trans (Nat.mod_eq_of_lt fit), len⟩

private theorem bundle_le (p : Fin 8 → Word w) (i : Word w) : (bundle p i).val ≤ i.val :=
  (Nat.mod_le _ _).trans (Nat.div_le_self ..)

private theorem destination_at {p : Fin 8 → Word w} {A : Input w} {n k : ℕ} {m : Memory w}
    (h : AtCursor p n A m k) (i : Word w) (hi : i.val < n) : destination p m i = A.dest p i := by
  have hb : LiveBundle p n (bundle p i) := ⟨i,hi,rfl⟩
  change cell p m 2 (bundle p i) * _ + BinaryOp.bitXor.eval _ (cell p m 3 (bundle p i)) = _
  rw [h.target _ hb, h.shift _ hb]
  rfl

private theorem cell_update {p : Fin 8 → Word w} {A : Input w} {n : ℕ} {m : Memory w}
    (reg : Regions p n) (legal : Legal p n A) (i : Word w) (hi : i.val < n)
    (h : AtCursor p n A m i.val) (t : Fin 8) (ht : t ≠ 0) (x : Word w) (hx : x.val < n) :
    let b := bundle p i
    let off : Word w := Fin.ofNat _ (prefixTotal p A i.val b)
    cell p (update p m i) t x =
      if t = 4 ∧ x = b then off + A.width i
      else if t = 7 ∧ x = A.dest p i then A.width i
      else if t = 6 ∧ x = A.dest p i then off
      else if t = 5 ∧ x = i then off else cell p m t x := by
  have hb := (bundle_le p i).trans_lt hi
  have hd := legal.dst_lt i hi
  have hd' := destination_at h i hi
  have h₁ := h.old i hi
  have h₄ := h.totals _ ⟨i,hi,rfl⟩
  dsimp only [cell] at h₁ h₄ ⊢
  simp only [update, hd', h₁, h₄, writeMemory, reg.apart t 4 ht (by decide) x _ hx hb,
    reg.apart t 7 ht (by decide) x _ hx hd, reg.apart t 6 ht (by decide) x _ hx hd,
    reg.apart t 5 ht (by decide) x i hx hi]

/-- A native segment visit preserves the scan invariant. -/
theorem cursor_step {p : Fin 8 → Word w} {A : Input w} {n : ℕ} {m : Memory w}
    (reg : Regions p n) (legal : Legal p n A) (i : Word w) (hi : i.val < n)
    (h : AtCursor p n A m i.val) : AtCursor p n A (update p m i) (i.val+1) := by
  have step := cell_update reg legal i hi h
  have castI : Fin.ofNat (2^w) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  constructor
  · intro j hj; simpa using (step 1 (by decide) j hj).trans (by simpa using h.old j hj)
  · intro j hj; simpa using (step 2 (by decide) j hj.lt).trans (by simpa using h.target j hj)
  · intro j hj; simpa using (step 3 (by decide) j hj.lt).trans (by simpa using h.shift j hj)
  · intro b hb
    rw [step 4 (by decide) b hb.lt]
    by_cases he : b = bundle p i
    · subst b
      simp only [prefixTotal, castI, true_and, ite_true, if_true]
      apply Fin.ext
      simp [Fin.val_add, Fin.ofNat, Nat.mod_add_mod]
    · simpa [prefixTotal, castI, he, Ne.symm he] using h.totals b hb
  · intro j hj
    have hjn : j.val < n := by omega
    have hd := legal.dst_lt j hjn
    rw [step 5 (by decide) j hjn, step 6 (by decide) (A.dest p j) hd, step 7 (by decide) (A.dest p j) hd]
    by_cases he : j = i
    · subst j; simp
    · have hn : A.dest p j ≠ A.dest p i := fun hh => he (legal.dst_inj j i hjn hi hh)
      have hlt : j.val < i.val := by have := Fin.val_ne_of_ne he; omega
      simpa [he, hn] using h.done j hlt

/-- All native calls of the external scan and all records through the resulting cursor. -/
theorem scan_run {p : Fin 8 → Word w} {A : Input w} {n k : ℕ} {m : Memory w}
    (reg : Regions p n) (legal : Legal p n A) (h : AtCursor p n A m k)
    (steps : ℕ) (hb : k + steps ≤ n) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 33 (some (Fin.ofNat (2^w) k)) m (List.replicate steps []) = some rs ∧
      AtCursor p n A (after m (eventLog rs)) (k + steps) ∧
      (∀ addr, outsideScan p n addr → after m (eventLog rs) addr = m addr) ∧ rs.length = steps ∧
      ∀ r ∈ rs, r.events.length = 32 ∧ countProbes r.events = 8 := by
  let M := (template visit 0).instantiate w p
  induction steps generalizing k m with
  | zero => exact ⟨[], rfl, h, fun _ _ => rfl, rfl, by simp⟩
  | succ s ih =>
    let i := Fin.ofNat (2^w) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by have := reg.fits; omega)
    have hi : i.val < n := by omega
    have hn := cursor_step reg legal i hi (hv ▸ h)
    have hn' : i + 1 = Fin.ofNat (2^w) (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', hv, Nat.add_mod_mod]
      rfl
    let r : Report w := ⟨events p m i, some (i+1)⟩
    obtain ⟨rs,hr,hc,frame,hlen,hw⟩ := ih (k := k+1) (hv ▸ hn) (by omega)
    have hm : after m (eventLog (r :: rs)) = after (update p m i) (eventLog rs) := by
      change List.foldl BurstRAM.update m (events p m i ++ eventLog rs) = _
      rw [List.foldl_append]; rfl
    refine ⟨r :: rs, ?_, ?_, ?_, by simp [hlen], ?_⟩
    · change runSegment M.program 33 (some i) m (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, visit_native p m i]
      simp only [M, r, events_after, hn', hr, Option.map_some]
    · simpa [hm, Nat.add_assoc, Nat.add_comm 1 s] using hc
    · intro addr outside
      rw [hm, frame addr outside]
      have hd : (destination p m i).val < n := (destination_at (hv ▸ h) i hi) ▸ legal.dst_lt i hi
      simp only [update, writeMemory, ite_eq_right (outside 4 (by decide) _ ((bundle_le p i).trans_lt hi)),
        ite_eq_right (outside 7 (by decide) _ hd), ite_eq_right (outside 6 (by decide) _ hd),
        ite_eq_right (outside 5 (by decide) _ hi)]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact events_work p m i
      · exact hw q hq

/-- The exact call-plus-probe cost through all visited segments. -/
theorem scan_cost {rs : List (Report w)} (h : ∀ r ∈ rs, countProbes r.events = 8) :
    RAMBuckets.cost (fun r : Report w => countProbes r.events) rs = 9 * rs.length := by
  induction rs with
  | nil => simp [RAMBuckets.cost]
  | cons r rs ih =>
    rw [RAMBuckets.cost, h r (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      List.length_cons, Nat.mul_succ]
    omega

end CompressorRecords.RefreshRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshExternal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External segment arrays on the actual dyadic refresh graph

Starting with the old widths and the translated bundle directory in memory, the native
pass constructs both ends of every external segment. Its row count is the old degree times
the position count. Its offsets agree with the concatenation used by the kernel even when
widths vary arbitrarily between lanes of the same bundle.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh RefreshRAM
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {V L : Type} [AddCommGroup L] {a n bits : ℕ}
variable (X : LiftedSlots V (2 ^ a) (BitWord a × L))
  (ord : (V × L) × Fin (2 ^ a) ≃ Fin n)
  (w : (V × Fin (2 ^ a)) × (BitWord a × L) → ℕ)
  (p : Fin 8 → BurstRAM.Word bits) (A : Input bits)

variable {fit : n * 2 ^ a ≤ 2 ^ bits}

/-- The explicitly decoded table gives a valid directory with room for each concatenation. -/
theorem graphInput_directory (degree : (p 0).val = 2 ^ a)
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) w b j) < 2 ^ bits) :
    Directory X ord w p (graphInput X ord w) fit := by
  constructor
  · exact degree
  · intro e
    have hfit : groupedWidths (bitWordFinEquiv a) w e < 2 ^ bits :=
      (Finset.single_le_sum (s := Finset.univ) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ e.2) (f := bundleWidths (bitWordFinEquiv a) w e.1)).trans_lt (room e.1)
    simp [graphInput, idWord, Nat.mod_eq_of_lt hfit]
  · intro b
    have hlt : (ord (bundleTarget X b)).val < 2 ^ bits := (bundleWord ord fit (bundleTarget X b)).isLt
    simp [graphInput, bundleWord, Nat.mod_eq_of_lt hlt]
  · intro b
    have hlt := (bitWordFinEquiv a (X.displacement (b.1.1,b.2)).1).isLt.trans (degree ▸ (p 0).isLt)
    simp [graphInput, bundleWord, Nat.mod_eq_of_lt hlt]

omit [AddCommGroup L] in
private theorem idWord_surj (i : BurstRAM.Word bits) (hi : i.val < n * 2 ^ a) :
    ∃ e, i = idWord ord fit e := by
  refine ⟨(numbered ord).symm ⟨i.val,hi⟩, Fin.ext ?_⟩
  simp [idWord]

omit [AddCommGroup L] in
private theorem idWord_bundle (hd : (p 0).val = 2 ^ a) (e : DyadicArc V L a) :
    bundle p (idWord ord fit e) = bundleWord ord fit e.1 := by
  apply Fin.ext
  change ((numbered ord e).val / (p 0).val) % _ = _
  rcases e with ⟨b,j⟩
  rw [numbered_val, hd, Nat.mul_comm (ord b).val, Nat.mul_add_div (Nat.two_pow_pos a),
    Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  exact Nat.mod_eq_of_lt (bundleWord ord fit b).isLt

omit [AddCommGroup L] in
/-- Each bundle number names a reachable directory row. Its source segment at port zero
is an actual cursor value in the pass. -/
theorem bundleWord_live (hd : (p 0).val = 2^a) (b : (V × L) × Fin (2^a)) :
    LiveBundle p (n * 2^a) (bundleWord ord fit b) := by
  let j : Fin (2^a) := ⟨0,Nat.two_pow_pos a⟩
  exact ⟨idWord ord fit (b,j), (numbered ord (b,j)).isLt, idWord_bundle ord p hd (b,j)⟩

private theorem idWord_dest (T : Directory X ord w p A fit) (e : DyadicArc V L a) :
    A.dest p (idWord ord fit e) = idWord ord fit (oldPortMatching X (bitWordFinEquiv a) e) := by
  rcases e with ⟨b,j⟩
  apply Fin.ext
  unfold Input.dest
  rw [idWord_bundle ord p T.degree]
  exact translated_index X ord _ _ _ b j _ rfl T.degree (T.target b) (T.shift b) fit

/-- A bundle accumulator sums exactly its own previously visited source ports. -/
theorem prefixTotal_eq (T : Directory X ord w p A fit) (b : (V × L) × Fin (2 ^ a))
    (k : ℕ) (hk : k ≤ n * 2 ^ a) :
    prefixTotal p A k (bundleWord ord fit b) = ∑ j : Fin (2 ^ a),
      if (numbered ord (b,j)).val < k then groupedWidths (bitWordFinEquiv a) w (b,j) else 0 := by
  classical
  induction k with
  | zero => simp [prefixTotal]
  | succ k ih =>
    have hkn : k < n * 2 ^ a := hk
    let e := (numbered ord).symm ⟨k,hkn⟩
    have he : (numbered ord e).val = k := by simp [e]
    have hword : Fin.ofNat (2^bits) k = idWord ord fit e := by
      apply Fin.ext
      change k % 2 ^ bits = (numbered ord e).val
      rw [he, Nat.mod_eq_of_lt (hkn.trans_le fit)]
    have hbij (j : Fin (2^a)) : (numbered ord (b,j)).val = k ↔ (b,j) = e := by
      rw [← he, Fin.val_inj, Equiv.apply_eq_iff_eq]
    have hstep (j : Fin (2^a)) :
        (if (numbered ord (b,j)).val < k+1 then groupedWidths (bitWordFinEquiv a) w (b,j) else 0) =
        (if (numbered ord (b,j)).val < k then groupedWidths (bitWordFinEquiv a) w (b,j) else 0) +
        (if (b,j) = e then groupedWidths (bitWordFinEquiv a) w (b,j) else 0) := by
      simp only [← hbij j]; split_ifs <;> omega
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, prefixTotal, ih (by omega), hword, idWord_bundle ord p T.degree, T.old]
    congr 1
    have hb : bundleWord ord fit e.1 = bundleWord ord fit b ↔ e.1 = b := by
      change Fin.castLE _ (ord e.1) = Fin.castLE _ (ord b) ↔ _
      rw [(Fin.castLE_injective _).eq_iff, ord.injective.eq_iff]
    simp only [hb]
    rcases he' : e with ⟨u,i⟩
    by_cases h : u = b
    · subst u; simp
    · simp [h, Ne.symm h]

private theorem truncated_sum {D : ℕ} (f : Fin D → ℕ) (j : Fin D) :
    (∑ t : Fin D, if t.val < j.val then f t else 0) = ∑ t : Fin j, f (Fin.castLE j.isLt.le t) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij' (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin j))
    (fun t _ => Fin.castLE j.isLt.le t)
  all_goals first | intros; rfl | solve | simp | intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩

/-- The running total at the source segment number equals the exact kernel offset. -/
theorem prefixTotal_offset (T : Directory X ord w p A fit) (e : DyadicArc V L a) :
    prefixTotal p A (idWord ord fit e).val (bundle p (idWord ord fit e)) =
      (outgoingRecord X (bitWordFinEquiv a) w e).offset := by
  rw [idWord_bundle ord p T.degree]
  change prefixTotal p A (numbered ord e).val _ = _
  rw [prefixTotal_eq X ord w p A T _ _ (numbered ord e).isLt.le]
  rcases e with ⟨b,j⟩
  change (∑ t : Fin (2^a), if (numbered ord (b,t)).val < (numbered ord (b,j)).val then _ else 0) = _
  simp_rw [numbered_val, Nat.add_lt_add_iff_left]
  exact truncated_sum _ j

/-- For the actual graph the translated rows are injective. The only numerical width
requirement is that the full concatenation of each bundle fits in a word. -/
theorem directory_legal (T : Directory X ord w p A fit)
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) w b j) < 2 ^ bits) :
    Legal p (n * 2 ^ a) A := by
  constructor
  · intro i hi
    obtain ⟨e,rfl⟩ := idWord_surj ord (fit := fit) i hi
    rw [idWord_dest X ord w p A T]
    exact (numbered ord _).isLt
  · intro i j hi hj h
    obtain ⟨e,rfl⟩ := idWord_surj ord (fit := fit) i hi
    obtain ⟨f,rfl⟩ := idWord_surj ord (fit := fit) j hj
    rw [idWord_dest X ord w p A T, idWord_dest X ord w p A T] at h
    have h' := (numbered ord).injective (Fin.castLE_injective _ h)
    exact congrArg (idWord ord fit) ((oldPortMatching X (bitWordFinEquiv a)).injective h')
  · intro i hi
    obtain ⟨e,rfl⟩ := idWord_surj ord (fit := fit) i hi
    rw [T.old, prefixTotal_offset X ord w p A T]
    exact (segment_fits X (bitWordFinEquiv a) w e).trans_lt (room e.1)

/-- The complete native external pass writes the source and destination records of every
actual old arc, at cost nine per segment including call boundaries. -/
theorem external_pass (T : Directory X ord w p A fit) (regions : Regions p (n * 2 ^ a))
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) w b j) < 2 ^ bits)
    (m : Memory bits) (init : AtCursor p (n * 2 ^ a) A m 0) :
    let M := (template visit 0).instantiate bits p
    ∃ rs, runSegment M.program 33 (some 0) m (List.replicate (n * 2 ^ a) []) = some rs ∧
      RAMBuckets.cost (fun r : Report bits => countProbes r.events) rs = 9 * (n * 2 ^ a) ∧
      AtCursor p (n * 2^a) A (after m (eventLog rs)) (n * 2^a) ∧
      (∀ addr, outsideScan p (n * 2^a) addr → after m (eventLog rs) addr = m addr) ∧
      (∀ b, (cell p (after m (eventLog rs)) 4 (bundleWord ord fit b)).val =
        ∑ j, bundleWidths (bitWordFinEquiv a) w b j) ∧
      ∀ e : DyadicArc V L a,
        let m' := after m (eventLog rs)
        let i := idWord ord fit e
        let j := idWord ord fit (oldPortMatching X (bitWordFinEquiv a) e)
        let r := outgoingRecord X (bitWordFinEquiv a) w e
        (cell p m' 5 i).val = r.offset ∧ (cell p m' 6 j).val = r.offset ∧
          (cell p m' 7 j).val = r.width := by
  have legal := directory_legal X ord w p A T room
  obtain ⟨rs,hr,hc,frame,hl,hwork⟩ := scan_run regions legal init
    (n * 2 ^ a) (by simp)
  refine ⟨rs, hr, (scan_cost (fun r h => (hwork r h).2)).trans (by rw [hl]), by simpa only [Nat.zero_add] using hc, frame, ?_, ?_⟩
  · intro b
    have hbn := bundleWord_live ord p (fit := fit) T.degree b
    rw [hc.totals _ hbn, Nat.zero_add, prefixTotal_eq X ord w p A T _ _ le_rfl]
    simp only [Fin.is_lt, ite_true, if_true, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (room b)
  intro e
  have h := hc.exact legal (by simp) (idWord ord fit e) (by simp [idWord])
  rw [idWord_dest X ord w p A T, prefixTotal_offset X ord w p A T] at h
  exact ⟨h.1, h.2.1, (congrArg Fin.val h.2.2).trans (T.old e)⟩

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshOldWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gathering the old actual widths in source-port order

The old directory stores widths by site and outgoing slot. The degree refresh consumes
a port prefix of the old lane. A scan decodes the bundle, residual lane and port fields,
reads each old slot’s width directly and writes it in source-port order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshGather

open Compression BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem gather_work (p : Fin 4 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 23 ∧ countProbes (events p m i) = 2 := ⟨rfl,rfl⟩

theorem gather_after (p : Fin 4 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) = writeMemory m (p 3 + i) (readWidth p m i) := rfl

private theorem gather_trace (p : Fin 4 → Word w) (m : Memory w) (i : Word w) (regs : Regs w 9) :
    ∃ rs, trace p i gather regs m = some (events p m i, rs, writeMemory m (p 3+i) (readWidth p m i)) ∧
      rs 0 = i + 1 := by
  simp (config := {decide := true}) [gather, trace, Op.effect, BinaryOp.eval, Function.update, events,
    widthAddress, readWidth, oldIndex]
  rfl

/-- A complete native call fetches the named old width, writes the source-ordered width
and returns the next segment number. -/
theorem gather_native (p : Fin 4 → Word w) (m : Memory w) (i : Word w) :
    let M := (template gather 0).instantiate w p
    execute M.program 24 (M.program.start i) m [] = some ⟨events p m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hr⟩ := gather_trace p m i (fun _ => 0)
  let M := (template gather 0).instantiate w p
  change execute M.program (1 + gather.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]; simp [hr]

private theorem gather_step {p : Fin 4 → Word w} {n : ℕ} {old m : Memory w}
    (apart : SourcesDisjoint p n) (i : Word w) (hi : i.val < n) (h : Gathered p old m i.val) :
    Gathered p old (writeMemory m (p 3 + i) (readWidth p m i)) (i.val+1) := by
  have hr : readWidth p m i = readWidth p old i :=
    h.frame _ (fun j hj => apart i j hi (hj.trans hi))
  constructor
  · intro j hj
    by_cases he : i = j
    · subst j; simpa [writeMemory] using hr
    · have hne : (p 3 + j).val ≠ (p 3 + i).val := fun hv => he (add_left_cancel (Fin.ext hv)).symm
      rw [writeMemory, ite_eq_right hne]
      exact h.rows j (by have := Fin.val_ne_of_ne he; omega)
  · intro addr outside
    rw [writeMemory, ite_eq_right (outside i (Nat.lt_succ_self _))]
    exact h.frame addr (fun j hj => outside j (Nat.lt_succ_of_lt hj))

/-- The full native gather pass copies every width and changes only completed output rows. -/
theorem gather_run {p : Fin 4 → Word w} {n k : ℕ} {old m : Memory w}
    (fit : n ≤ 2^w) (apart : SourcesDisjoint p n) (h : Gathered p old m k)
    (steps : ℕ) (hk : k + steps ≤ n) :
    let M := (template gather 0).instantiate w p
    ∃ rs, runSegment M.program 24 (some (Fin.ofNat (2^w) k)) m (List.replicate steps []) = some rs ∧
      Gathered p old (after m (eventLog rs)) (k + steps) ∧ rs.length = steps ∧
      ∀ r ∈ rs, r.events.length = 23 ∧ countProbes r.events = 2 := by
  let M := (template gather 0).instantiate w p
  induction steps generalizing k m with
  | zero => exact ⟨[], rfl, h, rfl, by simp⟩
  | succ s ih =>
    let i := Fin.ofNat (2^w) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by omega)
    have next := gather_step apart i (by omega) (hv ▸ h)
    have hn : i + 1 = Fin.ofNat (2^w) (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', hv, Nat.add_mod_mod]; rfl
    let r : Report w := ⟨events p m i, some (i+1)⟩
    obtain ⟨rs,hr,hc,hl,hw⟩ := ih (k := k+1) (hv ▸ next) (by omega)
    refine ⟨r :: rs, ?_, ?_, by simp [hl], ?_⟩
    · change runSegment M.program 24 (some i) m (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, gather_native p m i]
      simp only [M, r, gather_after, hn, hr, Option.map_some]
    · have he : after m (eventLog (r :: rs)) =
          after (writeMemory m (p 3 + i) (readWidth p m i)) (eventLog rs) := by
        change List.foldl BurstRAM.update m (events p m i ++ eventLog rs) = _
        rw [List.foldl_append]; rfl
      simpa [he, Nat.add_assoc, Nat.add_comm 1 s] using hc
    · intro rep hrep
      rcases List.mem_cons.mp hrep with rfl | hr
      · exact gather_work p m i
      · exact hw rep hr

/-- A segment read reaches the exact old outgoing slot in the unsplit lane numbering. -/
theorem original_lane_index {a g : ℕ} (p : Fin 4 → Word w) (i : Word w) (arc : ℕ)
    (oldLane : BitWord (a+g)) (hd : (p 0).val = 2^a) (hg : (p 1).val = 2^g)
    (hi : i.val = (arc * 2^g + (bitWordFinEquiv g ((splitBitWord a g oldLane).2)).val) * 2^a +
      (bitWordFinEquiv a ((splitBitWord a g oldLane).1)).val)
    : oldIndex (p 0) (p 1) i = Fin.ofNat _
        ((arc / 2^a * 2^(a+g) + (bitWordFinEquiv (a+g) oldLane).val) * 2^a + arc % 2^a) := by
  apply Fin.ext
  rw [splitBitWord_number, pow_add]
  have key := oldIndex_val (p 0) (p 1) i (x := arc)
    (j := (bitWordFinEquiv a ((splitBitWord a g oldLane).1)).val)
    (g := (bitWordFinEquiv g ((splitBitWord a g oldLane).2)).val)
    (by rw [hd]; exact (bitWordFinEquiv a _).isLt) (by rw [hg]; exact (bitWordFinEquiv g _).isLt)
    (by simpa only [hd,hg] using hi)
  rw [key,hd,hg]
  congr 1
  ring

open Refresh (groupedWidths splitWidths)
open PortRefresh

/-- The physical width read by the gather call is precisely the source-port field of the
actual dyadic compression state in the common incidence-directory format. -/
theorem read_state_width {a g n : ℕ} (X : State a (a+g)) (base : X.Base × Fin (2^a) ≃ Fin n)
    (ord : (X.Base × BitWord g) × Fin (2^a) ≃ Fin (n*2^g))
    (ho : ∀ b, (ord b).val = (base (b.1.1,b.2)).val * 2^g + (bitWordFinEquiv g b.1.2).val)
    (p : Fin 4 → Word w) (m : Memory w) (old : HasOldWidths X base p m)
    (hd : (p 0).val = 2^a) (hg : (p 1).val = 2^g) (fit : n*2^g*2^a ≤ 2^w)
    (e : DyadicArc X.Base (BitWord g) a) :
    (readWidth p m (idWord ord fit e)).val = groupedWidths (bitWordFinEquiv a) (splitWidths X) e := by
  obtain ⟨⟨⟨v,g'⟩,s⟩,j⟩ := e
  let lane := (splitBitWord a g).symm ((bitWordFinEquiv a).symm j,g')
  let b := ((v,g'),s)
  let i := idWord ord fit (b,j)
  have hi : i.val = ((base (v,s)).val * 2^g + (bitWordFinEquiv g g').val) * 2^a + j.val := by
    change (numbered ord (b,j)).val = _
    rw [numbered_val, ho]
  have hold := original_lane_index p i (base (v,s)).val lane hd hg
    (by simpa [lane] using hi)
  change (m (p 2 + oldIndex (p 0) (p 1) i).val).val = X.width ((v,s),lane)
  rw [hold]
  exact old (v,s) lane

end CompressorRecords.RefreshGather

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the degree-refresh bundle directory

The degree refresh in Appendix E enumerates bundles by base arc and residual lane.
The base slot table contains the destination arc and the old binary displacement.
One native call unpacks these words, translates the lane, and writes the destination
bundle number, the port shift and the initial concatenation offset.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {V : Type} {a g n bits : ℕ}

theorem bundleOrder_val (g : ℕ) (base : V × Fin (2^a) ≃ Fin n)
    (b : (V × BitWord g) × Fin (2^a)) :
    (bundleOrder g base b).val = (base (b.1.1,b.2)).val * 2^g + (bitWordFinEquiv g b.1.2).val := by
  change (bitWordFinEquiv g b.1.2).val + 2^g * (base (b.1.1,b.2)).val = _
  rw [Nat.mul_comm, Nat.add_comm]

namespace BundleDirectory

variable (X : LiftedSlots V (2^a) (BitWord a × BitWord g)) (base : V × Fin (2^a) ≃ Fin n)
  (p : Fin 8 → Word bits)

theorem events_work (m : Memory bits) (i : Word bits) :
    (events p m i).length = 27 ∧ countProbes (events p m i) = 5 := ⟨rfl,rfl⟩

theorem events_after (m : Memory bits) (i : Word bits) : after m (events p m i) = update p m i := rfl

set_option maxRecDepth 4096 in
private theorem visit_trace (m : Memory bits) (i : Word bits) (rs : Regs bits 9) :
    ∃ out, trace p i visit rs m = some (events p m i, out, update p m i) ∧ out 0 = i + 1 := by
  simp (config := {decide := true}) [visit, events, update, sourceArc, shiftWord, portShift,
    targetWord, cell, RefreshRAM.cell, trace, Op.effect, BinaryOp.eval, Function.update]
  rfl

/-- The actual table executes from its normal entry and advances the persistent bundle cursor. -/
theorem visit_native (m : Memory bits) (i : Word bits) :
    let M := (template visit 0).instantiate bits p
    execute M.program 28 (M.program.start i) m [] = some ⟨events p m i, some (i + 1)⟩ := by
  obtain ⟨out, ht, hret⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate bits p
  change execute M.program (1 + visit.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hret]

/-- The old graph's ordinary binary displacement cell supplies the packed displacement
required by the directory, after splitting the old lane into port and residual coordinates. -/
theorem BaseTables.ofOld (G : LiftedSlots V (2^a) (BitWord (a+g))) (m : Memory bits)
    (hl : (p 0).val = 2^g)
    (ht : ∀ e, (cell p m 1 (Fin.ofNat _ (base e).val)).val = (base (G.base.target e)).val)
    (hs : ∀ e, (cell p m 5 (Fin.ofNat _ (base e).val)).val =
      (bitWordFinEquiv (a+g) (G.displacement e)).val) :
    BaseTables (relane G (splitBitWord a g)) base p m :=
  ⟨hl, ht, fun e => (hs e).trans (splitBitWord_number a g (G.displacement e))⟩

private theorem unpack {x d : Word bits} {hi lo : ℕ} (h : x.val = hi * d.val + lo) (hl : lo < d.val) :
    (BinaryOp.div.eval x d).val = hi ∧ (BinaryOp.mod.eval x d).val = lo := by
  have hd : 0 < d.val := Nat.zero_lt_of_lt hl
  have hq : x.val / d.val = hi := by
    rw [h, Nat.mul_comm hi, Nat.mul_add_div hd, Nat.div_eq_of_lt hl, Nat.add_zero]
  have hr : x.val % d.val = lo := by rw [h, Nat.mul_add_mod_of_lt hl]
  exact ⟨(Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)).trans hq,
    (Nat.mod_eq_of_lt ((Nat.mod_lt _ hd).trans d.isLt)).trans hr⟩

/-- Decoding an actual source bundle yields precisely its translated target and port shift. -/
theorem translated_row (m : Memory bits) (rep : BaseTables X base p m) (fit : n * 2^g ≤ 2^bits)
    (b : (V × BitWord g) × Fin (2^a)) (i : Word bits) (hi : i.val = (bundleOrder g base b).val) :
    (targetWord p m i).val = (bundleOrder g base (bundleTarget X b)).val ∧
    (portShift p m i).val = (bitWordFinEquiv a (X.displacement (b.1.1,b.2)).1).val := by
  obtain ⟨⟨x,l⟩,j⟩ := b
  let e := (x,j)
  have hs := unpack (d := p 0) (x := i) (by simpa only [rep.lanes, bundleOrder_val] using hi)
    (by simpa only [rep.lanes] using (bitWordFinEquiv g l).isLt)
  have he : sourceArc p i = Fin.ofNat _ (base e).val := by
    apply Fin.ext
    exact hs.1.trans (Nat.mod_eq_of_lt (hs.1 ▸ (sourceArc p i).isLt)).symm
  have sh : (shiftWord p m i).val =
      (bitWordFinEquiv a (X.displacement e).1).val * (p 0).val +
        (bitWordFinEquiv g (X.displacement e).2).val := by
    rw [shiftWord, he, rep.displacement, rep.lanes]
  have ds := unpack sh (by simpa only [rep.lanes] using (bitWordFinEquiv g (X.displacement e).2).isLt)
  refine ⟨?_,ds.1⟩
  have hx (u v : Word bits) : (BinaryOp.bitXor.eval u v).val = u.val ^^^ v.val :=
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow u.isLt v.isLt)
  have ht := (bundleOrder g base (bundleTarget X ((x,l),j))).isLt.trans_le fit
  rw [bundleTarget_apply, bundleOrder_val, bitWordFinEquiv_add_val] at ht ⊢
  rw [targetWord, Fin.val_add, Fin.val_mul, he, rep.target, hx, hs.2, ds.2, rep.lanes,
    Nat.mod_add_mod, Nat.mod_eq_of_lt ht]

private theorem cell_update {lanes : ℕ} (layout : Layout p n lanes) (m : Memory bits)
    (i : Word bits) (hi : i.val < n * lanes) (t : Fin 8) (x : Word bits)
    (ht₁ : 1 ≤ t.val) (ht₅ : t.val ≤ 5) (hx : x.val < (if t = 1 ∨ t = 5 then n else n * lanes)) :
    cell p (update p m i) t x =
      if t = 4 ∧ x = i then 0 else if t = 3 ∧ x = i then portShift p m i
      else if t = 2 ∧ x = i then targetWord p m i else cell p m t x := by
  simp only [update, cell, RefreshRAM.cell, writeMemory,
    layout.apart t 4 x i ht₁ ht₅ (by decide) (by decide) hx hi,
    layout.apart t 3 x i ht₁ ht₅ (by decide) (by decide) hx hi,
    layout.apart t 2 x i ht₁ ht₅ (by decide) (by decide) hx hi]

private theorem step (layout : Layout p n (2^g)) (m : Memory bits) (i : Word bits)
    (hi : i.val < n * 2^g) (cur : Prefix X base p m i.val) :
    Prefix X base p (update p m i) (i.val+1) := by
  have cellEq := cell_update p layout m i hi
  have hbase (e : V × Fin (2^a)) : (Fin.ofNat (2^bits) (base e).val).val < n :=
    (Nat.mod_le ..).trans_lt (base e).isLt
  constructor
  · refine ⟨cur.inputs.lanes, fun e => ?_, fun e => ?_⟩
    · rw [cellEq 1 _ (by decide) (by decide) (by simpa using hbase e)]
      simpa using cur.inputs.target e
    · rw [cellEq 5 _ (by decide) (by decide) (by simpa using hbase e)]
      simpa using cur.inputs.displacement e
  · intro b hb
    let j := Fin.ofNat (2^bits) (bundleOrder g base b).val
    have hj : j.val = (bundleOrder g base b).val := Nat.mod_eq_of_lt ((bundleOrder g base b).isLt.trans_le layout.fits)
    have hjn : j.val < n * 2^g := hj ▸ (bundleOrder g base b).isLt
    change (cell p _ 2 j).val = _ ∧ (cell p _ 3 j).val = _ ∧ cell p _ 4 j = 0
    rw [cellEq 2 j (by decide) (by decide) (by simpa using hjn),
        cellEq 3 j (by decide) (by decide) (by simpa using hjn),
        cellEq 4 j (by decide) (by decide) (by simpa using hjn)]
    by_cases hji : j = i
    · have correct := translated_row X base p m cur.inputs layout.fits b i (hji ▸ hj)
      simpa [hji] using correct
    · have hne : j.val ≠ i.val := Fin.val_ne_of_ne hji
      simp [hji]; exact cur.rows b (by omega)

/-- The native scan from an arbitrary prefix extends that prefix by its call count.
Memory outside the output rows through the final cursor keeps its incoming value. -/
theorem scan_run (layout : Layout p n (2^g)) (m : Memory bits) (k calls : ℕ)
    (cur : Prefix X base p m k) (room : k + calls ≤ n * 2^g) :
    let M := (template visit 0).instantiate bits p
    ∃ rs, runSegment M.program 28 (some (Fin.ofNat (2^bits) k)) m (List.replicate calls []) = some rs ∧
      Prefix X base p (after m (eventLog rs)) (k + calls) ∧
      (∀ z, Outside p (k + calls) z → after m (eventLog rs) z = m z) ∧
      rs.length = calls ∧ ∀ r ∈ rs, r.events.length = 27 ∧ countProbes r.events = 5 := by
  let M := (template visit 0).instantiate bits p
  induction calls generalizing m k with
  | zero => exact ⟨[], rfl, cur, fun _ _ => rfl, rfl, by simp⟩
  | succ s ih =>
    let i := Fin.ofNat (2^bits) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by have := layout.fits; omega)
    have hi : i.val < n * 2^g := by omega
    have next := step X base p layout m i hi (hv ▸ cur)
    have hnext : i + 1 = Fin.ofNat (2^bits) (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', hv, Nat.add_mod_mod]
      rfl
    let r : Report bits := ⟨events p m i, some (i+1)⟩
    obtain ⟨rs,run,rows,frame,hl,hw⟩ := ih (update p m i) (k+1) (hv ▸ next) (by omega)
    have hm : after m (eventLog (r :: rs)) = after (update p m i) (eventLog rs) := by
      change List.foldl BurstRAM.update m (events p m i ++ eventLog rs) = _
      rw [List.foldl_append]; rfl
    refine ⟨r :: rs, ?_, ?_, ?_, by simp [hl], ?_⟩
    · change runSegment M.program 28 (some i) m (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, visit_native p m i]
      simp only [M, r, events_after, hnext, run, Option.map_some]
    · simpa [hm, Nat.add_assoc, Nat.add_comm 1 s] using rows
    · intro z hz
      rw [hm, frame z (by simpa only [Nat.add_assoc, Nat.add_comm 1 s] using hz)]
      obtain ⟨h₂,h₃,h₄⟩ := hz i (by omega)
      simp [update, writeMemory, h₂, h₃, h₄]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact events_work p m i
      · exact hw q hq

private theorem pass_cost {rs : List (Report bits)} (hw : ∀ r ∈ rs, countProbes r.events = 5) :
    RAMBuckets.cost (fun r : Report bits => countProbes r.events) rs = 6 * rs.length := by
  induction rs with
  | nil => simp [RAMBuckets.cost]
  | cons r rs ih =>
    rw [RAMBuckets.cost, hw r (List.mem_cons_self ..), ih (fun q h => hw q (List.mem_cons_of_mem _ h)),
      List.length_cons, Nat.mul_succ]
    omega

/-- Complete directory initialization from the old base slot tables. It costs six calls
plus probes per bundle and writes only the target, shift and total arrays. -/
theorem directory_pass (layout : Layout p n (2^g)) (m : Memory bits) (old : BaseTables X base p m) :
    let M := (template visit 0).instantiate bits p
    ∃ rs, runSegment M.program 28 (some 0) m (List.replicate (n * 2^g) []) = some rs ∧
      Prefix X base p (after m (eventLog rs)) (n * 2^g) ∧
      (∀ z, Outside p (n * 2^g) z → after m (eventLog rs) z = m z) ∧
      RAMBuckets.cost (fun r : Report bits => countProbes r.events) rs = 6 * (n * 2^g) ∧
      rs.length = n * 2^g ∧ ∀ r ∈ rs, r.events.length = 27 ∧ countProbes r.events = 5 := by
  have init : Prefix X base p m 0 := ⟨old, fun b h => ((bundleOrder g base b).val.not_lt_zero h).elim⟩
  obtain ⟨rs,run,rows,frame,hl,hw⟩ := scan_run X base p layout m 0 (n * 2^g) init (by simp)
  exact ⟨rs,run,by simpa using rows,by simpa using frame,
    (pass_cost (fun r h => (hw r h).2)).trans (by rw [hl]),hl,hw⟩

/-- Every bundle read by a live source segment is inside the constructed directory. -/
theorem liveBundle_lt (q : Fin 8 → Word bits) (hd : (q 0).val = 2^a) {b : Word bits}
    (live : RefreshRAM.LiveBundle q (n * 2^g * 2^a) b) : b.val < n * 2^g := by
  obtain ⟨i,hi,rfl⟩ := live
  change (i.val / (q 0).val) % (2^bits) < n * 2^g
  exact (Nat.mod_le ..).trans_lt (hd ▸ (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr hi)

/-- The constructed directory and gathered widths give exactly the initial state of the
external segment scan. Only totals at live bundle numbers need initialization. -/
theorem Prefix.external_start (q : Fin 8 → Word bits) (m : Memory bits)
    (w : (V × Fin (2^a)) × (BitWord a × BitWord g) → ℕ)
    (done : Prefix X base p m (n * 2^g)) (hd : (q 0).val = 2^a)
    (targetBase : q 2 = p 2) (shiftBase : q 3 = p 3) (totalBase : q 4 = p 4)
    (old : ∀ i : Word bits, i.val < n * 2^g * 2^a →
      cell q m 1 i = (graphInput X (bundleOrder g base) w).width i) :
    RefreshRAM.AtCursor q (n * 2^g * 2^a) (graphInput X (bundleOrder g base) w) m 0 := by
  let ord := bundleOrder g base
  have rows (i : Word bits) (live : RefreshRAM.LiveBundle q (n * 2^g * 2^a) i) :
      cell q m 2 i = (graphInput X ord w).target i ∧
        cell q m 3 i = (graphInput X ord w).shift i ∧ cell q m 4 i = 0 := by
    have hi := liveBundle_lt q hd live
    let b := ord.symm ⟨i.val,hi⟩
    have hid : (ord b).val = i.val := congrArg Fin.val (ord.apply_symm_apply ⟨i.val,hi⟩)
    have hiw : Fin.ofNat (2^bits) (ord b).val = i := by rw [hid]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    obtain ⟨target, shift, total⟩ := done.rows b (ord b).isLt
    change (cell p m 2 (Fin.ofNat _ (ord b).val)).val = (ord (bundleTarget X b)).val at target
    change (cell p m 3 (Fin.ofNat _ (ord b).val)).val = _ at shift
    change cell p m 4 (Fin.ofNat _ (ord b).val) = 0 at total
    rw [hiw] at target shift total
    change m (q 2+i).val = _ ∧ m (q 3+i).val = _ ∧ m (q 4+i).val = 0
    rw [targetBase, shiftBase, totalBase]
    simp only [graphInput, dite_eq_left hi]
    exact ⟨Fin.ext (target.trans ((Nat.mod_eq_of_lt (target ▸ (cell p m 2 i).isLt)).symm)),
      Fin.ext (shift.trans ((Nat.mod_eq_of_lt (shift ▸ (cell p m 3 i).isLt)).symm)), total⟩
  exact RefreshRAM.AtCursor.start old (fun i live => (rows i live).1) (fun i live => (rows i live).2.1)
    (fun i live => (rows i live).2.2)

end BundleDirectory
end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshNewSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native writes of the refreshed endpoint and width tables

Each visit takes a bundle (new site) number as its persistent cursor. The bundle
order is old base vertex, port, residual lane. At a fixed local slot, one call
writes the translated incoming identifier, the inverse link and the actual
width. The expander's two fixed columns are indexed by port and expander slot.
The selected supply widths are indexed by the full site and expander slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.NewSlots

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.Refresh Compression.DegreeRefresh

variable {bits : ℕ}

theorem events_work (kind : Kind) (p : Public bits) (m : Memory bits) (b : W bits) :
    (events kind p m b).length = (match kind with | .external => 21 | .expander => 45 | .padding => 35) ∧
    countProbes (events kind p m b) = (match kind with | .external => 5 | .expander => 6 | .padding => 3) := by
  cases kind <;> simp [events, countProbes, ticks]

theorem events_after (kind : Kind) (p : Public bits) (m : Memory bits) (b : W bits) :
    after m (events kind p m b) = (row kind p m b).update p m := by
  cases kind <;> rfl

set_option maxRecDepth 8192 in
private theorem code_trace (kind : Kind) (p : Public bits) (m : Memory bits)
    (b : W bits) (regs : Regs bits 12) :
    ∃ rs, trace p b (code kind) regs m =
      some (events kind p m b, rs, (row kind p m b).update p m) ∧ rs 0 = b + 1 := by
  cases kind <;>
    simp (config := {decide := true}) [code, prepare, decode, restore, trace, Op.effect,
      row, Row.update, events, ticks, BinaryOp.eval, Function.update] <;> repeat' constructor

/-- One native call from fresh private memory, including its full event sequence. -/
theorem native (kind : Kind) (p : Public bits) (m : Memory bits) (b : W bits) :
    let M := (template (code kind) 0).instantiate bits p
    execute M.program (1 + (code kind).length) (M.program.start b) m [] =
      some ⟨events kind p m b, some (b + 1)⟩ := by
  obtain ⟨rs, ht, hr⟩ := code_trace kind p m b (fun _ => 0)
  let M := (template (code kind) 0).instantiate bits p
  change execute M.program (1 + (code kind).length) ⟨M.entry,b,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hr]

section Graph

variable {V H L : Type} {n r D dH d₀ : ℕ}
variable (vertices : V ≃ Fin n) (lanes : L ≃ Fin r)

theorem sites_val (s : (V × L) × Fin D) :
    (sites vertices lanes s).val =
      ((vertices s.1.1).val * D + s.2.val) * r + (lanes s.1.2).val := by
  change (lanes s.1.2).val + r * (s.2.val + D * (vertices s.1.1).val) = _
  ring

theorem arcs_val (s : (V × L) × Fin D) (k : Fin d₀) :
    (arcs vertices lanes (promotedSites s,k)).val = (sites vertices lanes s).val * d₀ + k.val := by
  change k.val + d₀ * (sites vertices lanes s).val = _
  ring

private theorem add_word (a b : ℕ) : word a + word b = word (bits := bits) (a+b) :=
  Fin.ext (Nat.add_mod a b (2 ^ bits)).symm

private theorem mul_word (a b : ℕ) : word a * word b = word (bits := bits) (a*b) :=
  Fin.ext (Nat.mul_mod a b (2 ^ bits)).symm

private theorem unit_word (a : ℕ) : word a + 1 = word (bits := bits) (a+1) := add_word a 1

private theorem asWord (x : W bits) : x = word x.val :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt).symm

private theorem div_mod_pack (x stride : W bits) {q d u : ℕ}
    (h : x.val = q * d + u) (hs : stride.val = d) (hu : u < d) :
    BinaryOp.div.eval x stride = word q ∧ BinaryOp.mod.eval x stride = word u := by
  have hd : 0 < d := Nat.zero_lt_of_lt hu
  constructor <;> apply Fin.ext
  · change (x.val / stride.val) % _ = q % _
    rw [h, hs, Nat.mul_comm q, Nat.mul_add_div hd, Nat.div_eq_of_lt hu, Nat.add_zero]
  · change (x.val % stride.val) % _ = u % _
    rw [h, hs, Nat.mul_add_mod_of_lt hu]

variable {p : Public bits} {m : Memory bits}
variable (hD : 1 < D) (hd : dH + 1 ≤ d₀) (dim : Dimensions p n D r dH d₀)

include hd dim in
private theorem decode_exact (s : (V × L) × Fin D) :
    let b := word (bits := bits) (sites vertices lanes s).val
    let base := BinaryOp.div.eval b (p 3)
    BinaryOp.div.eval base (p 0) = word (vertices s.1.1).val ∧
      BinaryOp.mod.eval base (p 0) = word s.2.val ∧
      BinaryOp.mod.eval b (p 3) = word (lanes s.1.2).val := by
  let v := (vertices s.1.1).val
  let l := (lanes s.1.2).val
  have hl : l < r := (lanes s.1.2).isLt
  have hfit := (sites vertices lanes s).isLt.trans_le
    ((Nat.le_mul_of_pos_right (n*D*r) (by omega : 0 < d₀)).trans dim.fits)
  have hq : v * D + s.2.val < 2 ^ bits := by
    have hle := Nat.le_mul_of_pos_right (v * D + s.2.val) (Nat.zero_lt_of_lt hl)
    rw [sites_val] at hfit
    dsimp [v] at hle ⊢
    omega
  have hval : (word (bits := bits) (sites vertices lanes s).val).val = (v * D + s.2.val) * r + l :=
    (Nat.mod_eq_of_lt hfit).trans (sites_val vertices lanes s)
  obtain ⟨hb,hlane⟩ := div_mod_pack _ _ hval dim.lanes hl
  obtain ⟨hv,hj⟩ := div_mod_pack (word (bits := bits) (v * D + s.2.val)) (p 0)
    (Nat.mod_eq_of_lt hq) dim.ports s.2.isLt
  exact ⟨hb ▸ hv, hb ▸ hj, hlane⟩

private theorem extNumber (hd : dH + 1 ≤ d₀) :
    (refreshSlots hd (.inl 0)).val = 0 := rfl

private theorem expNumber (hd : dH + 1 ≤ d₀) (k : Fin dH) :
    (refreshSlots hd (.inr (.inl k))).val = k.val + 1 := by
  change 1 + k.val = k.val + 1
  omega

private theorem padNumber (hd : dH + 1 ≤ d₀) (k : Fin (d₀-(dH+1))) :
    (refreshSlots hd (.inr (.inr k))).val = dH + k.val + 1 := by
  change 1 + (dH + k.val) = _
  omega

private theorem rotate_word (j : Fin D) (degree : W bits) (hdeg : degree.val = D) :
    BinaryOp.mod.eval (word j.val + 1) degree = word (finRotate D j).val := by
  have room := hdeg ▸ degree.isLt
  have hj : j.val + 1 < 2 ^ bits := (Nat.succ_le_of_lt j.isLt).trans_lt room
  let := j.neZero
  apply Fin.ext
  change ((word j.val + 1 : W bits).val % degree.val) % _ = (finRotate D j).val % _
  rw [unit_word, show (word (bits := bits) (j.val+1)).val = j.val+1 from Nat.mod_eq_of_lt hj, hdeg,
    finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem represents_of_words {s : Row bits} {record : NewSlot V L D d₀}
    (src : s.src = word (arcs vertices lanes record.src).val)
    (dst : s.dst = word (arcs vertices lanes record.dst).val) (width : s.width.val = record.width)
    (fit : n * D * r * d₀ ≤ 2 ^ bits) : Represents vertices lanes s record := by
  rw [Represents,src,dst]
  exact ⟨Nat.mod_eq_of_lt ((arcs vertices lanes record.src).isLt.trans_le fit),
    Nat.mod_eq_of_lt ((arcs vertices lanes record.dst).isLt.trans_le fit), width⟩

variable [AddCommGroup L] (G : LiftedSlots V D (H × L)) (port : H ≃ Fin D)
  (width : (V × Fin D) × (H × L) → ℕ) (P : SlotGraph (Fin D) dH)
  (internal : V × L → Fin D × Fin dH → ℕ)

include dim

/-- The translated target directory and the computed prefix total are the two
input words of the external-slot visit. -/
theorem external_record (s : (V × L) × Fin D)
    (target : (m (p 5 + word (sites vertices lanes s).val).val).val = (sites vertices lanes (bundleTarget G s)).val)
    (total : (m (p 6 + word (sites vertices lanes s).val).val).val = ∑ j, bundleWidths port width s j) :
    Represents vertices lanes (row .external p m (word (sites vertices lanes s).val))
      (slotRecord G port width P hd internal s (.inl 0)) := by
  have hg := (asWord (p 2)).trans (congrArg word dim.degree)
  have ht := (asWord (m (p 5 + word (sites vertices lanes s).val).val)).trans (congrArg word target)
  apply represents_of_words vertices lanes _ _ total dim.fits
  · simp only [row,slotRecord,arcs_val,extNumber,Nat.add_zero,hg,mul_word]
  · simp only [row,slotRecord,arcs_val,extNumber,Nat.add_zero,ht,hg,mul_word]

/-- A RAM visit reads the matching reverse port and reverse slot from the fixed
expander, and the selected width from the current term's supply table. -/
theorem expander_record (s : (V × L) × Fin D) (k : Fin dH) (hk : (p 4).val = k.val)
    (t : (m (p 7 + word (s.2.val * dH + k.val)).val).val = (P.target (s.2,k)).1.val)
    (u : (m (p 8 + word (s.2.val * dH + k.val)).val).val = (P.target (s.2,k)).2.val)
    (supply : (m (p 9 + word ((sites vertices lanes s).val * dH + k.val)).val).val = internal s.1 (s.2,k)) :
    Represents vertices lanes (row .expander p m (word (sites vertices lanes s).val))
      (slotRecord G port width P hd internal s (.inr (.inl k))) := by
  obtain ⟨hv,hj,hl⟩ := decode_exact vertices lanes hd dim s
  have h0 := (asWord (p 0)).trans (congrArg word dim.ports)
  have h1 := (asWord (p 1)).trans (congrArg word dim.expander)
  have h2 := (asWord (p 2)).trans (congrArg word dim.degree)
  have h3 := (asWord (p 3)).trans (congrArg word dim.lanes)
  have h4 := (asWord (p 4)).trans (congrArg word hk)
  have ht := (asWord (m (p 7 + word (s.2.val * dH + k.val)).val)).trans (congrArg word t)
  have hu := (asWord (m (p 8 + word (s.2.val * dH + k.val)).val)).trans (congrArg word u)
  apply represents_of_words vertices lanes _ _ _ dim.fits
  · simp only [row,slotRecord,arcs_val,expNumber,h2,h4,unit_word,mul_word,add_word]
  · simp only [row,slotRecord,arcs_val,expNumber,hv,hj,hl]
    simp only [h0,h1,h2,h3,h4,mul_word,add_word,ht,hu,unit_word,sites_val]
  · simpa only [row,slotRecord,h1,h4,mul_word,add_word] using supply

/-- Padding preserves the local copy number, advances the port modulo the old
degree at the same vertex and lane, and emits the zero-width row. -/
theorem padding_record (s : (V × L) × Fin D) (k : Fin (d₀-(dH+1))) (hk : (p 4).val = k.val) :
    Represents vertices lanes (row .padding p m (word (sites vertices lanes s).val))
      (slotRecord G port width P hd internal s (.inr (.inr k))) := by
  obtain ⟨hv,hj,hl⟩ := decode_exact vertices lanes hd dim s
  have h0 := (asWord (p 0)).trans (congrArg word dim.ports)
  have h1 := (asWord (p 1)).trans (congrArg word dim.expander)
  have h2 := (asWord (p 2)).trans (congrArg word dim.degree)
  have h3 := (asWord (p 3)).trans (congrArg word dim.lanes)
  have h4 := (asWord (p 4)).trans (congrArg word hk)
  have hrot := rotate_word s.2 (p 0) dim.ports
  apply represents_of_words vertices lanes _ _ rfl dim.fits
  · simp only [row,slotRecord,arcs_val,padNumber,h1,h2,h4,mul_word,add_word,unit_word]
  · simp only [row,slotRecord,arcs_val,padNumber,hv,hj,hl,hrot]
    simp only [h0,h1,h2,h3,h4,mul_word,add_word,unit_word,sites_val]

omit dim

/-- The identifiers stored by any of the three verified visits give precisely
the actual matching and width, including the incoming slot number. -/
theorem actual_record (s : (V × L) × Fin D) (k : RefreshSlot dH d₀) (out : Row bits)
    (ok : Represents vertices lanes out (slotRecord G port width P hd internal s k)) :
    let src := (promotedSites s, refreshSlots hd k)
    out.src.val = (arcs vertices lanes src).val ∧
      out.dst.val = (arcs vertices lanes ((degreeRefresh G P hD hd).actualGraph.target src)).val ∧
      out.width.val = actualWidths hd port width internal ((src.1.1,src.2),src.1.2) := by
  obtain ⟨hs,ht,hw⟩ := slotRecord_spec G port width P hD hd internal s k
  obtain ⟨ha,hb,hc⟩ := ok
  rw [hs] at ha ht hw
  exact ⟨ha,hb.trans (congrArg (fun x => (arcs vertices lanes x).val) ht.symm),hc.trans hw.symm⟩

open MotifGrid MotifBlocks MotifConversion SpectralGeometry

end Graph


private theorem row_congr (kind : Kind) (p : Public bits) (b : W bits) {m ref : Memory bits}
    (reads : ∀ a ∈ inputs kind p b, m a.val = ref a.val) : row kind p m b = row kind p ref b := by
  cases kind <;> simp [inputs] at reads
  · simp only [row,reads.1,reads.2]
  · simp only [row,reads.1,reads.2.1,reads.2.2]
  · rfl

private theorem update_miss (s : Row bits) (p : Public bits) (m : Memory bits) (a : ℕ)
    (miss : ∀ c, a ≠ (s.address p c).val) : s.update p m a = m a := by
  have ho := miss .outgoing
  have hi := miss .incoming
  have hw := miss .width
  simp only [Row.address] at ho hi hw
  simp [Row.update,writeMemory,ho,hi,hw]

private theorem update_hit (s : Row bits) (p : Public bits) (m : Memory bits)
    (inj : Function.Injective (s.address p)) (c : Column) :
    s.update p m (s.address p c).val = s.value c := by
  have oi : s.address p .outgoing ≠ s.address p .incoming := fun h => Column.noConfusion (inj h)
  have ow : s.address p .outgoing ≠ s.address p .width := fun h => Column.noConfusion (inj h)
  have iw : s.address p .incoming ≠ s.address p .width := fun h => Column.noConfusion (inj h)
  simp only [Row.address] at oi ow iw
  cases c <;> simp [Row.address,Row.value,Row.update,writeMemory,Fin.val_inj,oi,ow,iw]

section Pass

variable {N : ℕ} (kind : Kind) (p : Public bits) (ref : Memory bits)

private theorem prefix_step (L : PassLayout kind p ref N) {m : Memory bits} {k : ℕ}
    (cur : Prefix kind p ref N m k) (hk : k < N) :
    Prefix kind p ref N ((row kind p m (word k)).update p m) (k+1) := by
  let j : Fin N := ⟨k,hk⟩
  have same : row kind p m (word k) = expected kind p ref j := by
    apply row_congr
    intro a ha
    exact cur.frame a.val (fun i _ c he => L.reads j i c a ha (Fin.ext he))
  rw [same]
  constructor
  · intro i hi c
    by_cases eq : i = j
    · subst i
      exact update_hit _ p m (fun c d h => (L.writes j j c d h).2) c
    · have ne : i.val ≠ k := fun h => eq (Fin.ext h)
      rw [update_miss _ p m _ (fun d h => eq (L.writes i j c d (Fin.ext h)).1)]
      exact cur.rows i (by omega) c
  · intro a ha
    rw [update_miss _ p m _ (ha j (Nat.lt_succ_self k))]
    exact cur.frame a (fun i hi => ha i (hi.trans (Nat.lt_succ_self k)))

/-- Summing the full-pass costs over the numbered local slots counts each
expander and each padding copy separately. -/
theorem slot_cost {dH d₀ : ℕ} (hd : dH+1 ≤ d₀) (N : ℕ) :
    ∑ k : Fin d₀, (1 + probeCount (kindOf ((refreshSlots hd).symm k))) * N =
      (6 + 7*dH + 4*(d₀-(dH+1))) * N := by
  rw [← (refreshSlots hd).sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,kindOf,probeCount,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

/-- All calls for one fixed local slot, starting at any already completed prefix. -/
theorem scan_run (layout : PassLayout kind p ref N) (m : Memory bits) (k calls : ℕ)
    (cur : Prefix kind p ref N m k) (room : k + calls ≤ N) :
    let M := (template (code kind) 0).instantiate bits p
    ∃ rs, runSegment M.program (1 + (code kind).length) (some (word k)) m (List.replicate calls []) = some rs ∧
      Prefix kind p ref N (after m (eventLog rs)) (k + calls) ∧ rs.length = calls ∧
      RAMBuckets.cost (fun r : Report bits => countProbes r.events) rs = (1 + probeCount kind) * calls := by
  let M := (template (code kind) 0).instantiate bits p
  induction calls generalizing k m with
  | zero => exact ⟨[],rfl,cur,rfl,by simp [RAMBuckets.cost]⟩
  | succ t ih =>
    let i := word (bits := bits) k
    let r : Report bits := ⟨events kind p m i, some (i+1)⟩
    have next := prefix_step kind p ref layout cur (by omega)
    obtain ⟨rs,hr,hc,hl,hw⟩ := ih _ (k+1) next (by omega)
    have hm : after m (eventLog (r :: rs)) = after ((row kind p m i).update p m) (eventLog rs) := by
      change List.foldl BurstRAM.update m (events kind p m i ++ eventLog rs) = _
      rw [List.foldl_append]
      change after (after m (events kind p m i)) (eventLog rs) = _
      rw [events_after]
    refine ⟨r :: rs, ?_, ?_, by simp [hl], ?_⟩
    · change runSegment M.program _ (some i) m (List.replicate (t+1) []) = _
      rw [List.replicate_succ,runSegment,native]
      simp only [M,r,i,events_after,unit_word,hr,Option.map_some]
    · simpa only [hm,Nat.add_assoc,Nat.add_comm 1 t] using hc
    · have hprobe : countProbes r.events = probeCount kind := (events_work kind p m i).2
      rw [RAMBuckets.cost,hprobe,hw,Nat.mul_succ,Nat.add_comm]

/-- From arbitrary initial memory, one complete native pass produces all
forward and inverse links and widths for its slot and preserves every other
cell. This costs six, seven or four per site, according to the slot class. -/
theorem full_pass (layout : PassLayout kind p ref N) :
    let M := (template (code kind) 0).instantiate bits p
    ∃ rs, runSegment M.program (1 + (code kind).length) (some 0) ref (List.replicate N []) = some rs ∧
      Prefix kind p ref N (after ref (eventLog rs)) N ∧ rs.length = N ∧
      RAMBuckets.cost (fun r : Report bits => countProbes r.events) rs = (1 + probeCount kind) * N := by
  have zero : word (bits := bits) 0 = 0 := Fin.ext (by simp [word])
  simpa only [Nat.zero_add,zero] using scan_run kind p ref layout ref 0 N
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩ (by simp)

end Pass


end CompressorRecords.PortRefresh.NewSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAllSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# All actual incidence columns of a degree refresh

In increasing local-slot order, each native table visits all the new sites.
The scans share external memory. The incoming link is indexed by the target
half-slot, which can have a different local number on an expander arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.AllSlots

open BurstRAM PrimedStackRAM NewSlots
open Compression Compression.Refresh Compression.DegreeRefresh

variable {bits d N : ℕ}

section Sequence

variable (kind : Fin d → Kind) (pub : Fin d → Public bits)

variable (ref : Memory bits)

private theorem sameEntry {m : Memory bits} (h : Reads kind pub ref m N) (k : Fin d) (i : Fin N) :
    entry kind pub m k i = entry kind pub ref k i := by
  have ha := h k i
  change row (kind k) (pub k) m (word i.val) = row (kind k) (pub k) ref (word i.val)
  generalize hb : word (bits := bits) i.val = b at ha ⊢
  cases hk : kind k <;> simp [hk,inputs] at ha
  · simp only [row,ha.1,ha.2]
  · simp only [row,ha.1,ha.2.1,ha.2.2]
  · rfl

/-- Any list of local-slot passes, including repeated slots, executes against
one set of physical inputs and writes exactly the indicated rows. -/
theorem runList (layout : Layout kind pub ref N) (ks : List (Fin d)) (m : Memory bits)
    (read : Reads kind pub ref m N) :
    ∃ rs, Runs kind pub N ks m rs ∧ Completed kind pub ref m (after m (eventLog rs)) ks N ∧
      RAMBuckets.cost Report.probes rs = (ks.map fun k => (1 + probeCount (kind k)) * N).sum := by
  induction ks generalizing m with
  | nil => exact ⟨[], .nil _, ⟨by simp, fun _ _ => rfl⟩, rfl⟩
  | cons k ks ih =>
    have same := sameEntry kind pub ref read
    have localLayout : PassLayout (kind k) (pub k) m N :=
      ⟨fun i j c a ha he => layout.reads k k i j c a ha (he.trans (congrArg (fun s : Row bits =>
        s.address (pub k) c) (same k j))),
       fun i j c b he => (layout.writes k k i j c b (by
        change (entry kind pub m k i).address (pub k) c = (entry kind pub m k j).address (pub k) b at he
        rwa [same,same] at he)).2⟩
    obtain ⟨rs,hr,hpre,_,cost⟩ := full_pass (kind k) (pub k) m localLayout
    let next := after m (eventLog rs)
    have frame (a : ℕ) (miss : ∀ (i : Fin N) c, a ≠ ((entry kind pub ref k i).address (pub k) c).val) :
        next a = m a := by
      apply hpre.frame
      intro i _ c
      change a ≠ ((entry kind pub m k i).address (pub k) c).val
      rw [same]
      exact miss i c
    have readNext : Reads kind pub ref next N := fun j i a ha =>
      (frame a.val (fun l c eq => layout.reads j k i l c a ha (Fin.ext eq))).trans (read j i a ha)
    obtain ⟨ts,ht,hcs,hct⟩ := ih next readNext
    have append : after m (eventLog (rs ++ ts)) = after next (eventLog ts) := by
      change List.foldl BurstRAM.update m ((rs ++ ts).flatMap Report.events) = _
      rw [List.flatMap_append,List.foldl_append]
      rfl
    refine ⟨rs ++ ts, .cons k hr ht, ?_, ?_⟩
    · rw [append]
      constructor
      · intro j hj i c
        by_cases used : j ∈ ks
        · exact hcs.rows j used i c
        have eq := (List.mem_cons.mp hj).resolve_right used
        subst j
        rw [hcs.frame _ (fun l hl t b he => used ((layout.writes k l i t c b (Fin.ext he)).1 ▸ hl))]
        have stored := hpre.rows i i.isLt c
        change next ((entry kind pub m k i).address (pub k) c).val = (entry kind pub m k i).value c at stored
        rwa [same] at stored
      · intro a miss
        rw [hcs.frame a (fun l hl => miss l (List.mem_cons_of_mem _ hl))]
        exact frame a (miss k List.mem_cons_self)
    · rw [RAMBuckets.cost_append,hct]
      change RAMBuckets.cost Report.probes rs = _ at cost
      simp [cost]

end Sequence

private theorem address_eq {dH d₀ : ℕ} (D r : ℕ) (I : Tables bits) (T : IncidenceDirectory bits)
    (k : RefreshSlot dH d₀) (s : Row bits) (c : Column) :
    s.address (words D r I T k) c = columnBase T c + rowIndex s c := by cases c <;> rfl

private theorem columnBase_eq (T : IncidenceDirectory bits) (c : Column) :
    columnBase T c = T.column (columnNumber c) := by cases c <;> rfl

private theorem columnNumber_injective : Function.Injective columnNumber := by
  intro c d he
  cases c <;> cases d <;> first | rfl | contradiction

section Dyadic

open SpectralGeometry MotifConversion

variable {a g a₀ dH : ℕ} {K : Type*} [_root_.Field K] {c₁ c₂ : ℝ}
  (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH)
  (hdH : 0 < dH) (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock K (expanderSupply E hdH conn) (2^a₀) c₁ c₂)
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)
  (I : Tables bits) (T : IncidenceDirectory bits) (ref : Memory bits)

local notation "Nₛ" => Fintype.card X.Base * 2^a * 2^g
local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "A" => arcs (D := 2^a) (d₀ := 2^a₀) X.baseIndex (bitWordFinEquiv g)
local notation "Y" => dyadicRefreshNext X E hdH conn F hD hd choice
local notation "Iₛ" => blockSupplyWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) E hdH conn F choice

/-- This extent is the unchanged number of physical sites. -/
theorem site_count : Nₛ = X.positions := by
  rw [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv (a+g)),
    Fintype.card_fin,pow_add,Nat.mul_assoc]

local notation "classOf" => Equiv.symm (refreshSlots hd)
local notation "tables" => (fun k : Fin (2^a₀) => words (2^a) (2^g) I T (classOf k))
local notation "routine" => (fun k : Fin (2^a₀) => kindOf (classOf k))
local notation "rec" => (entry routine tables ref)

private theorem record_at (input : SourceTables X E hdH conn F choice I ref) (fit : Fits (a₀ := a₀) X bits)
    (i : Fin Nₛ) (c : RefreshSlot dH (2^a₀)) :
    let pub := words (2^a) (2^g) I T c
    Represents X.baseIndex (bitWordFinEquiv g) (expected (kindOf c) pub ref i)
      (slotRecord (splitSlots X) (bitWordFinEquiv a) (splitWidths X) E.toSlotGraph hd Iₛ ((O).symm i) c) := by
  let s := (O).symm i
  let pub := words (2^a) (2^g) I T c
  have dims : Dimensions pub (Fintype.card X.Base) (2^a) (2^g) dH (2^a₀) :=
    ⟨Nat.mod_eq_of_lt fit.ports, Nat.mod_eq_of_lt (by have := fit.degree; omega),
      Nat.mod_eq_of_lt fit.degree,Nat.mod_eq_of_lt fit.lanes,fit.ids⟩
  have hi : i = O s := ((O).apply_symm_apply i).symm
  change Represents _ _ (row _ pub ref (word i.val)) (slotRecord _ _ _ _ hd Iₛ s c)
  rw [hi]
  rcases c with k | k | k
  · cases Subsingleton.elim k 0
    exact external_record X.baseIndex (bitWordFinEquiv g) hd dims (splitSlots X) (bitWordFinEquiv a)
      (splitWidths X) E.toSlotGraph Iₛ s (input.target s) (input.total s)
  · exact expander_record X.baseIndex (bitWordFinEquiv g) hd dims (splitSlots X) (bitWordFinEquiv a)
      (splitWidths X) E.toSlotGraph Iₛ s k (Nat.mod_eq_of_lt (by change k.val < 2^bits; have := fit.degree; have := k.isLt; omega))
      (input.targetPort (s.2,k)) (input.reverseSlot (s.2,k)) (input.supply s k)
  · exact padding_record X.baseIndex (bitWordFinEquiv g) hd dims (splitSlots X) (bitWordFinEquiv a)
      (splitWidths X) E.toSlotGraph Iₛ s k (Nat.mod_eq_of_lt (by change k.val < 2^bits; have := fit.degree; have := k.isLt; omega))

private theorem source_eq {k j : Fin (2^a₀)} {i l : Fin Nₛ} (h : source X k i = source X j l) :
    k = j ∧ i = l :=
  ⟨congrArg Prod.snd h,(O).symm.injective (promotedSites.injective (congrArg Prod.fst h))⟩

private theorem source_covers (e : ActualArc X.Base (BitWord g) (2^a) (2^a₀)) :
    ∃ k i, source X k i = e :=
  ⟨e.2,O (promotedSites.symm e.1),by simp [source]⟩

/-- The state-independent directory and the native slot writer use the same
port identifiers, even though the new base-index codomain is a cardinality cast. -/
theorem actualPort_eq (e : ActualArc X.Base (BitWord g) (2^a) (2^a₀)) :
    IncidenceDirectory.actualPort (w := bits) Y e = word (A e).val := by
  rcases e with ⟨⟨⟨v,j⟩,l⟩,k⟩
  apply congrArg (word (bits := bits))
  change ((j.val + 2^a * (X.baseIndex v).val) * 2^g + (bitWordFinEquiv g l).val) * 2^a₀ + k.val =
    k.val + 2^a₀ * ((bitWordFinEquiv g l).val + 2^g * (j.val + 2^a * (X.baseIndex v).val))
  ring

private theorem ids (input : SourceTables X E hdH conn F choice I ref) (fit : Fits (a₀ := a₀) X bits)
    (k : Fin (2^a₀)) (i : Fin Nₛ) :
    (rec k i).src.val = (A (source X k i)).val ∧
      (rec k i).dst.val = (A ((Y).slots.actualGraph.target (source X k i))).val ∧
      (rec k i).width.val = (Y).width (((source X k i).1.1,(source X k i).2),(source X k i).1.2) := by
  have r := record_at X E hdH conn F hd choice I T ref input fit i (classOf k)
  have h := actual_record X.baseIndex (bitWordFinEquiv g) hD hd (splitSlots X) (bitWordFinEquiv a)
    (splitWidths X) E.toSlotGraph Iₛ ((O).symm i) (classOf k) (rec k i) r
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact h

include hD in
private theorem row_index_lt (input : SourceTables X E hdH conn F choice I ref) (fit : Fits (a₀ := a₀) X bits)
    (k : Fin (2^a₀)) (i : Fin Nₛ) (c : Column) :
    (rowIndex (rec k i) c).val < Nₛ*2^a₀ := by
  obtain ⟨ho,hi,_⟩ := ids X E hdH conn F hD hd choice I T ref input fit k i
  cases c with
  | outgoing | width => exact ho ▸ (A (source X k i)).isLt
  | incoming => exact hi ▸ (A ((Y).slots.actualGraph.target (source X k i))).isLt

private theorem global_layout (input : SourceTables X E hdH conn F choice I ref) (fit : Fits (a₀ := a₀) X bits)
    (phys : T.Layout Y) (apart : InputsApart T routine tables Nₛ) : Layout routine tables ref Nₛ := by
  have bound := row_index_lt X E hdH conn F hD hd choice I T ref input fit
  constructor
  · intro k j i l c x hx
    rw [address_eq]
    exact apart k i x hx c _ (bound j l c)
  · intro k j i l c b he
    rw [address_eq,address_eq,columnBase_eq,columnBase_eq] at he
    have count : Fintype.card (Y).Base = Fintype.card X.Base * 2^a := by
      change Fintype.card (X.Base × Fin (2^a)) = _
      simp [Fintype.card_prod]
    have key := (phys.apart _ _ _ _ (by rw [count]; exact bound k i c)
      (by rw [count]; exact bound j l b)).mp (congrArg Fin.val he)
    have hcb := columnNumber_injective key.1
    subst b
    obtain ⟨ho,hi,_⟩ := ids X E hdH conn F hD hd choice I T ref input fit k i
    obtain ⟨ho',hi',_⟩ := ids X E hdH conn F hD hd choice I T ref input fit j l
    have hs : source X k i = source X j l := by
      cases c with
      | outgoing | width =>
        exact (A).injective (Fin.ext (ho.symm.trans ((congrArg Fin.val key.2).trans ho')))
      | incoming =>
        exact (Y).slots.actualGraph.target.injective ((A).injective
          (Fin.ext (hi.symm.trans ((congrArg Fin.val key.2).trans hi'))))
    obtain ⟨hk,hj⟩ := source_eq X hs
    exact ⟨hk,hj,rfl⟩

private theorem asWord {v : W bits} {n : ℕ} (h : v.val = n) : v = word n :=
  Fin.ext (h.trans (Nat.mod_eq_of_lt (h ▸ v.isLt)).symm)

private theorem terminal (input : SourceTables X E hdH conn F choice I ref) (fit : Fits (a₀ := a₀) X bits)
    (m : Memory bits) (rows : Completed routine tables ref ref m (List.finRange (2^a₀)) Nₛ) :
    T.ActualColumns Y m := by
  have atSource (e : ActualArc X.Base (BitWord g) (2^a) (2^a₀)) :
      let src := IncidenceDirectory.actualPort (w := bits) Y e
      let dst := IncidenceDirectory.actualPort (w := bits) Y ((Y).slots.actualGraph.target e)
      m (T.actualOut + src).val = dst ∧ m (T.actualIn + dst).val = src ∧
        m (T.width + src).val = CursorRAM.encode bits ((Y).width ((e.1.1,e.2),e.1.2)) := by
    obtain ⟨k,i,rfl⟩ := source_covers X e
    obtain ⟨hs,ht,hw⟩ := ids X E hdH conn F hD hd choice I T ref input fit k i
    have src := (asWord hs).trans (actualPort_eq X E hdH conn F hD hd choice (source X k i)).symm
    have dst := (asWord ht).trans (actualPort_eq X E hdH conn F hD hd choice
      ((Y).slots.actualGraph.target (source X k i))).symm
    have store := rows.rows k (List.mem_finRange k) i
    have ho := store .outgoing
    have hi := store .incoming
    have hl := store .width
    change m (T.actualOut + (rec k i).src).val = (rec k i).dst at ho
    change m (T.actualIn + (rec k i).dst).val = (rec k i).src at hi
    change m (T.width + (rec k i).src).val = (rec k i).width at hl
    rw [src,dst] at ho hi
    rw [src,asWord hw] at hl
    exact ⟨ho,hi,hl⟩
  refine ⟨fun e => (atSource e).1, fun e => ?_, fun e => (atSource e).2.2⟩
  simpa only [Equiv.apply_symm_apply] using (atSource ((Y).slots.actualGraph.target.symm e)).2.1

/-- Starting with the concatenation directory, fixed expander and chosen supply
table, execute every slot scan and obtain all three actual fields of the
refreshed state's incidence directory. Every other memory cell is preserved. -/
theorem all_slots (input : SourceTables X E hdH conn F choice I ref) (fit : Fits (a₀ := a₀) X bits)
    (phys : T.Layout Y) (apart : InputsApart T routine tables Nₛ) :
    ∃ rs, Runs routine tables Nₛ (List.finRange (2^a₀)) ref rs ∧
      T.ActualColumns Y (after ref (eventLog rs)) ∧
      (∀ addr, Outside T (Nₛ*2^a₀) addr → after ref (eventLog rs) addr = ref addr) ∧
      RAMBuckets.cost Report.probes rs = (6 + 7*dH + 4*(2^a₀-(dH+1))) * X.positions := by
  have layout := global_layout X E hdH conn F hD hd choice I T ref input fit phys apart
  obtain ⟨rs,hr,hc,cost⟩ := runList routine tables ref layout (List.finRange (2^a₀)) ref (fun _ _ _ _ => rfl)
  refine ⟨rs,hr,terminal X E hdH conn F hD hd choice I T ref input fit _ hc,?_,?_⟩
  · intro addr outside
    apply hc.frame
    intro k _ i c
    rw [address_eq]
    exact outside c _ (row_index_lt X E hdH conn F hD hd choice I T ref input fit k i c)
  · rw [cost,← List.ofFn_id,List.map_ofFn,List.sum_ofFn,← site_count X]
    exact slot_cost hd Nₛ

end Dyadic

end CompressorRecords.PortRefresh.AllSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshExpanderROM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initializing the fixed expander incidence table

The fixed expander supplies one finite schedule row per outgoing port and
local slot. Each row carries the port and local slot of its reverse edge as
public words. A native call writes the two columns read by the degree-refresh
slot writer. These public values depend only on the expander.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.ExpanderROM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM NewSlots SpectralGeometry

variable {w D dH : ℕ}

theorem events_work (p : Fin 5 → W w) : (events p).length = 11 ∧ countProbes (events p) = 2 :=
  ⟨rfl,rfl⟩

private theorem put_trace (p : Fin 5 → W w) (state : W w) (m : Memory w) (regs : Regs w 6) :
    ∃ rs, trace p state put regs m = some (events p,rs,after m (events p)) ∧ rs 0 = p 0+1 := by
  simp (config := {decide := true}) [put,events,trace,Op.effect,BinaryOp.eval,Function.update]
  exact ⟨rfl,rfl⟩

theorem native (p : Fin 5 → W w) (state : W w) (m : Memory w) :
    let M := (template put 0).instantiate w p
    execute M.program 12 (M.program.start state) m [] = some ⟨events p,some (p 0+1)⟩ := by
  obtain ⟨rs,hr,hret⟩ := put_trace p state m (fun _ => 0)
  let M := (template put 0).instantiate w p
  change execute M.program (1 + put.length) ⟨M.entry,state,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template,run_eq_trace,hr]
  simp [hret]

variable (E : RegularArcGraph (Fin D) dH) (I : AllSlots.Tables w)

theorem schedule_run (state : W w) (m : Memory w) (is : List (Fin (D*dH))) :
    runRows E I (some state) m is = some (is.map (report E I)) := by
  induction is generalizing m state with
  | nil => rfl
  | cons i is ih =>
    rw [runRows,native]
    change (runRows E I (some (word i.val+1)) (after m (events (words E I i))) is).map (report E I i :: ·) = _
    rw [ih]
    rfl

private theorem address_val (reg : Regions I (D*dH)) (c : Bool) (i : Fin (D*dH)) :
    (address I c i).val = (if c then I.targetPort.val else I.reverseSlot.val) + i.val := by
  have fit : (if c then I.targetPort.val else I.reverseSlot.val) + D*dH ≤ 2^w := by
    cases c <;> first | exact reg.ports | exact reg.slots
  have hi := i.isLt
  have haddr : (if c then I.targetPort.val else I.reverseSlot.val) + i.val < 2^w := by omega
  rw [address,Fin.val_add]
  have hb : (if c then I.targetPort else I.reverseSlot).val = (if c then I.targetPort.val else I.reverseSlot.val) :=
    by cases c <;> rfl
  rw [hb,show (word (bits := w) i.val).val = i.val from Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt haddr]

private theorem address_inj (reg : Regions I (D*dH)) {c b : Bool} {i j : Fin (D*dH)}
    (he : address I c i = address I b j) : c=b ∧ i=j := by
  have h := congrArg Fin.val he
  rw [address_val I reg,address_val I reg] at h
  have hi := i.isLt
  have hj := j.isLt
  have ha := reg.apart
  cases c <;> cases b
  all_goals first | exact ⟨rfl,Fin.ext (Nat.add_left_cancel h)⟩ | simp at h; omega

private theorem written (reg : Regions I (D*dH)) (i : Fin (D*dH)) (m : Memory w) (c : Bool) :
    after m (report E I i).events (address I c i).val = value (w := w) E c i := by
  have ne : (address I true i).val ≠ (address I false i).val :=
    fun h => Bool.noConfusion (address_inj I reg (Fin.ext h)).1
  change (I.targetPort+word i.val).val ≠ (I.reverseSlot+word i.val).val at ne
  change writeMemory (writeMemory m (I.targetPort+word i.val) (value E true i))
    (I.reverseSlot+word i.val) (value E false i) (address I c i).val = _
  cases c with
  | false => exact ite_eq_left rfl
  | true =>
    change (if (I.targetPort+word i.val).val = (I.reverseSlot+word i.val).val then _ else _) = _
    rw [ite_eq_right ne]
    exact ite_eq_left rfl

private theorem frame (i : Fin (D*dH)) (m : Memory w) (addr : ℕ)
    (miss : ∀ c, addr ≠ (address I c i).val) : after m (report E I i).events addr = m addr := by
  have hp := miss true
  have hs := miss false
  change addr ≠ (I.targetPort + word i.val).val at hp
  change addr ≠ (I.reverseSlot + word i.val).val at hs
  change writeMemory (writeMemory m (I.targetPort+word i.val) (value E true i))
    (I.reverseSlot+word i.val) (value E false i) addr = _
  rw [writeMemory,ite_eq_right hs,writeMemory,ite_eq_right hp]

private theorem rows (reg : Regions I (D*dH)) (is : List (Fin (D*dH))) (m : Memory w) :
    let final := after m (eventLog (is.map (report E I)))
    (∀ i ∈ is, ∀ c, final (address I c i).val = value E c i) ∧
      ∀ addr, (∀ i ∈ is, ∀ c, addr ≠ (address I c i).val) → final addr = m addr := by
  induction is generalizing m with
  | nil => exact ⟨by simp,fun _ _ => rfl⟩
  | cons i is ih =>
    let mid := after m (report E I i).events
    have hm : after m (eventLog ((i::is).map (report E I))) = after mid (eventLog (is.map (report E I))) := by
      change List.foldl BurstRAM.update m ((report E I i).events ++ eventLog _) = _
      rw [List.foldl_append]; rfl
    obtain ⟨ht,hf⟩ := ih mid
    dsimp only
    rw [hm]
    constructor
    · intro j hj c
      by_cases already : j ∈ is
      · exact ht j already c
      have eq := (List.mem_cons.mp hj).resolve_right already
      subst j
      rw [hf _ (fun j hj b he => already ((address_inj I reg (c := c) (b := b) (i := i) (j := j) (Fin.ext he)).2.symm ▸ hj))]
      exact written E I reg i m c
    · intro addr outside
      rw [hf addr (fun j hj => outside j (List.mem_cons_of_mem _ hj))]
      exact frame E I i m addr (outside i List.mem_cons_self)

private theorem cost (is : List (Fin (D*dH))) :
    RAMBuckets.cost Report.probes (is.map (report E I)) = 3*is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have h : (report E I i).probes = 2 := (events_work _).2
    rw [List.map_cons,RAMBuckets.cost,h,ih,List.length_cons,Nat.mul_succ]
    omega

private theorem numbered_edge (e : Fin D × Fin dH) :
    (finProdFinEquiv e).val = e.1.val*dH+e.2.val := by
  change e.2.val + dH*e.1.val = _
  ring

/-- Initialize the fixed expander from arbitrary incoming memory. The finite
schedule makes one call with two writes per edge, preserving all addresses
outside the two reserved intervals. -/
theorem initialize_expander (reg : Regions I (D*dH)) (m : Memory w) :
    let order := List.finRange (D*dH)
    let rs := order.map (report E I)
    let final := after m (eventLog rs)
    runRows E I (some 0) m order = some rs ∧ Ready E I final ∧
      (∀ addr, (addr < I.targetPort.val ∨ I.targetPort.val+D*dH ≤ addr) →
        (addr < I.reverseSlot.val ∨ I.reverseSlot.val+D*dH ≤ addr) → final addr = m addr) ∧
      RAMBuckets.cost Report.probes rs = 3*(D*dH) := by
  intro order rs final
  obtain ⟨values,preserve⟩ := rows E I reg order m
  have hfit : D*dH ≤ 2^w := by have := reg.ports; omega
  refine ⟨schedule_run E I 0 m order, ?_, ?_, by simpa [rs,order] using cost E I order⟩
  · constructor <;> intro e
    · have h := congrArg Fin.val (values (finProdFinEquiv e) (List.mem_finRange _) true)
      change (final (I.targetPort+word (finProdFinEquiv e).val).val).val =
        (word (bits := w) (E.reverse (finProdFinEquiv.symm (finProdFinEquiv e))).1.val).val at h
      rw [numbered_edge,Equiv.symm_apply_apply] at h
      exact h.trans (Nat.mod_eq_of_lt ((E.reverse e).1.isLt.trans_le
        ((Nat.le_mul_of_pos_right D (Nat.zero_lt_of_lt e.2.isLt)).trans hfit)))
    · have h := congrArg Fin.val (values (finProdFinEquiv e) (List.mem_finRange _) false)
      change (final (I.reverseSlot+word (finProdFinEquiv e).val).val).val =
        (word (bits := w) (E.reverse (finProdFinEquiv.symm (finProdFinEquiv e))).2.val).val at h
      rw [numbered_edge,Equiv.symm_apply_apply] at h
      exact h.trans (Nat.mod_eq_of_lt ((E.reverse e).2.isLt.trans_le
        ((Nat.le_mul_of_pos_left dH (Nat.zero_lt_of_lt e.1.isLt)).trans hfit)))
  · intro addr op os
    apply preserve
    intro i _ c
    rw [address_val I reg]
    have := i.isLt
    cases c <;> simp <;> omega

end CompressorRecords.PortRefresh.ExpanderROM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBaseOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the base slots at lane zero

In a lifted slot graph the target of an outgoing slot at lane zero contains the destination
base vertex, its incoming slot, and the displacement. Appendix E uses one scan of these
slots to emit both base incidence tables and the displacement table of the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BaseOutput

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression IncidenceDirectory
open CursorRAM (encode)

variable {w a l : ℕ} (T : IncidenceDirectory w) (X : State a l)

variable (p : Fin 6 → Word w)

theorem events_work (m : Memory w) (i : Word w) :
    (events p m i).length = 28 ∧ countProbes (events p m i) = 4 := ⟨rfl,rfl⟩

theorem events_after (m : Memory w) (i : Word w) : after m (events p m i) = update p m i := rfl

private theorem visit_trace (m : Memory w) (i : Word w) (rs : Regs w 8) :
    ∃ out, trace p i visit rs m = some (events p m i, out, update p m i) ∧ out 0 = i+1 := by
  simp (config := {decide := true}) [visit, events, update, source, mate, destination, displacement,
    trace, Op.effect, BinaryOp.eval, Function.update]
  rfl

theorem visit_native (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 29 (M.program.start i) m [] = some ⟨events p m i, some (i+1)⟩ := by
  obtain ⟨out, ht, hret⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate w p
  change execute M.program (1 + visit.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hret]

private theorem counts : baseCount X ≤ actualCount X :=
  Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l))

private theorem base_val (layout : T.Layout X) (e : X.Base × Fin (2^a)) :
    (basePort (w := w) X e).val = (baseOrder X e).val := by
  rw [basePort_number]
  exact Nat.mod_eq_of_lt ((baseOrder X e).isLt.trans_le ((counts X).trans layout.fit))

private theorem actual_val (layout : T.Layout X) (e : (X.Base × BitWord l) × Fin (2^a)) :
    (actualPort (w := w) X e).val = (actualOrder X e).val := by
  rw [actualPort_number]
  exact Nat.mod_eq_of_lt ((actualOrder X e).isLt.trans_le layout.fit)

private theorem unpack {x d : Word w} {hi lo : ℕ} (h : x.val = hi * d.val + lo) (hl : lo < d.val) :
    (BinaryOp.div.eval x d).val = hi ∧ (BinaryOp.mod.eval x d).val = lo := by
  have hd : 0 < d.val := Nat.zero_lt_of_lt hl
  have hq : x.val / d.val = hi := by
    rw [h, Nat.mul_comm hi, Nat.mul_add_div hd, Nat.div_eq_of_lt hl, Nat.add_zero]
  have hr : x.val % d.val = lo := by rw [h, Nat.mul_add_mod_of_lt hl]
  exact ⟨(Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)).trans hq,
    (Nat.mod_eq_of_lt ((Nat.mod_lt _ hd).trans d.isLt)).trans hr⟩

/-- The one actual read at lane zero decodes the base mate and its residual displacement. -/
theorem read_row (layout : T.Layout X) (m : Memory w) (actual : T.ActualColumns X m)
    (e : X.Base × Fin (2^a)) :
    let p := params T a l
    let y := mate p m (basePort X e)
    destination p y = basePort X (X.slots.base.target e) ∧
      displacement p y = encode w (bitWordFinEquiv l (X.slots.displacement e)).val := by
  let p := params T a l
  have hc : 1 < Fintype.card X.Base :=
    Fintype.one_lt_card_iff.mpr ⟨_, _, X.slots.base.ends_ne e⟩
  have hR : 2^l < Fintype.card X.Base * 2^l := by
    simpa using Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos l)
  have hD : 2^a < actualCount X := by
    have := Nat.mul_lt_mul_of_pos_right (show 1 < Fintype.card X.Base * 2^l by
      have := Nat.two_pow_pos l; omega) (Nat.two_pow_pos a)
    simpa using this
  have hd : (p 0).val = 2^a := Nat.mod_eq_of_lt (hD.trans_le layout.fit)
  have hl : (p 1).val = 2^l :=
    Nat.mod_eq_of_lt ((hR.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a))).trans_le layout.fit)
  have hu := unpack (hi := (X.baseIndex e.1).val) (lo := e.2.val) (x := basePort (w := w) X e) (d := p 0)
    (by rw [base_val T X layout, baseOrder_val, hd]) (by rw [hd]; exact e.2.isLt)
  have hz : (bitWordFinEquiv l 0).val = 0 := by simpa using bitWordFinEquiv_add_val (0 : BitWord l) 0
  have hs : source p (basePort X e) = actualPort X ((e.1,0),e.2) := by
    apply Fin.ext
    rw [source, Fin.val_add, Fin.val_mul, Fin.val_mul, hu.1, hu.2, hd, hl, actualPort_number]
    change _ = (actualOrder X ((e.1,0),e.2)).val % _
    rw [actualOrder_val, hz, Nat.add_zero, Nat.mod_mul_mod, Nat.mod_add_mod]
  let f := X.slots.base.target e
  let s := X.slots.displacement e
  let y := mate p m (basePort X e)
  have hm : y = actualPort X ((f.1,s),f.2) := by
    change m (T.actualOut + source p (basePort X e)).val = _
    rw [hs, actual.actualOut, LiftedSlots.actualGraph_target, zero_add]
  have hyv : y.val = ((X.baseIndex f.1).val * (p 1).val + (bitWordFinEquiv l s).val) * (p 0).val + f.2.val := by
    rw [hm, actual_val T X layout, actualOrder_val, hd, hl]
  have hy := unpack hyv (by rw [hd]; exact f.2.isLt)
  have hy' := unpack (d := p 1) hy.1 (by rw [hl]; exact (bitWordFinEquiv l s).isLt)
  constructor
  · apply Fin.ext
    change (destination p y).val = (basePort (w := w) X f).val
    rw [destination, Fin.val_add, Fin.val_mul, hy'.1, hy.2, hd, Nat.mod_add_mod, basePort_number]
    change _ = (baseOrder X f).val % _
    rw [baseOrder_val]
  · apply Fin.ext
    change (BinaryOp.mod.eval (BinaryOp.div.eval y (p 0)) (p 1)).val = _ % _
    rw [hy'.2, Nat.mod_eq_of_lt ((bitWordFinEquiv l s).isLt.trans (hl ▸ (p 1).isLt))]

private theorem update_row (layout : T.Layout X) (m : Memory w) (actual : T.ActualColumns X m)
    (e : X.Base × Fin (2^a)) :
    update (params T a l) m (basePort X e) = writeBase T m (basePort X e)
      (basePort X (X.slots.base.target e)) (encode w (bitWordFinEquiv l (X.slots.displacement e)).val) := by
  obtain ⟨hd,hs⟩ := read_row T X layout m actual e
  simp only [update, hd, hs, writeBase]
  rfl

private theorem cell_write (layout : T.Layout X) (m : Memory w) (i j shift : Word w)
    (hi : i.val < actualCount X) (hj : j.val < actualCount X) (c : Fin 6) (x : Word w)
    (hx : x.val < actualCount X) :
    writeBase T m i j shift (T.column c + x).val =
      if c = 2 ∧ x = i then shift else if c = 1 ∧ x = j then i
      else if c = 0 ∧ x = i then j else m (T.column c + x).val := by
  change writeMemory (writeMemory (writeMemory m (T.column 0+i) j) (T.column 1+j) i)
    (T.column 2+i) shift (T.column c+x).val = _
  simp only [writeMemory, layout.apart c 2 x i hx hi, layout.apart c 1 x j hx hj,
    layout.apart c 0 x i hx hi]

private theorem base_injective (layout : T.Layout X) : Function.Injective (basePort (w := w) X) := by
  intro e f h
  apply (baseOrder X).injective
  exact Fin.ext ((base_val T X layout e).symm.trans ((congrArg Fin.val h).trans (base_val T X layout f)))

private theorem step (layout : T.Layout X) (m : Memory w) (e : X.Base × Fin (2^a))
    (cur : Prefix T X m (baseOrder X e).val) :
    Prefix T X (update (params T a l) m (basePort X e)) ((baseOrder X e).val+1) := by
  rw [update_row T X layout m cur.actual]
  have hb (b : X.Base × Fin (2^a)) : (basePort (w := w) X b).val < actualCount X := by
    rw [base_val T X layout]; exact (baseOrder X b).isLt.trans_le (counts X)
  have ha (b : (X.Base × BitWord l) × Fin (2^a)) : (actualPort (w := w) X b).val < actualCount X := by
    rw [actual_val T X layout]; exact (actualOrder X b).isLt
  let f := X.slots.base.target
  let sh := encode w (bitWordFinEquiv l (X.slots.displacement e)).val
  have cells := cell_write T X layout m (basePort X e) (basePort X (f e)) sh (hb e) (hb (f e))
  constructor
  · constructor
    · intro z
      change writeBase T m _ _ _ (T.column 3 + actualPort X z).val = _
      rw [cells 3 _ (ha z)]
      simp; exact cur.actual.actualOut z
    · intro z
      change writeBase T m _ _ _ (T.column 4 + actualPort X z).val = _
      rw [cells 4 _ (ha z)]
      simp; exact cur.actual.actualIn z
    · intro z
      change writeBase T m _ _ _ (T.column 5 + actualPort X z).val = _
      rw [cells 5 _ (ha z)]
      simp; exact cur.actual.width z
  · intro z hz
    change writeBase T m _ _ _ (T.column 0 + basePort X z).val = basePort X (f z) ∧
      writeBase T m _ _ _ (T.column 1 + basePort X (f z)).val = basePort X z ∧
      writeBase T m _ _ _ (T.column 2 + basePort X z).val = _
    rw [cells 0 _ (hb z), cells 1 _ (hb (f z)), cells 2 _ (hb z)]
    by_cases he : z = e
    · subst z; simp [sh]
    · have hsrc : basePort (w := w) X z ≠ basePort X e := fun h => he (base_injective T X layout h)
      have hdst : basePort (w := w) X (f z) ≠ basePort X (f e) :=
        fun h => he (f.injective (base_injective T X layout h))
      have hne : (baseOrder X z).val ≠ (baseOrder X e).val :=
        fun h => he ((baseOrder X).injective (Fin.ext h))
      simp [hsrc,hdst]; exact cur.rows z (by omega)

/-- All lane-zero calls through the given cursor, with unchanged memory outside the output
columns. Neither the inverse actual column nor the width column is read by these calls. -/
theorem scan_run (layout : T.Layout X) (m : Memory w) (k calls : ℕ)
    (cur : Prefix T X m k) (room : k + calls ≤ baseCount X) :
    let M := (template visit 0).instantiate w (params T a l)
    ∃ rs, runSegment M.program 29 (some (Fin.ofNat (2^w) k)) m (List.replicate calls []) = some rs ∧
      Prefix T X (after m (eventLog rs)) (k + calls) ∧
      (∀ addr, Outside T X addr → after m (eventLog rs) addr = m addr) ∧
      rs.length = calls ∧ ∀ r ∈ rs, r.events.length = 28 ∧ countProbes r.events = 4 := by
  let p := params T a l
  let M := (template visit 0).instantiate w p
  induction calls generalizing k m with
  | zero => exact ⟨[],rfl,cur,fun _ _ => rfl,rfl,by simp⟩
  | succ s ih =>
    have hk : k < baseCount X := by omega
    let e := (baseOrder X).symm ⟨k,hk⟩
    let i := basePort (w := w) X e
    have he : (baseOrder X e).val = k := by simp [e]
    have hi : i.val = k := (base_val T X layout e).trans he
    have hiw : Fin.ofNat (2^w) k = i := by apply Fin.ext; rw [← hi]; exact Nat.mod_eq_of_lt i.isLt
    have hn := step T X layout m e (he ▸ cur)
    have hnext : i + 1 = Fin.ofNat (2^w) (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', hi, Nat.add_mod_mod]; rfl
    let r : Report w := ⟨events p m i, some (i+1)⟩
    obtain ⟨rs,run,rows,frame,hl,hw⟩ := ih (update p m i) (k+1) (he ▸ hn) (by omega)
    have hm : after m (eventLog (r :: rs)) = after (update p m i) (eventLog rs) := by
      change List.foldl BurstRAM.update m (events p m i ++ eventLog rs) = _
      rw [List.foldl_append]; rfl
    refine ⟨r :: rs, ?_, ?_, ?_, by simp [hl], ?_⟩
    · change runSegment M.program 29 (some (Fin.ofNat (2^w) k)) m (List.replicate (s+1) []) = _
      rw [hiw, List.replicate_succ, runSegment, visit_native p m i]
      change runSegment M.program 29 (some (Fin.ofNat (2^w) (k+1))) (update p m i) (List.replicate s []) = some rs at run
      simp only [r, events_after, hnext, run, Option.map_some]
    · simpa [hm, Nat.add_assoc, Nat.add_comm 1 s] using rows
    · intro addr outside
      rw [hm, frame addr outside]
      change update (params T a l) m (basePort X e) addr = _
      rw [update_row T X layout m cur.actual]
      have hs := outside i (hi ▸ hk)
      have hd := outside (basePort X (X.slots.base.target e))
        (by rw [base_val T X layout]; exact (baseOrder X _).isLt)
      change writeBase T m i (basePort X (X.slots.base.target e)) _ addr = _
      simp [writeBase, writeMemory, hs.1, hs.2.2, hd.2.1]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact events_work p m i
      · exact hw q hq

private theorem pass_cost {rs : List (Report w)} (hw : ∀ r ∈ rs, countProbes r.events = 4) :
    RAMBuckets.cost (fun r : Report w => countProbes r.events) rs = 5 * rs.length := by
  induction rs with
  | nil => simp [RAMBuckets.cost]
  | cons r rs ih =>
    rw [RAMBuckets.cost, hw r (List.mem_cons_self ..), ih (fun q h => hw q (List.mem_cons_of_mem _ h)),
      List.length_cons, Nat.mul_succ]
    omega

/-- One call for each base slot recovers the entire base matching, its inverse, and its
displacement. Together with the actual columns these give the complete level directory. -/
theorem base_pass (m : Memory w) (layout : T.Layout X) (actual : T.ActualColumns X m) :
    let M := (template visit 0).instantiate w (params T a l)
    ∃ rs, runSegment M.program 29 (some 0) m (List.replicate (baseCount X) []) = some rs ∧
      T.Represents X (after m (eventLog rs)) ∧
      (∀ addr, Outside T X addr → after m (eventLog rs) addr = m addr) ∧
      RAMBuckets.cost (fun r : Report w => countProbes r.events) rs = 5 * baseCount X ∧
      rs.length = baseCount X ∧ ∀ r ∈ rs, r.events.length = 28 ∧ countProbes r.events = 4 := by
  have init : Prefix T X m 0 := ⟨actual, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨rs,run,rows,frame,hl,hw⟩ := scan_run T X layout m 0 (baseCount X) init (by simp)
  have full (e) := rows.rows e (by simpa only [Nat.zero_add] using (baseOrder X e).isLt)
  refine ⟨rs,run,?_,frame,(pass_cost (fun r h => (hw r h).2)).trans (by rw [hl]),hl,hw⟩
  refine ⟨fun e => (full e).1, fun e => ?_, fun e => (full e).2.2,
    rows.actual.actualOut, rows.actual.actualIn, rows.actual.width⟩
  simpa only [Equiv.apply_symm_apply] using (full (X.slots.base.target.symm e)).2.1

end CompressorRecords.BaseOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native external descriptor construction from an old compressor state

The old outgoing slots index the width column directly. The old base table supplies a target
and a binary lane displacement per arc. Three scans with shared external memory gather the
actual widths, translate the base table into a bundle directory and write the two endpoint
segment tables. The resulting totals and segment rows refer to the same old state and the
same kernel intervals. The resource count includes all three scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh BurstRAM PrimedStackRAM RefreshRAM

variable {a g n bits : ℕ} (X : State a (a+g)) (base : X.Base × Fin (2^a) ≃ Fin n)

variable (p : Fin 8 → BurstRAM.Word bits) (lanes oldWidth target shift : BurstRAM.Word bits)

private theorem gather_cost {rs : List (Report bits)} (h : ∀ r ∈ rs, countProbes r.events = 2) :
    RAMBuckets.cost Report.probes rs = 3 * rs.length := by
  induction rs with
  | nil => simp [RAMBuckets.cost]
  | cons r rs ih =>
    rw [RAMBuckets.cost, Report.probes, h r (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      List.length_cons, Nat.mul_succ]
    omega

include base in
/-- The source-bundle count is the physical position count of the input state. -/
theorem bundleCount_positions : n * 2^g = X.positions := by
  have hbase := Fintype.card_congr base
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hbase
  rw [State.positions, Fintype.card_prod, Fintype.card_congr (bitWordFinEquiv (a+g)), Fintype.card_fin, ← hbase, pow_add]
  exact Nat.mul_assoc ..

/-- Execute the three native phase tables in succession from the old physical slot records.
For `B` bundles and `S` segments the exact cost is `6B + 12S` calls plus external probes. -/
theorem external_phases_stages (degree : (p 0).val = 2^a) (residual : lanes.val = 2^g)
    (regions : Regions p (n*2^g*2^a))
    (dirLayout : BundleDirectory.Layout (directoryWords p lanes target shift) n (2^g))
    (m : Memory bits)
    (widths : RefreshGather.HasOldWidths X base (gatherWords p lanes oldWidth) m)
    (baseTable : BundleDirectory.BaseTables (splitSlots X) base (directoryWords p lanes target shift) m)
    (wireApart : RefreshGather.SourcesDisjoint (gatherWords p lanes oldWidth) (n*2^g*2^a))
    (baseApart : baseOutsideGather (g := g) X base p target shift)
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^bits) :
    ∃ rg rd re, ExternalReports X base p lanes oldWidth target shift m regions.fits rg rd re ∧
      BundleDirectory.BaseTables (splitSlots X) base (directoryWords p lanes target shift) (after m (eventLog rg)) ∧
      AtCursor p (n*2^g*2^a) (graphInput (splitSlots X) (bundleOrder g base) (splitWidths X))
        (after (after m (eventLog rg)) (eventLog rd)) 0 := by
  let B := n * 2^g
  let S := B * 2^a
  let q := gatherWords p lanes oldWidth
  let d := directoryWords p lanes target shift
  let ord := bundleOrder g base
  let data : Input bits := graphInput (splitSlots X) ord (splitWidths X)
  have T : Directory (splitSlots X) ord (splitWidths X) p data regions.fits :=
    graphInput_directory (splitSlots X) ord (splitWidths X) p degree room
  have start : RefreshGather.Gathered q m m 0 :=
    ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩
  obtain ⟨rg,hg,done,ng,wg⟩ := RefreshGather.gather_run regions.fits wireApart start S (by simp [S,B])
  let m₁ := after m (eventLog rg)
  have old : BundleDirectory.BaseTables (splitSlots X) base d m₁ := by
    refine ⟨baseTable.lanes, fun e => ?_, fun e => ?_⟩
    · have h := done.frame (target + Fin.ofNat (2^bits) (base e).val).val
        (fun j hj => (baseApart e j (by simpa only [Nat.zero_add] using hj)).1)
      exact (congrArg Fin.val h).trans (baseTable.target e)
    · have h := done.frame (shift + Fin.ofNat (2^bits) (base e).val).val
        (fun j hj => (baseApart e j (by simpa only [Nat.zero_add] using hj)).2)
      exact (congrArg Fin.val h).trans (baseTable.displacement e)
  obtain ⟨rd,hd,ready,frame,cd,_,_⟩ := BundleDirectory.directory_pass (splitSlots X) base d dirLayout m₁ old
  let m₂ := after m₁ (eventLog rd)
  have init := BundleDirectory.Prefix.external_start (splitSlots X) base d p m₂ (splitWidths X) ready degree rfl rfl rfl (by
    intro i hi
    let e := (numbered ord).symm ⟨i.val,hi⟩
    have he : idWord ord regions.fits e = i := by
      apply Fin.ext
      change (numbered ord e).val = i.val
      simp [e]
    have hframe := frame (p 1+i).val (by
      intro j hj
      have hs : j.val < S := hj.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a))
      exact ⟨fun h => (by decide : (1 : Fin 8) ≠ 2) ((regions.apart 1 2 (by decide) (by decide) i j hi hs).mp h).1,
        fun h => (by decide : (1 : Fin 8) ≠ 3) ((regions.apart 1 3 (by decide) (by decide) i j hi hs).mp h).1,
        fun h => (by decide : (1 : Fin 8) ≠ 4) ((regions.apart 1 4 (by decide) (by decide) i j hi hs).mp h).1⟩)
    change after m₁ (eventLog rd) (p 1+i).val = data.width i
    rw [hframe]
    have copy := done.rows i (by simpa only [Nat.zero_add] using hi)
    change m₁ (p 1+i).val = _ at copy
    rw [copy, ← he]
    apply Fin.ext
    exact (RefreshGather.read_state_width X base ord (bundleOrder_val g base) q m widths degree residual regions.fits e).trans
      (T.old e).symm)
  obtain ⟨re,he,ce,atEnd,frameEnd,total,rows⟩ := external_pass (splitSlots X) ord (splitWidths X) p data T regions room m₂ init
  have finalFrame (addr : ℕ) (outside : outsideLevel p S addr) :
      after m₂ (eventLog re) addr = m addr := by
    have he' := frameEnd addr (fun t ht => outside t (by rintro rfl; simp at ht))
    have hd' := frame addr (fun i hi =>
      let hs := hi.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a))
      ⟨outside 2 (by decide) i hs, outside 3 (by decide) i hs, outside 4 (by decide) i hs⟩)
    have hg' := done.frame addr (fun i hi => outside 1 (by decide) i (by simpa only [Nat.zero_add] using hi))
    exact he'.trans (hd'.trans hg')
  refine ⟨rg,rd,re,⟨hg,hd,he,?_,atEnd,finalFrame,total,rows⟩,old,init⟩
  have cg := gather_cost (fun r h => (wg r h).2)
  rw [ng] at cg
  change RAMBuckets.cost Report.probes re = 9 * S at ce
  change RAMBuckets.cost Report.probes rd = 6 * B at cd
  simp only [RAMBuckets.cost_append, cg, cd, ce, S, B]
  ring

/-- A complete execution of the three native refresh prepasses. -/
theorem external_phases (degree : (p 0).val = 2^a) (residual : lanes.val = 2^g)
    (regions : Regions p (n*2^g*2^a))
    (dirLayout : BundleDirectory.Layout (directoryWords p lanes target shift) n (2^g))
    (m : Memory bits)
    (widths : RefreshGather.HasOldWidths X base (gatherWords p lanes oldWidth) m)
    (baseTable : BundleDirectory.BaseTables (splitSlots X) base (directoryWords p lanes target shift) m)
    (wireApart : RefreshGather.SourcesDisjoint (gatherWords p lanes oldWidth) (n*2^g*2^a))
    (baseApart : baseOutsideGather (g := g) X base p target shift)
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^bits) :
    ExternalExecution X base p lanes oldWidth target shift m regions.fits := by
  obtain ⟨rg,rd,re,h,_,_⟩ := external_phases_stages X base p lanes oldWidth target shift degree residual
    regions dirLayout m widths baseTable wireApart baseApart room
  exact ⟨rg,rd,re,h⟩

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the common incidence directory at a degree refresh

The external pass obtains its gathered width directly from the site's outgoing width column.
The outgoing base mate and the packed old displacement are the two base inputs of the bundle
pass. Both are already present in a represented cursor, shrink or refresh state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IncidenceDirectory

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PortRefresh

variable {bits a g : ℕ} (X : State a (a+g)) (T : IncidenceDirectory bits) (m : Memory bits)

private theorem base_parts (b : X.Base × Fin (2^a)) :
    (baseOrder X b).val / 2^a = (X.baseIndex b.1).val ∧ (baseOrder X b).val % 2^a = b.2.val := by
  rw [baseOrder_val]
  refine ⟨?_,Nat.mul_add_mod_of_lt b.2.isLt⟩
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt b.2.isLt, Nat.add_zero]

/-- Read a natural width directly from the directory's actual width column. -/
theorem Represents.refresh_widths (rep : T.Represents X m) (q : Fin 4 → BurstRAM.Word bits)
    (old : q 2 = T.width) (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^bits) :
    RefreshGather.HasOldWidths X (baseOrder X) q m := by
  intro b l
  let parts := splitBitWord a g l
  let s := ((b.1,parts.2),b.2)
  let j := bitWordFinEquiv a parts.1
  have width : bundleWidths (bitWordFinEquiv a) (splitWidths X) s j = X.width (b,l) := by
    change X.width ((b.1,b.2),(splitBitWord a g).symm ((bitWordFinEquiv a).symm j,parts.2)) = _
    simp [j,parts]
  have bound := (Finset.single_le_sum (s := Finset.univ) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j) (f := bundleWidths (bitWordFinEquiv a) (splitWidths X) s)).trans_lt (room s)
  rw [width] at bound
  simp only [old, (base_parts X b).1, (base_parts X b).2]
  change (m (T.width + actualPort X ((b.1,l),b.2)).val).val = _
  rw [rep.width]
  exact Nat.mod_eq_of_lt bound

/-- The directory's outgoing base mate and old displacement supply the bundle initializer. -/
theorem Represents.refresh_base (rep : T.Represents X m) (q : Fin 8 → BurstRAM.Word bits)
    (lanes : (q 0).val = 2^g) (mate : q 1 = T.baseOut) (disp : q 5 = T.shift)
    (room : Fintype.card X.Base * 2^a ≤ 2^bits) (wide : 2^(a+g) ≤ 2^bits) :
    BundleDirectory.BaseTables (splitSlots X) (baseOrder X) q m := by
  apply BundleDirectory.BaseTables.ofOld (baseOrder X) q X.slots m lanes
  · intro b
    change (m (q 1 + CursorRAM.encode bits (baseOrder X b).val).val).val = _
    rw [mate, ← basePort_number, rep.baseOut, basePort_number]
    exact Nat.mod_eq_of_lt ((baseOrder X _).isLt.trans_le room)
  · intro b
    change (m (q 5 + CursorRAM.encode bits (baseOrder X b).val).val).val = _
    rw [disp, ← basePort_number, rep.shift]
    exact Nat.mod_eq_of_lt ((bitWordFinEquiv (a+g) _).isLt.trans_le wide)

/-- From an arbitrary represented old state, the native external construction produces
all refreshed bundle targets, widths and both endpoint segment tables in shared memory. -/
theorem Represents.external_execution (rep : T.Represents X m) (p : Fin 8 → BurstRAM.Word bits)
    (lanes : BurstRAM.Word bits) (degree : (p 0).val = 2^a) (residual : lanes.val = 2^g)
    (regions : RefreshRAM.Regions p (Fintype.card X.Base * 2^a * 2^g * 2^a))
    (dirLayout : BundleDirectory.Layout (directoryWords p lanes T.baseOut T.shift)
      (Fintype.card X.Base * 2^a) (2^g))
    (wireApart : RefreshGather.SourcesDisjoint (gatherWords p lanes T.width) (Fintype.card X.Base * 2^a * 2^g * 2^a))
    (baseApart : baseOutsideGather X (baseOrder X) p T.baseOut T.shift)
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^bits) :
    ExternalExecution X (baseOrder X) p lanes T.width T.baseOut T.shift m regions.fits := by
  have ha := Nat.two_pow_pos a
  have hg := Nat.two_pow_pos g
  let V := Fintype.card X.Base
  have hv : 0 < V := Fintype.card_pos
  have bound : V * 2^a * 2^g ≤ 2^bits := (Nat.le_mul_of_pos_right _ ha).trans regions.fits
  have hbase := (Nat.le_mul_of_pos_right (V * 2^a) hg).trans bound
  have hlanes : 2^(a+g) ≤ 2^bits := by
    rw [pow_add, Nat.mul_assoc] at *
    exact (Nat.le_mul_of_pos_left _ hv).trans bound
  apply external_phases X (baseOrder X) p lanes T.width T.baseOut T.shift degree residual regions dirLayout m
    (rep.refresh_widths X T m _ rfl room) _ wireApart baseApart room
  exact rep.refresh_base X T m _ residual rfl rfl hbase hlanes

end CompressorRecords.IncidenceDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The six incidence columns after degree refresh

The selected supply widths and completed external bundles feed every numbered actual slot
writer. A final pass reads the outgoing arcs on lane zero and recovers the base permutation,
its inverse and its residual-lane shifts. The output is the common directory expected by the
next shrinking pass, at the precise state selected by this term of the refresh.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry

variable {bits a a₀ g dH : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)
  (I : AllSlots.Tables bits) (T : IncidenceDirectory bits) (mem : Memory bits)

local notation "Y" => dyadicRefreshNext X E hdH conn F hD hd choice
local notation "N" => Fintype.card X.Base * 2^a * 2^g
local notation "kind" => (fun k : Fin (2^a₀) => NewSlots.kindOf (Equiv.symm (refreshSlots hd) k))
local notation "pub" => (fun k : Fin (2^a₀) => AllSlots.words (2^a) (2^g) I T (Equiv.symm (refreshSlots hd) k))

/-- All actual slot passes and the base-output pass, in their execution order. Both levels
of incidence and all actual widths are available by direct addressing in the final memory. -/
theorem incidence_output (src : AllSlots.SourceTables X E hdH conn F choice I mem)
    (fit : AllSlots.Fits (a₀ := a₀) X bits) (layout : T.Layout Y)
    (apart : AllSlots.InputsApart T kind pub N) :
    let M := (template BaseOutput.visit 0).instantiate bits (BaseOutput.params T a₀ g)
    ∃ slotReports baseReports,
      let m₁ := after mem (eventLog slotReports)
      let m₂ := after m₁ (eventLog baseReports)
      AllSlots.Runs kind pub N (List.finRange (2^a₀)) mem slotReports ∧
      runSegment M.program 29 (some 0) m₁ (List.replicate (BaseOutput.baseCount Y) []) = some baseReports ∧
      T.Represents Y m₂ ∧
      (∀ addr, AllSlots.Outside T (N * 2^a₀) addr → BaseOutput.Outside T Y addr → m₂ addr = mem addr) ∧
      RAMBuckets.cost Report.probes (slotReports ++ baseReports) =
        (6 + 7*dH + 4*(2^a₀-(dH+1))) * X.positions + 5 * BaseOutput.baseCount Y := by
  obtain ⟨s,hs,actual,fs,cs⟩ := AllSlots.all_slots X E hdH conn F hD hd choice I T mem src fit layout apart
  obtain ⟨b,hb,rep,fb,cb,_,_⟩ := BaseOutput.base_pass T Y (after mem (eventLog s)) layout actual
  refine ⟨s,b,hs,hb,rep,fun addr ho ht => (fb addr ht).trans (fs addr ho), ?_⟩
  exact (RAMBuckets.cost_append Report.probes s b).trans (congrArg₂ (· + ·) cs cb)

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDemandScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense demand vectors for the degree-refresh term reader

For each ordered tie, one native pass visits the old base vertex and residual
lane of every block. The selected segment column supplies the outgoing or
incoming width at that tie's local half-slot. The resulting contiguous array
is the input used by the motif term verifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.DemandScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM NewSlots
open Compression Compression.Refresh Compression.DegreeRefresh

variable {w N t : ℕ}

theorem work (p : Params w) (m : Memory w) (i : W w) :
    (events p m i).length = 25 ∧ countProbes (events p m i) = 2 := by simp [events,countProbes]

theorem after_events (p : Params w) (m : Memory w) (i : W w) :
    after m (events p m i) = writeMemory m (outputAddr p i) (m (inputAddr p i).val) := rfl

set_option maxRecDepth 4096 in
private theorem visit_trace (p : Params w) (m : Memory w) (i : W w) (r : Regs w 9) :
    ∃ s, trace p i visit r m = some (events p m i, s, writeMemory m (outputAddr p i) (m (inputAddr p i).val)) ∧
      s 0 = i+1 := by
  simp (config := {decide := true}) [visit,events,inputAddr,outputAddr,trace,Op.effect,BinaryOp.eval,Function.update]
  rfl

theorem native (p : Params w) (m : Memory w) (i : W w) :
    let M := (template visit 0).instantiate w p
    execute M.program 26 (M.program.start i) m [] = some ⟨events p m i,some (i+1)⟩ := by
  obtain ⟨rs,ht,hr⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate w p
  change execute M.program (1+visit.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template,run_eq_trace,ht]
  simp [hr]

variable (p : Fin t → Params w) (ref : Memory w)

private theorem one_step (layout : Layout p N) (m : Memory w) {done : Fin t → Fin N → Prop}
    (prev : Saved p ref m done) (j : Fin t) (l : Fin N) :
    Saved p ref (after m (events (p j) m (word l.val))) (fun k i => done k i ∨ k = j ∧ i = l) := by
  rw [after_events]
  have live : m (src p j l).val = ref (src p j l).val :=
    prev.frame _ (fun k i _ he => layout.reads j k l i (Fin.ext he))
  constructor
  · intro k i hk
    change writeMemory m (dst p j l) (m (src p j l).val) (dst p k i).val = _
    by_cases he : dst p k i = dst p j l
    · obtain ⟨rfl,rfl⟩ := layout.writes k j i l he
      simpa [writeMemory] using live
    · have hn := Fin.val_ne_of_ne he
      simp only [writeMemory,ite_eq_right hn]
      exact prev.rows k i (hk.resolve_right (fun ⟨h,h'⟩ => he (h ▸ h' ▸ rfl)))
  · intro addr outside
    change writeMemory m (dst p j l) _ addr = _
    rw [writeMemory,ite_eq_right (outside j l (.inr ⟨rfl,rfl⟩))]
    exact prev.frame addr (fun k i h => outside k i (.inl h))

private theorem saved_congr {m : Memory w} {f g : Fin t → Fin N → Prop}
    (h : Saved p ref m f) (eq : ∀ k i, f k i ↔ g k i) : Saved p ref m g :=
  ⟨fun k i hi => h.rows k i ((eq k i).mpr hi), fun addr ha => h.frame addr (fun k i hi => ha k i ((eq k i).mp hi))⟩

/-- One tie's scan, retaining all earlier writes and every unvisited cell. -/
theorem scan_run (layout : Layout p N) (done : Fin t → Fin N → Prop) (j : Fin t)
    (m : Memory w) (k calls : ℕ) (room : k+calls ≤ N)
    (prev : Saved p ref m (fun u i => done u i ∨ u = j ∧ i.val < k)) :
    let M := (template visit 0).instantiate w (p j)
    ∃ rs, runSegment M.program 26 (some (word k)) m (List.replicate calls []) = some rs ∧
      Saved p ref (after m (eventLog rs)) (fun u i => done u i ∨ u = j ∧ i.val < k+calls) ∧
      RAMBuckets.cost Report.probes rs = 3*calls := by
  let M := (template visit 0).instantiate w (p j)
  induction calls generalizing m k with
  | zero => exact ⟨[],rfl,prev,rfl⟩
  | succ n ih =>
    let l : Fin N := ⟨k,by omega⟩
    let b := word (bits := w) k
    let r : Report w := ⟨events (p j) m b,some (b+1)⟩
    let next := after m r.events
    have hprev : Saved p ref next (fun u i => done u i ∨ u=j ∧ i.val<k+1) := by
      apply saved_congr p ref (one_step p ref layout m prev j l)
      intro u i
      have hi : i=l ↔ i.val=k := Fin.ext_iff
      have lt : i.val<k+1 ↔ i.val<k ∨ i.val=k := by omega
      change _ ↔ done u i ∨ u=j ∧ i.val<k+1
      rw [hi,lt]; tauto
    obtain ⟨ts,hr,hs,hc⟩ := ih next (k+1) (by omega) hprev
    have inc : b+1 = word (bits := w) (k+1) := Fin.ext (by simp [b,word,Fin.val_add,Nat.add_mod_mod])
    have hm : after m (eventLog (r :: ts)) = after next (eventLog ts) := by
      change List.foldl BurstRAM.update m (r.events ++ eventLog ts) = _
      rw [List.foldl_append]; rfl
    refine ⟨r::ts,?_,?_,?_⟩
    · change runSegment M.program 26 (some b) m (List.replicate (n+1) []) = _
      rw [List.replicate_succ,runSegment,native]
      simp only [M,r,next,inc,hr,Option.map_some]
    · simpa only [hm,Nat.add_assoc,Nat.add_comm 1 n] using hs
    · have hp : r.probes = 2 := (work (p j) m b).2
      rw [RAMBuckets.cost,hp,hc]; omega

/-- All tie scans share the same memory and source tables. -/
theorem scans (layout : Layout p N) (ks : List (Fin t)) (m : Memory w) (done : Fin t → Fin N → Prop)
    (prev : Saved p ref m done) :
    ∃ rs, Runs p N ks m rs ∧ Saved p ref (after m (eventLog rs)) (fun k i => done k i ∨ k ∈ ks) ∧
      RAMBuckets.cost Report.probes rs = 3*N*ks.length := by
  induction ks generalizing m done with
  | nil => exact ⟨[],.nil _,saved_congr p ref prev (by simp),by simp [RAMBuckets.cost]⟩
  | cons j ks ih =>
    have start : Saved p ref m (fun u i => done u i ∨ u = j ∧ i.val < 0) :=
      saved_congr p ref prev (by simp)
    obtain ⟨rs,hr,hs,hc⟩ := scan_run p ref layout done j m 0 N (by simp) start
    let mid := after m (eventLog rs)
    have saved : Saved p ref mid (fun u i => done u i ∨ u=j) := saved_congr p ref hs (by simp)
    obtain ⟨ts,ht,hf,hw⟩ := ih mid _ saved
    have hm : after m (eventLog (rs++ts)) = after mid (eventLog ts) := by
      change List.foldl BurstRAM.update m ((rs++ts).flatMap Report.events) = _
      rw [List.flatMap_append,List.foldl_append]; rfl
    have zero : word (bits := w) 0 = 0 := Fin.ext (by simp [word])
    rw [zero] at hr
    refine ⟨rs++ts,.cons j hr ht,?_,?_⟩
    · rw [hm]; exact saved_congr p ref hf (by simp [or_assoc])
    · rw [RAMBuckets.cost_append,hc,hw,List.length_cons,Nat.mul_succ]; omega

private theorem pack_lt {q Q i d : ℕ} (hq : q<Q) (hi : i<d) : q*d+i < Q*d :=
  calc q*d+i < q*d+d := Nat.add_lt_add_left hi _
       _ = (q+1)*d := (Nat.succ_mul ..).symm
       _ ≤ Q*d := Nat.mul_le_mul_right d hq

private theorem add_word (a b : ℕ) : word a + word b = word (bits := w) (a+b) :=
  Fin.ext (Nat.add_mod a b _).symm

private theorem mul_word (a b : ℕ) : word a * word b = word (bits := w) (a*b) :=
  Fin.ext (Nat.mul_mod a b _).symm

section Graph

variable {a g : ℕ} (X : State a (a+g)) (ties : Fin t ≃ Tie (2^a))
  (q : Fin 8 → W w) (out : W w)

local notation "B" => (Fintype.card X.Base * 2^g)
local notation "S" => (Fintype.card X.Base * 2^a * 2^g * 2^a)
local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "P" => words (r := 2^g) ties q out

private theorem source_key (s : X.Base × BitWord g) (e : Tie (2^a)) :
    (numbered O (halfSlot X s e)).val =
      (((X.baseIndex s.1).val * 2^a + (tieTarget e).val) * 2^g +
        (bitWordFinEquiv g s.2).val) * 2^a + (tieSource e).val := by
  rw [halfSlot,numbered_val,sites_val]

private theorem src_eq (fit : S ≤ 2^w) (laneFit : 2^g < 2^w) (k : Fin t) (s : X.Base × BitWord g) :
    src P k (blocks X s) =
      (if (ties k).1 then q 1 else q 7) + idWord O fit (halfSlot X s (ties k)) := by
  have boundB : B ≤ S := by
    calc B ≤ B * (2^a * 2^a) := Nat.le_mul_of_pos_right _ (by positivity)
         _ = S := by ring
  have hval : (word (bits := w) (blocks X s).val).val =
      (X.baseIndex s.1).val * 2^g + (bitWordFinEquiv g s.2).val :=
    (Nat.mod_eq_of_lt ((blocks X s).isLt.trans_le (boundB.trans fit))).trans (blocks_val X s)
  have hr : (word (bits := w) (2^g)).val = 2^g := Nat.mod_eq_of_lt laneFit
  have hv : BinaryOp.div.eval (word (bits := w) (blocks X s).val) (word (2^g)) = word (X.baseIndex s.1).val := by
    apply Fin.ext
    change ((_ : W w).val / (_ : W w).val) % _ = _ % _
    rw [hval,hr,Nat.mul_comm (X.baseIndex s.1).val,Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (bitWordFinEquiv g s.2).isLt,Nat.add_zero]
  have hl : BinaryOp.mod.eval (word (bits := w) (blocks X s).val) (word (2^g)) = word (bitWordFinEquiv g s.2).val := by
    apply Fin.ext
    change ((_ : W w).val % (_ : W w).val) % _ = _ % _
    rw [hval,hr,Nat.mul_add_mod_of_lt (bitWordFinEquiv g s.2).isLt]
  change (if (ties k).1 then q 1 else q 7) + (((BinaryOp.div.eval _ (word (2^g)) * word (2^a) + word (tieTarget (ties k)).val) * word (2^g) +
    BinaryOp.mod.eval _ (word (2^g))) * word (2^a) + word (tieSource (ties k)).val) = _
  rw [hv,hl,mul_word,add_word,mul_word,add_word,mul_word,add_word,← source_key X s (ties k)]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt (idWord O fit (halfSlot X s (ties k))).isLt)

private theorem dst_eq (i : Fin B) (k : Fin t) : dst P k i = out + word (i.val*t+k.val) := by
  change out + (word i.val * word t + word k.val) = _
  rw [mul_word,add_word]

private theorem dst_val (room : out.val+B*t ≤ 2^w) (i : Fin B) (k : Fin t) :
    (dst P k i).val = out.val + i.val*t + k.val := by
  rw [dst_eq X ties q out i k,Fin.val_add]
  have h := pack_lt i.isLt k.isLt
  change (out.val + ((i.val*t+k.val) % (2^w))) % (2^w) = _
  rw [Nat.mod_eq_of_lt (by omega : i.val*t+k.val < 2^w),Nat.mod_eq_of_lt (by omega),Nat.add_assoc]

private theorem layout (fit : S ≤ 2^w) (laneFit : 2^g < 2^w)
    (room : out.val+B*t ≤ 2^w) (apart : Apart (t := t) X q out) : Layout P B := by
  constructor
  · intro k j i l he
    let s := (blocks X).symm i
    have hi : i = blocks X s := ((blocks X).apply_symm_apply i).symm
    have hsrc := src_eq X ties q out fit laneFit k s
    rw [← hi] at hsrc
    have hrange := dst_val X ties q out room l j
    let z := idWord O fit (halfSlot X s (ties k))
    have hz : z.val < S := (numbered O (halfSlot X s (ties k))).isLt
    have choose : (src P k i).val < out.val ∨ out.val+B*t ≤ (src P k i).val := by
      rw [hsrc]
      cases h : (ties k).1 with
      | false => exact apart 7 (.inr rfl) z hz
      | true => exact apart 1 (.inl rfl) z hz
    rw [he,hrange] at choose
    have := pack_lt l.isLt j.isLt
    omega
  · intro k j i l he
    have h := congrArg Fin.val he
    rw [dst_val X ties q out room i k,dst_val X ties q out room l j] at h
    have key : i.val*t+k.val = l.val*t+j.val := by omega
    have hkj : k=j := Fin.ext ((Nat.mul_add_mod_of_lt k.isLt).symm.trans
      ((congrArg (· % t) key).trans (Nat.mul_add_mod_of_lt j.isLt)))
    subst j
    exact ⟨rfl,Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt k.isLt) (Nat.add_right_cancel key))⟩

/-- Recover the exact tie width from the completed external segment pass. At an
incoming half-slot, its own destination identifier is the incoming-width key. -/
theorem read_demand (fit : S ≤ 2^w) (laneFit : 2^g < 2^w)
    (data : RefreshRAM.Input w) (dir : Directory (splitSlots X) O (splitWidths X) q data fit)
    (done : RefreshRAM.AtCursor q S data ref S)
    (inc : ∀ e : DyadicArc X.Base (BitWord g) a,
      (RefreshRAM.cell q ref 7 (idWord O fit (oldPortMatching (splitSlots X) (bitWordFinEquiv a) e))).val =
        (outgoingRecord (splitSlots X) (bitWordFinEquiv a) (splitWidths X) e).width)
    (k : Fin t) (s : X.Base × BitWord g) :
    (ref (src P k (blocks X s)).val).val =
      blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) s (ties k) := by
  rw [src_eq X ties q out fit laneFit k s]
  let e := halfSlot X s (ties k)
  let perm := oldPortMatching (splitSlots X) (bitWordFinEquiv a)
  change (ref ((if (ties k).1 then q 1 else q 7) + idWord O fit e).val).val =
    internalWidth perm (groupedWidths (bitWordFinEquiv a) (splitWidths X)) s (ties k)
  cases h : (ties k).1 with
  | true =>
    simp [h,internalWidth]
    exact (congrArg Fin.val (done.old (idWord O fit e) (numbered O e).isLt)).trans (dir.old e)
  | false =>
    have hr := inc (perm.symm e)
    change (RefreshRAM.cell q ref 7 (idWord O fit (perm (perm.symm e)))).val = _ at hr
    rw [Equiv.apply_symm_apply] at hr
    simp [h,internalWidth]
    exact hr

/-- Execute all fixed tie scans from the terminal segment directory. The
motif verifier reads exactly the graph's demand function at each row base.
The cost is three calls-plus-probes per pair of a block and a tie. -/
theorem demand_table (fit : S ≤ 2^w) (laneFit : 2^g < 2^w) (room : out.val+B*t ≤ 2^w)
    (apart : Apart (t := t) X q out)
    (data : RefreshRAM.Input w) (dir : Directory (splitSlots X) O (splitWidths X) q data fit)
    (done : RefreshRAM.AtCursor q S data ref S)
    (inc : ∀ e : DyadicArc X.Base (BitWord g) a,
      (RefreshRAM.cell q ref 7 (idWord O fit (oldPortMatching (splitSlots X) (bitWordFinEquiv a) e))).val =
        (outgoingRecord (splitSlots X) (bitWordFinEquiv a) (splitWidths X) e).width) :
    ∃ rs, Runs P B (List.finRange t) ref rs ∧
      (∀ s, DemandPreparation.demandAt ties (rowBase X t out s) (after ref (eventLog rs)) =
        blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) s) ∧
      (∀ addr, addr < out.val ∨ out.val+B*t ≤ addr → after ref (eventLog rs) addr = ref addr) ∧
      RAMBuckets.cost Report.probes rs = 3*B*t := by
  have lay := layout X ties q out fit laneFit room apart
  obtain ⟨rs,run,saved,cost⟩ := scans P ref lay (List.finRange t) ref (fun _ _ => False)
    ⟨fun _ _ h => h.elim, fun _ _ => rfl⟩
  refine ⟨rs,run,?_,?_,by simpa using cost⟩
  · intro s
    funext e
    obtain ⟨k,rfl⟩ := ties.surjective e
    have hrow := saved.rows k (blocks X s) (.inr (List.mem_finRange k))
    have val := (congrArg Fin.val hrow).trans (read_demand ref X ties q out fit laneFit data dir done inc k s)
    rw [dst_eq X ties q out (blocks X s) k] at val
    change ((after ref (eventLog rs)) ((out + word ((blocks X s).val*t)) +
      word (ties.symm (ties k)).val).val).val = _
    rw [Equiv.symm_apply_apply,add_assoc,add_word]
    exact val
  · intro addr outside
    apply saved.frame
    intro k i _
    rw [dst_val X ties q out room i k]
    have := pack_lt i.isLt k.isLt
    omega

end Graph

end CompressorRecords.PortRefresh.DemandScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the external fields and internal demands of a refresh

The initial state is the shared six-column incidence directory. The three external passes
produce both ends of every segment. The fixed ordered ties then copy the appropriate
outgoing or incoming width into a contiguous demand record at each port block. No term
selection or payload assignment precedes this construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh RefreshRAM NewSlots

variable {a g bits t : ℕ} (X : State a (a+g)) (T : IncidenceDirectory bits)
  (q : Fin 8 → BurstRAM.Word bits) (out : BurstRAM.Word bits) (ties : Fin t ≃ Tie (2^a))

local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "V" => Fintype.card X.Base
local notation "B" => V * 2^g
local notation "N" => V * 2^a * 2^g
local notation "S" => N * 2^a

/-- From an existing incidence directory to all numerical inputs of the block term tests.
The same output memory also retains all external widths, endpoint offsets and bundle targets. -/
theorem prepare_demands (m : Memory bits) (rep : T.Represents X m) (lanes : BurstRAM.Word bits)
    (degree : (q 0).val = 2^a) (residual : lanes.val = 2^g) (regions : Regions q S)
    (dirLayout : BundleDirectory.Layout (directoryWords q lanes T.baseOut T.shift) (V*2^a) (2^g))
    (wireApart : RefreshGather.SourcesDisjoint (gatherWords q lanes T.width) S)
    (baseApart : baseOutsideGather X (IncidenceDirectory.baseOrder X) q T.baseOut T.shift)
    (widthRoom : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^bits)
    (demandRoom : out.val+B*t ≤ 2^bits) (apart : demandApart (t := t) X q out) :
    ∃ rs m', PrepareRun X T q out ties lanes regions.fits m m' rs ∧ SegmentFields X q regions.fits m' ∧
      (∀ s, DemandPreparation.demandAt ties (DemandScan.rowBase X t out s) m' =
        blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) s) ∧
      (∀ addr, outsideLevel q S addr → (addr < out.val ∨ out.val+B*t ≤ addr) → m' addr = m addr) ∧
      RAMBuckets.cost Report.probes rs = 6*N + 12*S + 3*B*t := by
  obtain ⟨rg,rd,re,extReports⟩ := IncidenceDirectory.Represents.external_execution X T m rep q lanes degree residual
    regions dirLayout wireApart baseApart widthRoom
  have ⟨_,_,_,cost,done,frame,totals,rows⟩ := extReports
  let ext := after (after (after m (eventLog rg)) (eventLog rd)) (eventLog re)
  let A := graphInput (bits := bits) (splitSlots X) O (splitWidths X)
  have T' : Directory (splitSlots X) O (splitWidths X) q A regions.fits :=
    graphInput_directory (splitSlots X) O (splitWidths X) q degree widthRoom
  have atEnd : AtCursor q S A ext S := done
  have extData : SegmentFields X q regions.fits ext := by
    refine ⟨fun b => ?_,totals,fun e => ?_⟩
    · exact (congrArg Fin.val (atEnd.target _ (bundleWord_live O q (fit := regions.fits) degree b))).trans (T'.target b)
    · exact ⟨(congrArg Fin.val (atEnd.old _ (numbered O e).isLt)).trans (T'.old e), rows e⟩
  have ap : DemandScan.Apart (t := t) X q out := fun c hc => apart c (by rcases hc with rfl | rfl <;> decide)
  obtain ⟨ds,runD,demand,frameD,costD⟩ := DemandScan.demand_table ext X ties q out regions.fits
    (residual ▸ lanes.isLt) demandRoom ap A T' atEnd (fun e => (rows e).2.2)
  let m' := after ext (eventLog ds)
  refine ⟨(rg ++ rd ++ re) ++ ds, m', ⟨rg,rd,re,ds,extReports,runD,rfl,rfl⟩,
    extData.transfer X q (fun c hc i hi => frameD _ (apart c hc i hi)), demand,
    fun addr he hd => (frameD addr hd).trans (frame addr he), ?_⟩
  exact (RAMBuckets.cost_append Report.probes _ _).trans (congrArg₂ (· + ·) cost costD)

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshSupplyScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the chosen supply widths of every refresh block

A term record stores its grid row, repetition count, and integer payload widths in
port/expander-slot order. The internal arcs in the degree refresh have additional selector
fields, one per repetition. This pass reads the chosen term at the source's block and
writes the total width to the supply column in the site order used by the slot emitter.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.SupplyScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.Refresh Compression.DegreeRefresh NewSlots
open scoped Fin.CommRing

variable {bits : ℕ}

variable (p : Fin 7 → BurstRAM.Word bits)

theorem events_work (m : Memory bits) (i : BurstRAM.Word bits) :
    (events p m i).length = 33 ∧ countProbes (events p m i) = 3 := ⟨rfl,rfl⟩

theorem events_after (m : Memory bits) (i : BurstRAM.Word bits) :
    after m (events p m i) = writeMemory m (p 6+i) (value p m i) := rfl

set_option maxRecDepth 4096 in
private theorem visit_trace (m : Memory bits) (i : BurstRAM.Word bits) (rs : Regs bits 8) :
    ∃ out, trace p i visit rs m = some (events p m i,out,writeMemory m (p 6+i) (value p m i)) ∧
      out 0 = i+1 := by
  simp (config := {decide := true}) [visit, events, value, header, payload, block, coordinate,
    site, vertexPort, trace, Op.effect, BinaryOp.eval, Function.update]

theorem visit_native (m : Memory bits) (i : BurstRAM.Word bits) :
    let M := (template visit 0).instantiate bits p
    execute M.program 34 (M.program.start i) m [] = some ⟨events p m i,some (i+1)⟩ := by
  obtain ⟨out, ht, hret⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate bits p
  change execute M.program (1 + visit.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]; simp [hret]

private theorem step (initial m : Memory bits) {n : ℕ} (apart : Apart p n) (i : BurstRAM.Word bits)
    (hi : i.val < n) (cur : Prefix p initial m i.val) :
    Prefix p initial (writeMemory m (p 6+i) (value p m i)) (i.val+1) := by
  have same : value p m i = value p initial i := by
    rw [value, cur.frame _ (fun j hj => (apart i j hi (hj.trans hi)).2),
      cur.frame _ (fun j hj => (apart i j hi (hj.trans hi)).1)]
    rfl
  constructor
  · intro j hj
    by_cases eq : j = i
    · subst j; simpa [writeMemory] using same
    · have neq : (p 6+j).val ≠ (p 6+i).val := fun h => eq (add_left_cancel (Fin.ext h))
      rw [writeMemory, ite_eq_right neq]
      exact cur.rows j (by have := Fin.val_ne_of_ne eq; omega)
  · intro addr outside
    rw [writeMemory, ite_eq_right (outside i (by omega))]
    exact cur.frame addr (fun j hj => outside j (Nat.lt_succ_of_lt hj))

/-- Native visits extend any prefix in order, preserving all term records. -/
theorem scan_run (initial m : Memory bits) (n k calls : ℕ) (fit : n ≤ 2^bits)
    (apart : Apart p n) (cur : Prefix p initial m k) (room : k+calls ≤ n) :
    let M := (template visit 0).instantiate bits p
    ∃ rs, runSegment M.program 34 (some (Fin.ofNat (2^bits) k)) m (List.replicate calls []) = some rs ∧
      Prefix p initial (after m (eventLog rs)) (k+calls) ∧ rs.length = calls ∧
      ∀ r ∈ rs, r.events.length = 33 ∧ countProbes r.events = 3 := by
  let M := (template visit 0).instantiate bits p
  induction calls generalizing k m with
  | zero => exact ⟨[],rfl,cur,rfl,by simp⟩
  | succ s ih =>
    let i := Fin.ofNat (2^bits) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by omega)
    have next := step p initial m apart i (by omega) (hv ▸ cur)
    have hnext : i+1 = Fin.ofNat (2^bits) (k+1) := by
      apply Fin.ext; rw [Fin.val_add, Fin.val_one', hv, Nat.add_mod_mod]; rfl
    let r : Report bits := ⟨events p m i,some (i+1)⟩
    obtain ⟨rs,run,rows,hl,hw⟩ := ih (writeMemory m (p 6+i) (value p m i)) (k+1) (hv ▸ next) (by omega)
    have hm : after m (eventLog (r :: rs)) = after (writeMemory m (p 6+i) (value p m i)) (eventLog rs) := by
      change List.foldl BurstRAM.update m (events p m i ++ eventLog rs) = _
      rw [List.foldl_append]; rfl
    refine ⟨r :: rs, ?_, ?_, by simp [hl], ?_⟩
    · change runSegment M.program 34 (some i) m (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, visit_native p m i]
      simp only [M,r,events_after,hnext,run,Option.map_some]
    · simpa [hm, Nat.add_assoc, Nat.add_comm 1 s] using rows
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact events_work p m i
      · exact hw q hq

private theorem scan_cost {rs : List (Report bits)} (hw : ∀ r ∈ rs, countProbes r.events = 3) :
    RAMBuckets.cost Report.probes rs = 4*rs.length := by
  induction rs with
  | nil => simp [RAMBuckets.cost]
  | cons r rs ih =>
    change (1+countProbes r.events)+RAMBuckets.cost Report.probes rs = _
    rw [hw r (List.mem_cons_self ..), ih (fun q h => hw q (List.mem_cons_of_mem _ h)),
      List.length_cons, Nat.mul_succ]
    omega

section Dyadic

open SpectralGeometry MotifConversion

variable {a g a₀ dH : ℕ} {K : Type*} [_root_.Field K] {c₁ c₂ : ℝ}
  (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock K (expanderSupply E hdH conn) (2^a₀) c₁ c₂)
  (choice : DyadicRefreshChoice X E hdH conn F)
  (termBase : BurstRAM.Word bits) (stride : ℕ) (supplyBase : BurstRAM.Word bits)

local notation "Nₛ" => Fintype.card X.Base * 2^a * 2^g
local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "Iₛ" => blockSupplyWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) E hdH conn F choice
local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X)
local notation "pub" => params (2^a) (2^g) dH termBase stride F.selectorBits supplyBase

private theorem finPair_val {n m : ℕ} (i : Fin n) (j : Fin m) :
    (finProdFinEquiv (i,j)).val = i.val*m + j.val := by
  change j.val+m*i.val = _; ring

/-- The natural-number fields of the batch term reader, in its supply-coordinate order,
suffice to construct the word-valued inputs of this scan. -/
theorem TermFields.ofValues (m : Memory bits)
    (fit : ∀ s, (recordBase X termBase stride s).val+2+2^a*dH < 2^bits)
    (rep : ∀ s, (m ((recordBase X termBase stride s).val+1)).val = MotifConversion.repetitions F (demand s))
    (vec : ∀ s (i : Fin (2^a*dH)), (m ((recordBase X termBase stride s).val+2+i.val)).val =
      (choice s).val (finProdFinEquiv.symm i)) : TermFields X E hdH conn F choice termBase stride m := by
  have toWord (x : BurstRAM.Word bits) (v : ℕ) (h : x.val = v) : x = word v :=
    Fin.ext (h.trans (Nat.mod_eq_of_lt (h ▸ x.isLt)).symm)
  refine ⟨fit,fun s => toWord _ _ (rep s),fun s e => toWord _ _ ?_⟩
  have h := vec s (finProdFinEquiv e)
  rw [Equiv.symm_apply_apply] at h
  rw [show (finProdFinEquiv e).val = e.1.val*dH+e.2.val from finPair_val e.1 e.2] at h
  simpa only [Nat.add_assoc] using h

private theorem unpack {x d : BurstRAM.Word bits} {hi lo : ℕ} (h : x.val = hi*d.val+lo) (hl : lo < d.val) :
    (BinaryOp.div.eval x d).val = hi ∧ (BinaryOp.mod.eval x d).val = lo := by
  have hd : 0 < d.val := Nat.zero_lt_of_lt hl
  have hq : x.val / d.val = hi := by rw [h, Nat.mul_comm hi, Nat.mul_add_div hd, Nat.div_eq_of_lt hl, Nat.add_zero]
  exact ⟨(Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)).trans hq,
    (Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)).trans (h ▸ Nat.mul_add_mod_of_lt hl)⟩

/-- The runtime quotient/remainder operations recover the block number and payload
coordinate from the site/slot cursor. -/
private theorem addresses (dims : Fits (dH := dH) X bits)
    (s : (X.Base × BitWord g) × Fin (2^a)) (k : Fin dH) :
    let i : BurstRAM.Word bits := word ((O s).val*dH+k.val)
    header pub i = recordBase X termBase stride s.1 ∧ coordinate pub i = word (s.2.val*dH+k.val) := by
  let i : BurstRAM.Word bits := word ((O s).val*dH+k.val)
  have hlt : (O s).val*dH+k.val < Nₛ*dH := finPair_val (O s) k ▸ (finProdFinEquiv (O s,k)).isLt
  have hv : i.val = (O s).val*dH+k.val := Nat.mod_eq_of_lt (hlt.trans_le dims.rows)
  have h₀ : (pub 0).val = 2^a := Nat.mod_eq_of_lt dims.ports
  have h₁ : (pub 1).val = 2^g := Nat.mod_eq_of_lt dims.lanes
  have h₂ : (pub 2).val = dH := Nat.mod_eq_of_lt dims.degree
  have hk := unpack (d := pub 2) (by simpa only [h₂] using hv) (by rw [h₂]; exact k.isLt)
  have hs : (site pub i).val = ((X.baseIndex s.1.1).val * 2^a + s.2.val)*(pub 1).val +
      (bitWordFinEquiv g s.1.2).val := by rw [site, hk.1, sites_val, h₁]
  have hl := unpack hs (by rw [h₁]; exact (bitWordFinEquiv g s.1.2).isLt)
  have hb := unpack (d := pub 0) (by simpa only [h₀] using hl.1) (by rw [h₀]; exact s.2.isLt)
  have block_eq : block pub i = word ((X.baseIndex s.1.1).val*2^g + (bitWordFinEquiv g s.1.2).val) := by
    apply Fin.ext
    rw [block, vertexPort, Fin.val_add, Fin.val_mul, hb.1, hl.2, h₁, Nat.mod_add_mod]
    rfl
  refine ⟨?_,?_⟩
  · change pub 3 + block pub i * pub 4 = _
    rw [block_eq]; rfl
  · apply Fin.ext
    change (coordinate pub i).val = _ % _
    rw [coordinate, vertexPort, Fin.val_add, Fin.val_mul, hb.2, hk.2, h₂, Nat.mod_add_mod]

private theorem physical_addresses (dims : Fits (dH := dH) X bits)
    (s : (X.Base × BitWord g) × Fin (2^a)) (k : Fin dH)
    (fit : (recordBase X termBase stride s.1).val+2+2^a*dH < 2^bits) :
    let i : BurstRAM.Word bits := word ((O s).val*dH+k.val)
    (header pub i+1).val = (recordBase X termBase stride s.1).val+1 ∧
    (payload pub i).val = (recordBase X termBase stride s.1).val+2+s.2.val*dH+k.val := by
  let i : BurstRAM.Word bits := word ((O s).val*dH+k.val)
  let b := recordBase X termBase stride s.1
  change b.val+2+2^a*dH < 2^bits at fit
  have hk : s.2.val*dH+k.val < 2^a*dH := finPair_val s.2 k ▸ (finProdFinEquiv (s.2,k)).isLt
  have h : (b+1).val = b.val+1 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2^bits by omega), Nat.mod_eq_of_lt (by omega)]
  have hp : (b + (word (s.2.val*dH+k.val) + 2)).val = b.val+2+s.2.val*dH+k.val := by
    have htwo : (2 : BurstRAM.Word bits).val = 2 := Nat.mod_eq_of_lt (show 2 < 2^bits by omega)
    have hidx : s.2.val*dH+k.val < 2^bits := by omega
    have hidx' : s.2.val*dH+k.val+2 < 2^bits := by omega
    have haddr : b.val+(s.2.val*dH+k.val+2) < 2^bits := by omega
    rw [Fin.val_add, Fin.val_add, Fin.val_ofNat, htwo, Nat.mod_eq_of_lt hidx,
      Nat.mod_eq_of_lt hidx', Nat.mod_eq_of_lt haddr]
    omega
  obtain ⟨hblock,hcoord⟩ := addresses X E hdH conn F termBase stride supplyBase dims s k
  change (header pub i+1).val = _ ∧ (header pub i+(coordinate pub i+2)).val = _
  rw [hblock, hcoord]
  exact ⟨h,hp⟩

/-- A strided term region and a disjoint contiguous supply region satisfy the separation
needed by the physical sweep. Either order of the two regions is allowed. -/
theorem apart_of_intervals (dims : Fits (dH := dH) X bits) (rowFits : 2+2^a*dH ≤ stride)
    (termFit : termBase.val + (Fintype.card X.Base * 2^g)*stride < 2^bits)
    (outFit : supplyBase.val + Nₛ*dH ≤ 2^bits)
    (sep : termBase.val + (Fintype.card X.Base * 2^g)*stride ≤ supplyBase.val ∨
      supplyBase.val + Nₛ*dH ≤ termBase.val) : Apart pub (Nₛ*dH) := by
  intro i j hi hj
  let pos := (finProdFinEquiv (m := Nₛ) (n := dH)).symm ⟨i.val,hi⟩
  let s := (O).symm pos.1
  let k := pos.2
  let key := (X.baseIndex s.1.1).val*2^g + (bitWordFinEquiv g s.1.2).val
  have hkey : key < Fintype.card X.Base * 2^g := by
    simpa only [key, finPair_val] using (finProdFinEquiv (X.baseIndex s.1.1,bitWordFinEquiv g s.1.2)).isLt
  have hroom := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hkey)
  rw [Nat.succ_mul] at hroom
  have hb : (recordBase X termBase stride s.1).val = termBase.val + key*stride := by
    change (termBase.val + ((key % 2^bits)*(stride % 2^bits)) % 2^bits) % 2^bits = _
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  have idx : (O s).val*dH+k.val = i.val := by
    have hh : (finProdFinEquiv pos).val = i.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨i.val,hi⟩)
    rw [show (finProdFinEquiv pos).val = pos.1.val*dH+pos.2.val from finPair_val ..] at hh
    simpa only [s,k,Equiv.apply_symm_apply] using hh
  have hid : word ((O s).val*dH+k.val) = i := by rw [idx]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hout : (pub 6 + j).val = supplyBase.val+j.val :=
    Nat.mod_eq_of_lt (show supplyBase.val + j.val < 2^bits by omega)
  have hrow : (recordBase X termBase stride s.1).val+2+2^a*dH < 2^bits := by omega
  have hk : s.2.val*dH+k.val < 2^a*dH := finPair_val s.2 k ▸ (finProdFinEquiv (s.2,k)).isLt
  obtain ⟨hrep,hpay⟩ := physical_addresses X E hdH conn F termBase stride supplyBase dims s k hrow
  rw [hid] at hrep hpay
  rw [hrep,hpay,hout,hb]
  constructor <;> omega

/-- Each computed value is the actual selected supply width including selector bits. -/
theorem read_supply (m : Memory bits) (terms : TermFields X E hdH conn F choice termBase stride m)
    (dims : Fits (dH := dH) X bits) (s : (X.Base × BitWord g) × Fin (2^a)) (k : Fin dH) :
    value pub m (word ((O s).val*dH+k.val)) = word (Iₛ s.1 (s.2,k)) := by
  obtain ⟨hrep,hpay⟩ := physical_addresses X E hdH conn F termBase stride supplyBase dims s k (terms.fits s.1)
  rw [value,hrep,hpay,terms.payload s.1 (s.2,k),terms.repetitions]
  apply Fin.ext
  change ((word ((choice s.1).val (s.2,k)) : BurstRAM.Word bits) + word (repetitions F (demand s.1)) *
    word F.selectorBits).val = (((choice s.1).val (s.2,k)) + repetitions F (demand s.1)*F.selectorBits) % _
  simp [Fin.val_add, Fin.val_mul, word, Nat.mod_add_mod, Nat.mod_mul_mod]

/-- Full table for the expander slots of the selected branch, with one native call and
three probes per row, and the exact frame for the shared memory. -/
theorem supply_pass (m : Memory bits) (terms : TermFields X E hdH conn F choice termBase stride m)
    (dims : Fits (dH := dH) X bits) (apart : Apart pub (Nₛ*dH))
    (widthFit : ∀ (s : (X.Base × BitWord g) × Fin (2^a)) (k : Fin dH), Iₛ s.1 (s.2,k) < 2^bits) :
    let M := (template visit 0).instantiate bits pub
    ∃ rs, runSegment M.program 34 (some 0) m (List.replicate (Nₛ*dH) []) = some rs ∧
      (∀ s (k : Fin dH), ((after m (eventLog rs)) (supplyBase + word ((O s).val*dH+k.val)).val).val = Iₛ s.1 (s.2,k)) ∧
      (∀ addr, Outside pub (Nₛ*dH) addr → after m (eventLog rs) addr = m addr) ∧
      RAMBuckets.cost Report.probes rs = 4*(Nₛ*dH) ∧ rs.length = Nₛ*dH ∧
      ∀ r ∈ rs, r.events.length = 33 ∧ countProbes r.events = 3 := by
  have init : Prefix pub m m 0 := ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  obtain ⟨rs,run,done,hl,hw⟩ := scan_run pub m m (Nₛ*dH) 0 (Nₛ*dH) dims.rows apart init (by simp)
  refine ⟨rs,run,?_,by simpa using done.frame,(scan_cost (fun r h => (hw r h).2)).trans (by rw [hl]),hl,hw⟩
  intro s k
  let i : BurstRAM.Word bits := word ((O s).val*dH+k.val)
  have hk : (O s).val*dH+k.val < Nₛ*dH := finPair_val (O s) k ▸ (finProdFinEquiv (O s,k)).isLt
  have hi : i.val < Nₛ*dH := (Nat.mod_le ..).trans_lt hk
  have stored := done.rows i (by simpa only [Nat.zero_add] using hi)
  change ((after m (eventLog rs)) (pub 6+i).val).val = _
  rw [stored, read_supply X E hdH conn F choice termBase stride supplyBase m terms dims s k]
  exact Nat.mod_eq_of_lt (widthFit s k)

end Dyadic
end CompressorRecords.PortRefresh.SupplyScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshFinish
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Completing a degree refresh from its selected term records

The selected payloads and repetition headers determine all expander widths. The fixed
expander table then gives their endpoint slots. The actual incidence scans consume those
fields and the retained external bundle directory, and the lane-zero scan recovers the base
slots of the chosen next state. Each stage receives the preceding stage's physical memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Finish

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry NewSlots

variable {bits a a₀ g dH : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)
  (q : Fin 8 → W bits) (termBase : W bits) (stride : ℕ) (I : AllSlots.Tables bits)
  (T : IncidenceDirectory bits)

local notation "Y" => dyadicRefreshNext X E hdH conn F hD hd choice
local notation "N" => Fintype.card X.Base * 2^a * 2^g
local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "Iₛ" => blockSupplyWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) E hdH conn F choice
local notation "supplyPub" => SupplyScan.params (2^a) (2^g) dH termBase stride F.selectorBits I.supply

private theorem append_memory (m : Memory bits) (x y : List (Report bits)) :
    after m (eventLog (x++y)) = after (after m (eventLog x)) (eventLog y) := by
  change List.foldl BurstRAM.update m ((x++y).flatMap Report.events) = _
  rw [List.flatMap_append,List.foldl_append]; rfl

/-- The supply pass and fixed expander ROM produce exactly the inputs read
by the subsequent slot workers, in their actual shared memory. -/
theorem supply_and_rom (m : Memory bits) (fit : N*2^a ≤ 2^bits) (segments : SegmentFields X q fit m)
    (terms : SupplyScan.TermFields X E hdH conn F choice termBase stride m)
    (layout : Layout X E hdH conn F hD hd choice q termBase stride I T)
    (widthFit : ∀ (s : (X.Base × BitWord g) × Fin (2^a)) (k : Fin dH), Iₛ s.1 (s.2,k) < 2^bits) :
    ∃ ss es,
      let m₁ := after m (eventLog ss)
      let m₂ := after m₁ (eventLog es)
      runSegment ((template SupplyScan.visit 0).instantiate bits supplyPub).program 34
        (some 0) m (List.replicate (N*dH) []) = some ss ∧
      ExpanderROM.runRows E I (some 0) m₁ (List.finRange (2^a*dH)) = some es ∧
      AllSlots.SourceTables X E hdH conn F choice I m₂ ∧
      (∀ addr, Outside X E hdH conn F hD hd choice termBase stride I T addr → m₂ addr = m addr) ∧
      RAMBuckets.cost Report.probes ss = 4*(N*dH) ∧ RAMBuckets.cost Report.probes es = 3*(2^a*dH) := by
  have dims : SupplyScan.Fits (dH := dH) X bits :=
    ⟨layout.dims.ports,layout.dims.lanes,lt_of_lt_of_le (by omega : dH < 2^a₀) layout.dims.degree.le,
      (Nat.mul_le_mul_left _ (by omega : dH ≤ 2^a₀)).trans layout.dims.ids⟩
  obtain ⟨ss,srun,swidth,sframe,scost,_,_⟩ := SupplyScan.supply_pass X E hdH conn F choice
    termBase stride I.supply m terms dims layout.supplyApart widthFit
  let m₁ := after m (eventLog ss)
  let es := (List.finRange (2^a*dH)).map (ExpanderROM.report E I)
  let m₂ := after m₁ (eventLog es)
  obtain ⟨erun,rom,rframe,rcost⟩ := ExpanderROM.initialize_expander E I layout.romRegions m₁
  have preFrame (addr : ℕ) (ho : Outside X E hdH conn F hD hd choice termBase stride I T addr) :
      m₂ addr = m addr := (rframe addr ho.rom.1 ho.rom.2).trans (sframe addr ho.supply)
  have seg₂ : SegmentFields X q fit m₂ :=
    segments.transfer X q (fun c hc j hj => preFrame _ (layout.segments c hc j hj))
  have index (s : (X.Base × BitWord g) × Fin (2^a)) : word (bits := bits) (O s).val = bundleWord O fit s :=
    Fin.ext (Nat.mod_eq_of_lt (bundleWord O fit s).isLt)
  have src : AllSlots.SourceTables X E hdH conn F choice I m₂ := by
    constructor
    · intro b; rw [layout.targetBase,index]; exact seg₂.target b
    · intro b; rw [layout.totalBase,index]; exact seg₂.total b
    · exact rom.targetPort
    · exact rom.reverseSlot
    · intro s k
      let i : W bits := word ((O s).val*dH+k.val)
      have num : (finProdFinEquiv (O s,k)).val = (O s).val*dH+k.val := by change k.val+dH*(O s).val = _; ring
      have hi : i.val < N*dH := (Nat.mod_le ..).trans_lt (num ▸ (finProdFinEquiv (O s,k)).isLt)
      have ho := layout.romSupply i hi
      change (m₂ (I.supply+i).val).val = _
      rw [show m₂ (I.supply+i).val = m₁ (I.supply+i).val from rframe _ ho.1 ho.2]
      exact swidth s k
  exact ⟨ss,es,srun,erun,src,preFrame,scost,rcost⟩

/-- From selected term records and the old segment fields, the post-term phase produces
the six-column incidence directory of the chosen dyadic state. The final memory retains
the segment offsets and preserves every address outside the reserved output columns. -/
theorem finish (m : Memory bits) (fit : N*2^a ≤ 2^bits) (segments : SegmentFields X q fit m)
    (terms : SupplyScan.TermFields X E hdH conn F choice termBase stride m)
    (layout : Layout X E hdH conn F hD hd choice q termBase stride I T)
    (widthFit : ∀ (s : (X.Base × BitWord g) × Fin (2^a)) (k : Fin dH), Iₛ s.1 (s.2,k) < 2^bits) :
    ∃ rs, Run X E hdH conn F hD hd choice termBase stride I T m rs ∧
      T.Represents Y (after m (eventLog rs)) ∧ SegmentFields X q fit (after m (eventLog rs)) ∧
      (∀ addr, Outside X E hdH conn F hD hd choice termBase stride I T addr → after m (eventLog rs) addr = m addr) ∧
      RAMBuckets.cost Report.probes rs =
        4*(N*dH) + 3*(2^a*dH) + ((6+7*dH+4*(2^a₀-(dH+1)))*X.positions + 5*BaseOutput.baseCount Y) := by
  obtain ⟨ss,es,srun,erun,src,preFrame,scost,rcost⟩ :=
    supply_and_rom X E hdH conn F hD hd choice q termBase stride I T m fit segments terms layout widthFit
  let m₁ := after m (eventLog ss)
  let m₂ := after m₁ (eventLog es)
  obtain ⟨os,bs,orun,brun,rep,iframe,icost⟩ :=
    incidence_output X E hdH conn F hD hd choice I T m₂ src layout.dims layout.incidence layout.slotReads
  let rs := ss ++ es ++ (os ++ bs)
  have finalMem : after m (eventLog rs) = after (after m₂ (eventLog os)) (eventLog bs) := by
    simp only [rs,m₂,m₁,append_memory]
  have frame (addr) (ho : Outside X E hdH conn F hD hd choice termBase stride I T addr) :
      after m (eventLog rs) addr = m addr := by
    rw [finalMem]
    exact (iframe addr ho.actual ho.base).trans (preFrame addr ho)
  refine ⟨rs,⟨ss,es,os,bs,rfl,srun,erun,orun,brun⟩,finalMem ▸ rep,
    segments.transfer X q (fun c hc i hi => frame _ (layout.segments c hc i hi)),frame,?_⟩
  change RAMBuckets.cost Report.probes ((ss++es)++(os++bs)) = _
  rw [RAMBuckets.cost_append,RAMBuckets.cost_append,scost,rcost,icost]

end CompressorRecords.PortRefresh.Finish

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed allocation of one degree-refresh level

Seven equal-capacity segment columns are followed by dense demands, strided terms,
selected expander supplies, the two fixed expander columns, and the next state's six
incidence columns. The one-past-the-end word count bounds the complete allocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Allocation

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry NewSlots

namespace Plan

variable (P : Plan)

theorem output_column (bits : ℕ) (c : Fin 6) :
    (P.output bits).column c = word (P.next+c.val*P.capacity) := by fin_cases c <;> rfl

private theorem address_val {bits head len : ℕ} (fit : head+len ≤ 2^bits)
    (j : W bits) (hj : j.val < len) : (word head+j).val = head+j.val := by
  rw [Fin.val_add,show (word (bits := bits) head).val = head from Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem scratch_addr {bits : ℕ} (room : P.demand ≤ 2^bits) (c : Fin 8) (hc : c ≠ 0)
    (j : W bits) (hj : j.val < P.segments) : (P.scratch bits c+j).val < P.demand := by
  have h := Nat.mul_le_mul_right P.segments (show (c.val-1)+1 ≤ 7 by have := c.isLt; omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  change P.start+7*P.segments ≤ 2^bits at room
  rw [scratch,ite_eq_right hc,address_val (len := P.segments) (by omega) _ hj]
  change _ < P.start+7*P.segments
  omega

private theorem column_addr {bits : ℕ} (room : P.stop ≤ 2^bits) (c : Fin 6)
    (j : W bits) (hj : j.val < P.capacity) : P.next ≤ ((P.output bits).column c+j).val := by
  have h := Nat.mul_le_mul_right P.capacity c.isLt
  rw [Nat.succ_mul] at h
  rw [output_column,address_val (len := P.capacity) (by dsimp only [stop] at room; omega) _ hj]
  omega

/-- Every actual or base output column lies inside the final six-column allocation. -/
theorem column_interval {bits : ℕ} (room : P.stop ≤ 2^bits) (c : Fin 6) (j : W bits)
    (hj : j.val < P.capacity) :
    P.next ≤ ((P.output bits).column c+j).val ∧ ((P.output bits).column c+j).val < P.stop := by
  have h := Nat.mul_le_mul_right P.capacity c.isLt
  rw [Nat.succ_mul] at h
  rw [output_column,address_val (len := P.capacity) (by dsimp only [stop] at room; omega) _ hj]
  dsimp only [stop]; constructor <;> omega

end Plan

private theorem packed_lt_p0 {w N d : ℕ} (x y h : W w) (hx : x.val < N) (hy : y.val < d) (hh : h.val = d) :
    (x*h+y).val < N*d := by
  have bound := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hx)
  rw [Nat.succ_mul] at bound
  rw [Fin.val_add,Fin.val_mul,hh]
  exact (Nat.mod_le ..).trans_lt (by have := Nat.mod_le (x.val*d) (2^w); omega)

private theorem read_before_next {bits D R dH d₀ N : ℕ} (P : Plan) (T : IncidenceDirectory bits)
    (room : P.stop ≤ 2^bits) (ports : D = P.ports) (degree : dH = P.expander)
    (sites : N = P.sites) (hports : D < 2^bits) (hh : dH < 2^bits) (hD : 0 < D)
    (sbound : N ≤ P.segments) (i : Fin N) (k : RefreshSlot dH d₀)
    (x : W bits) (used : x ∈ NewSlots.inputs (kindOf k) (AllSlots.words D R (P.inputs bits) T k) (word i.val)) :
    x.val < P.next := by
  let b : W bits := word i.val
  have hb : b.val < N := (Nat.mod_le ..).trans_lt i.isLt
  have hnext : P.next ≤ 2^bits := by dsimp only [Plan.stop] at room; omega
  have ord₁ : P.demand ≤ P.supply := by dsimp only [Plan.supply,Plan.term]; omega
  have ord₂ : P.supply+N*dH = P.targetPort := by rw [sites,degree]; rfl
  have ord₃ : P.targetPort+D*dH = P.reverseSlot := by rw [ports,degree]; rfl
  have ord₄ : P.reverseSlot+D*dH = P.next := by rw [ports,degree]; rfl
  cases k with
  | inl k =>
    change x ∈ [P.scratch bits 2+b,P.scratch bits 4+b] at used
    rcases List.mem_cons.mp used with rfl | h
    · have h := P.scratch_addr (by omega) 2 (by decide) b (hb.trans_le sbound); omega
    · obtain rfl := List.mem_singleton.mp h
      have h := P.scratch_addr (by omega) 4 (by decide) b (hb.trans_le sbound); omega
  | inr k =>
    cases k with
    | inr k => exact (List.not_mem_nil used).elim
    | inl k =>
      let p := AllSlots.words D R (P.inputs bits) T (.inr (.inl k) : RefreshSlot dH d₀)
      let v := BinaryOp.mod.eval (BinaryOp.div.eval b (p 3)) (p 0)
      have hv : v.val < D := by
        have he : (p 0).val = D := Nat.mod_eq_of_lt hports
        change (_ % (p 0).val) % (2^bits) < D
        rw [he]; exact (Nat.mod_le ..).trans_lt (Nat.mod_lt _ hD)
      have h₁ : (p 1).val = dH := Nat.mod_eq_of_lt hh
      have h₄ : (p 4).val < dH := (Nat.mod_le ..).trans_lt k.isLt
      let e := v*p 1+p 4
      let y := b*p 1+p 4
      have he : e.val < D*dH := packed_lt_p0 v _ _ hv h₄ h₁
      have hy : y.val < N*dH := packed_lt_p0 b _ _ hb h₄ h₁
      change x ∈ [word P.targetPort+e,word P.reverseSlot+e,word P.supply+y] at used
      rcases List.mem_cons.mp used with rfl | h
      · rw [Plan.address_val (len := D*dH) (by omega) _ he]; omega
      rcases List.mem_cons.mp h with rfl | h
      · rw [Plan.address_val (len := D*dH) (by omega) _ he]; omega
      obtain rfl := List.mem_singleton.mp h
      rw [Plan.address_val (len := N*dH) (by omega) _ hy]; omega

section Dyadic

variable {bits a a₀ g dH : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)
  (tieCount termStride start : ℕ)

local notation "P" => plan X a₀ dH tieCount termStride start
local notation "N" => Fintype.card X.Base * 2^a * 2^g
local notation "Y" => dyadicRefreshNext X E hdH conn F hD hd choice

private theorem sites_pos : 0 < N := by positivity

private theorem newBaseCount : Fintype.card (Y).Base = Fintype.card X.Base * 2^a := by
  change Fintype.card (X.Base × Fin (2^a)) = _; simp

/-- The packed address recipe meets every word-size and aliasing requirement for
post-term completion. No contents of the incoming memory enter the layout proof. -/
theorem finish_layout (rowSize : 2+2^a*dH ≤ termStride) (room : (P).stop ≤ 2^bits) :
    Finish.Layout X E hdH conn F hD hd choice ((P).scratch bits) (word (P).term) termStride ((P).inputs bits) ((P).output bits) := by
  have capPos : 0 < (P).capacity := Nat.mul_pos (sites_pos X) (Nat.two_pow_pos a₀)
  have nextLt : (P).next < 2^bits := by change (P).next+6*(P).capacity ≤ 2^bits at room; omega
  have h₁ : (P).demand ≤ (P).term := Nat.le_add_right ..
  have h₂ : (P).term + (Fintype.card X.Base * 2^g)*termStride = (P).supply := rfl
  have h₃ : (P).supply+N*dH = (P).targetPort := rfl
  have h₄ : (P).targetPort+2^a*dH = (P).reverseSlot := rfl
  have h₅ : (P).reverseSlot+2^a*dH = (P).next := rfl
  have h₆ : (P).start+7*(P).segments = (P).demand := rfl
  have capLt : (P).capacity < 2^bits := by change (P).next+6*(P).capacity ≤ 2^bits at room; omega
  have ncap : N ≤ (P).capacity := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a₀)
  have nseg : N ≤ (P).segments := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)
  have dg : 2^a₀ < 2^bits := (Nat.le_mul_of_pos_left _ (sites_pos X)).trans_lt capLt
  have dp : 2^a < 2^bits := by
    have hs : 2^a ≤ (P).segments := Nat.le_mul_of_pos_left _ (sites_pos X); omega
  have dr : 2^g < 2^bits := (Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos a))).trans_lt
    (ncap.trans_lt capLt)
  have eh : dH < 2^bits := by omega
  have supDims : SupplyScan.Fits (dH := dH) X bits :=
    ⟨dp,dr,eh,(Nat.mul_le_mul_left N (by omega : dH ≤ 2^a₀)).trans capLt.le⟩
  have termVal : (word (bits := bits) (P).term).val = (P).term := Nat.mod_eq_of_lt (by omega)
  have supplyVal : (((P).inputs bits).supply).val = (P).supply := Nat.mod_eq_of_lt (by omega)
  have targetVal : (((P).inputs bits).targetPort).val = (P).targetPort := Nat.mod_eq_of_lt (by omega)
  have reverseVal : (((P).inputs bits).reverseSlot).val = (P).reverseSlot := Nat.mod_eq_of_lt (by omega)
  have rb : ExpanderROM.Regions ((P).inputs bits) (2^a*dH) := by
    constructor
    · rw [targetVal]; omega
    · rw [reverseVal]; omega
    · rw [targetVal,reverseVal]; exact Or.inl h₄.le
  have sc (j : W bits) (hj : j.val < N*dH) : (((P).inputs bits).supply+j).val = (P).supply+j.val :=
    Plan.address_val (len := N*dH) (by omega) j hj
  have readonly (addr : ℕ) (ha : addr < (P).targetPort) : Finish.ROMOutside ((P).inputs bits) (2^a*dH) addr :=
    ⟨Or.inl (targetVal ▸ ha),Or.inl (by rw [reverseVal]; omega)⟩
  have anext (c : Column) (j : W bits) (hj : j.val < (P).capacity) :
      (P).next ≤ (AllSlots.columnBase ((P).output bits) c+j).val := by
    cases c with
    | outgoing => exact (P).column_addr room 3 _ hj
    | incoming => exact (P).column_addr room 4 _ hj
    | width => exact (P).column_addr room 5 _ hj
  have yn := newBaseCount X E hdH conn F hD hd choice
  refine ⟨rfl,rfl,⟨dp,dr,dg,capLt.le⟩,?_,rb,?_,?_,?_,?_⟩
  · apply SupplyScan.apart_of_intervals X E hdH conn F (word (P).term) termStride ((P).inputs bits).supply supDims rowSize
    · rw [termVal]; omega
    · rw [supplyVal]; omega
    · rw [termVal,supplyVal]; exact Or.inl h₂.le
  · intro j hj
    exact readonly _ (by rw [sc _ hj]; omega)
  · apply IncidenceDirectory.Layout.packed Y (P).next
    · rw [yn]; exact room
    · intro c
      rw [yn,(P).output_column]
      have h := Nat.mul_le_mul_right (P).capacity c.isLt
      rw [Nat.succ_mul] at h
      exact Nat.mod_eq_of_lt (show (P).next+c.val*(P).capacity < 2^bits by
        change (P).next+6*(P).capacity ≤ 2^bits at room; omega)
  · intro k i z used c j hj hz
    have hread := read_before_next (R := 2^g) P ((P).output bits) room rfl rfl rfl dp eh (Nat.two_pow_pos a)
      nseg i ((refreshSlots hd).symm k) z used
    exact (Nat.not_le_of_lt hread) ((congrArg Fin.val hz).symm ▸ anext c j hj)
  · intro c hc j hj
    let addr := ((P).scratch bits c+j).val
    have ha : addr < (P).demand := (P).scratch_addr (by omega) c hc j hj
    refine ⟨?_,readonly addr (by omega),?_,?_⟩
    · intro i hi
      have he := sc i hi
      change addr ≠ (((P).inputs bits).supply+i).val; omega
    · intro col i hi
      have hh := anext col i hi
      change addr ≠ (AllSlots.columnBase ((P).output bits) col+i).val; omega
    · intro i hi
      have hbase : BaseOutput.baseCount Y ≤ (P).capacity := by
        rw [BaseOutput.baseCount,yn]
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g))
      have hi' := hi.trans_le hbase
      have h0 := (P).column_addr room 0 i hi'
      have h1 := (P).column_addr room 1 i hi'
      have h2 := (P).column_addr room 2 i hi'
      change addr ≠ (((P).output bits).column 0+i).val ∧ addr ≠ (((P).output bits).column 1+i).val ∧
        addr ≠ (((P).output bits).column 2+i).val
      exact ⟨by omega,by omega,by omega⟩

/-- The finish phase protects all earlier arrays, including the selected term headers,
and every address beyond the six next-state incidence columns. -/
theorem outside_finish (room : (P).stop ≤ 2^bits) (addr : ℕ)
    (outside : addr < (P).supply ∨ (P).stop ≤ addr) :
    Finish.Outside X E hdH conn F hD hd choice (word (P).term) termStride ((P).inputs bits) ((P).output bits) addr := by
  have capPos : 0 < (P).capacity := Nat.mul_pos (sites_pos X) (Nat.two_pow_pos a₀)
  have s₁ : (P).supply+N*dH = (P).targetPort := rfl
  have s₂ : (P).targetPort+2^a*dH = (P).reverseSlot := rfl
  have s₃ : (P).reverseSlot+2^a*dH = (P).next := rfl
  have s₄ : (P).next+6*(P).capacity = (P).stop := rfl
  have hport : (((P).inputs bits).targetPort).val = (P).targetPort :=
    Nat.mod_eq_of_lt (show (P).targetPort < 2^bits by omega)
  have hslot : (((P).inputs bits).reverseSlot).val = (P).reverseSlot :=
    Nat.mod_eq_of_lt (show (P).reverseSlot < 2^bits by omega)
  have miss (c : Fin 6) (i : W bits) (hi : i.val < (P).capacity) :
      addr ≠ (((P).output bits).column c+i).val := by
    obtain ⟨hl,hu⟩ := (P).column_interval room c i hi
    omega
  constructor
  · intro i hi
    change addr ≠ (word (P).supply+i).val
    rw [Plan.address_val (len := N*dH) (by omega) _ hi]; omega
  · change (addr < (((P).inputs bits).targetPort).val ∨ _ ≤ addr) ∧
      (addr < (((P).inputs bits).reverseSlot).val ∨ _ ≤ addr)
    rw [hport,hslot]; constructor <;> omega
  · intro c i hi
    cases c with
    | outgoing => exact miss 3 i hi
    | incoming => exact miss 4 i hi
    | width => exact miss 5 i hi
  · intro i hi
    have hbase : BaseOutput.baseCount Y ≤ (P).capacity := by
      rw [BaseOutput.baseCount,newBaseCount X E hdH conn F hD hd choice]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g))
    exact ⟨miss 0 _ (hi.trans_le hbase),miss 1 _ (hi.trans_le hbase),miss 2 _ (hi.trans_le hbase)⟩

theorem outside_finish_of_lt_supply (room : (P).stop ≤ 2^bits) (addr : ℕ) (ha : addr < (P).supply) :
    Finish.Outside X E hdH conn F hD hd choice (word (P).term) termStride ((P).inputs bits) ((P).output bits) addr :=
  outside_finish X E hdH conn F hD hd choice tieCount termStride start room addr (.inl ha)

theorem outside_finish_of_outside (room : (P).stop ≤ 2^bits) (addr : ℕ)
    (ha : addr < start ∨ (P).stop ≤ addr) :
    Finish.Outside X E hdH conn F hD hd choice (word (P).term) termStride ((P).inputs bits) ((P).output bits) addr := by
  apply outside_finish X E hdH conn F hD hd choice tieCount termStride start room addr
  have hs : start ≤ (P).supply := by
    dsimp only [Plan.supply, Plan.term, Plan.demand]; change start ≤ start+_+_+_; omega
  exact ha.imp (fun h => h.trans_le hs) id

end Dyadic
end CompressorRecords.PortRefresh.Allocation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online row planners for a complete degree refresh

The old base-vertex and residual-lane counts, allocation start, and three
input incidence pointers are expressions over the current level header. The
port degrees, motif strides, role order and expander are fixed for a block.
Every worker's stop cursor and public bank are computed in the planner
before dispatch, in the order used by the native refresh proofs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.LevelRecipe

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry PhaseRecipe NewSlots

variable (s : Shape) (I : Input)

variable {s} (tags : Tags) (hd : s.dH+1 ≤ s.degree)

variable {termPorts G : ℕ}
  (E : RegularArcGraph (Fin s.ports) s.dH) (tieOrder : Fin s.ties ≃ Tie s.ports)
  (termBank : (Fin 4 → Expr) → Fin termPorts → Expr)

variable {w g : ℕ} (C : Context w)

variable (X : State s.a (s.a+g)) (start : ℕ) (old : IncidenceDirectory w)
local notation "P" => Allocation.plan X s.a₀ s.dH s.ties s.stride start

private theorem eval_lit (n : ℕ) : C.eval (.lit n) = word n := rfl
private theorem eval_add (x y : Expr) : C.eval (x.add y) = C.eval x + C.eval y := rfl
private theorem eval_mul (x y : Expr) : C.eval (x.mul y) = C.eval x * C.eval y := rfl
private theorem word_add (x y : ℕ) : word x + word y = word (bits := w) (x+y) :=
  Fin.ext (Nat.add_mod x y _).symm
private theorem word_mul (x y : ℕ) : word x * word y = word (bits := w) (x*y) :=
  Fin.ext (Nat.mul_mod x y _).symm

theorem addresses (h : Describes I C X start old) : Addresses (s := s) I C P := by
  have hs : C.eval (sites s I) = word (P).sites := by
    simp only [sites,eval_mul,eval_lit,h.vertices_eq,h.lanes_eq,word_mul]; rfl
  have hb : C.eval (blocks I) = word (P).blocks := by
    simp only [blocks,eval_mul,h.vertices_eq,h.lanes_eq,word_mul]; rfl
  have seg : C.eval (segments s I) = word (P).segments := by
    simp only [segments,eval_mul,hs,eval_lit,word_mul]; rfl
  have cap : C.eval (capacity s I) = word (P).capacity := by
    simp only [capacity,eval_mul,hs,eval_lit,word_mul]; rfl
  have dem : C.eval (demandStart s I) = word (P).demand := by
    simp only [demandStart,eval_add,eval_mul,h.start_eq,eval_lit,seg,word_mul,word_add]; rfl
  have trm : C.eval (termStart s I) = word (P).term := by
    simp only [termStart,eval_add,eval_mul,dem,hb,eval_lit,word_mul,word_add]; rfl
  have sup : C.eval (supplyStart s I) = word (P).supply := by
    simp only [supplyStart,eval_add,eval_mul,trm,hb,eval_lit,word_mul,word_add]; rfl
  have tgt : C.eval (targetPort s I) = word (P).targetPort := by
    simp only [targetPort,eval_add,eval_mul,sup,hs,eval_lit,word_mul,word_add]; rfl
  have rev : C.eval (reverseSlot s I) = word (P).reverseSlot := by
    simp only [reverseSlot,eval_add,eval_mul,tgt,eval_lit,word_mul,word_add]; rfl
  have nxt : C.eval (outputStart s I) = word (P).next := by
    simp only [outputStart,eval_add,eval_mul,rev,eval_lit,word_mul,word_add]; rfl
  have stop : C.eval (allocationStop s I) = word (P).stop := by
    simp only [allocationStop,eval_add,eval_mul,nxt,eval_lit,cap,word_mul,word_add]; rfl
  refine ⟨hs,hb,seg,cap,dem,trm,sup,tgt,rev,nxt,stop,fun i => ?_,fun i => ?_⟩
  · by_cases hi : i=0 <;> simp only [scratch,Allocation.Plan.scratch,hi,↓reduceIte,eval_add,eval_mul,
      eval_lit,h.start_eq,seg,word_mul,word_add] <;> rfl
  · rw [Allocation.Plan.output_column]
    simp only [column,eval_add,eval_mul,nxt,eval_lit,cap,word_mul,word_add]

theorem counters (h : Describes I C X start old) (j : Stage s) :
    C.eval j.initial = word j.first ∧ C.eval (j.stop I) = word (j.limit X start) := by
  have ha := addresses I C X start old h
  cases j with
  | supply => exact ⟨rfl,by simp only [Stage.stop,Stage.limit,eval_mul,ha.sites_eq,eval_lit,word_mul]⟩
  | base => exact ⟨rfl,by simp only [Stage.stop,Stage.limit,eval_mul,eval_lit,h.vertices_eq,word_mul]⟩
  | gather | offsets => exact ⟨rfl,ha.segments_eq⟩
  | bundles | slot _ => exact ⟨rfl,ha.sites_eq⟩
  | demand _ | term => exact ⟨rfl,ha.blocks_eq⟩
  | rom _ => exact ⟨rfl,rfl⟩

theorem termHeads_eq (h : Describes I C X start old) :
    (fun i => C.eval (termHeads s I i)) = ![word (P).demand,word s.ties,word (P).term,word s.stride] := by
  have ha := addresses I C X start old h
  funext i
  fin_cases i <;> first | exact ha.demand_eq | exact ha.term_eq | rfl

variable (termWords : (Fin 4 → W w) → Fin termPorts → W w)

theorem banks (h : Describes I C X start old)
    (ht : (fun i => C.eval (termBank (termHeads s I) i)) = termWords (fun i => C.eval (termHeads s I i)))
    (j : Stage s) (i : Fin (j.arity termPorts)) :
    C.eval (j.bank I hd E tieOrder termBank i) = j.nativeBank hd E tieOrder X start old termWords i := by
  have ha := addresses I C X start old h
  cases j with
  | gather =>
    fin_cases i <;> first | exact ha.scratch_eq 0 | exact ha.scratch_eq 1 | exact h.lanes_eq | exact h.oldWidth_eq
  | bundles =>
    fin_cases i <;> first
      | exact ha.scratch_eq 2 | exact ha.scratch_eq 3 | exact ha.scratch_eq 4
      | exact h.lanes_eq | exact h.oldOut_eq | exact h.oldShift_eq | rfl
  | offsets => exact ha.scratch_eq i
  | demand k =>
    have choice :
        C.eval (if (tieOrder k).1 then scratch s I 1 else scratch s I 7) =
          (if (tieOrder k).1 then (P).scratch w 1 else (P).scratch w 7) := by
      cases (tieOrder k).1 <;> first | exact ha.scratch_eq 1 | exact ha.scratch_eq 7
    fin_cases i <;> first | exact h.lanes_eq | exact choice | exact ha.demand_eq | rfl
  | term => exact (congrFun ht i).trans (congrFun (congrArg termWords (termHeads_eq I C X start old h)) i)
  | supply =>
    fin_cases i <;> first | exact h.lanes_eq | exact ha.term_eq | exact ha.supply_eq | rfl
  | rom _ =>
    fin_cases i <;> first | exact ha.target_eq | exact ha.reverse_eq | rfl
  | slot k =>
    fin_cases i <;> first
      | exact h.lanes_eq | exact ha.target_eq | exact ha.reverse_eq | exact ha.supply_eq
      | exact ha.scratch_eq 2 | exact ha.scratch_eq 4 | exact ha.column_eq _ | rfl
  | base => fin_cases i <;> first | exact h.lanes_eq | exact ha.column_eq _ | rfl

include hd in
/-- Every stop cursor fits whenever the complete level allocation fits. The
proof includes the last expander ROM cursor and the lane-zero base pass. -/
theorem limit_fits (allocated : (P).stop ≤ 2^w) (j : Stage s) : j.limit X start < 2^w := by
  have capPos : 0 < (P).capacity := by
    change 0 < Fintype.card X.Base * 2^s.a * 2^g * 2^s.a₀
    positivity
  have capLt : (P).capacity < 2^w := by change (P).next+6*(P).capacity ≤ _ at allocated; omega
  have segLt : (P).segments < 2^w := by
    dsimp only [Allocation.Plan.stop,Allocation.Plan.next,Allocation.Plan.reverseSlot,
      Allocation.Plan.targetPort,Allocation.Plan.supply,Allocation.Plan.term,Allocation.Plan.demand] at allocated
    omega
  have siteLe : (P).sites ≤ (P).capacity := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have blockLe : (P).blocks ≤ (P).sites := by
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have supplyLe : (P).sites * s.dH ≤ (P).capacity := Nat.mul_le_mul_left _ (by omega : s.dH ≤ s.degree)
  have portLe : s.ports ≤ (P).sites := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g))
  cases j with
  | gather | offsets => exact segLt
  | bundles | slot _ => exact siteLe.trans_lt capLt
  | demand _ | term => exact (blockLe.trans siteLe).trans_lt capLt
  | supply => exact supplyLe.trans_lt capLt
  | rom i =>
    exact ((Nat.succ_le_of_lt i.isLt).trans (Nat.mul_le_mul_right _ portLe)).trans_lt (supplyLe.trans_lt capLt)
  | base =>
    exact (Nat.mul_le_mul_right s.degree
      (Nat.le_mul_of_pos_right (Fintype.card X.Base * s.ports) (Nat.two_pow_pos g))).trans_lt capLt

open MotifConversion

variable {k : Type*} [_root_.Field k] {K K' : ℝ} (hdH : 0 < s.dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) s.degree K K')

/-- The occurrence-indexed registry may assign the tag after enumerating the
stages. Its public operands still agree pointwise with the native proof for
the fused motif worker or the selected deterministic worker. -/
theorem motif_workerBank_eq (h : Describes I C X start old) (j : Stage s) :
    let term := TermWorker.motifPass F tieOrder (s.ports*s.dH)
    let terms := TermWorker.motifExprs F tieOrder finProdFinEquiv.symm
    ∀ i : Fin (j.worker hd term).params, C.eval (j.workerBank I hd E tieOrder term terms i) =
      j.nativeBank hd E tieOrder X start old (TermWorker.motifData F tieOrder finProdFinEquiv.symm w)
        (Fin.cast (j.worker_params hd term) i) := by
  intro term terms i
  exact banks I hd E tieOrder terms C X start old _ h
    (TermWorker.eval_motifExprs F tieOrder finProdFinEquiv.symm (termHeads s I) C.pub C.state C.memory) j _

end CompressorRecords.PortRefresh.LevelRecipe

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

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAdmitted
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The native term choices of a degree refresh

Each port block's dense demand vector is read from its generated record. A single native
call at the block ordinal selects a fixed grid row, computes the repetition count and checks the admitted
supply payload. The successful bit streams biject with the actual branch choices of the
refresh. The width threshold is fixed before the number of blocks or the old widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry MotifConversion
open NewSlots RefreshRAM
open scoped Fin.CommRing

variable {a a₀ g dH t bits : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH) (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K') (ties : Fin t ≃ Tie (2^a))

variable (X : State a (a+g)) (q : Fin 8 → BurstRAM.Word bits)
  (demandBase termBase : BurstRAM.Word bits) (stride : ℕ)

local notation "B" => Fintype.card X.Base * 2^g
local notation "D" => 2^a
local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X)

variable (wide : 2+2^a*dH ≤ stride) (sep : demandBase.val + Fintype.card X.Base * 2^g * t ≤ termBase.val)
  (room : termBase.val + Fintype.card X.Base * 2^g * stride < 2^bits)
local notation "L" => termRows X demandBase termBase stride wide sep room

private theorem termRows_base (s : X.Base × BitWord g) : (L).base (DemandScan.blocks X s) =
    SupplyScan.recordBase X termBase stride s := by
  apply Fin.ext
  change (termBase.val + (DemandScan.blocks X s).val * stride) % _ =
    (termBase + word _ * word stride).val
  rw [DemandScan.blocks_val,Fin.val_add,Fin.val_mul,Fin.val_ofNat,Fin.val_ofNat,
    Nat.mul_mod_mod,Nat.mod_mul_mod,Nat.add_mod_mod]

local notation "run" => termRun E hdH conn F ties X demandBase termBase stride

private theorem cost_reports (rs : List (Report bits)) : RAMBuckets.cost Report.probes rs =
    rs.length + countProbes (eventLog rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [RAMBuckets.cost,ih,List.length_cons]
    change 1 + countProbes r.events + (rs.length + countProbes (eventLog rs)) =
      rs.length + 1 + countProbes (r.events ++ eventLog rs)
    rw [DemandPreparation.probes_append]; omega

include wide sep room in
/-- Each selected branch produces its grid IDs, repetition words and payload coordinates
through native calls. Every term field survives the complete pass. -/
theorem term_pass (m : Memory bits) (M : ℕ)
    (bound : termConstant E hdH conn F ties + 4*Nat.clog 2 (M+1) ≤ bits)
    (hw : ∀ s e, demand s e ≤ M)
    (prepared : ∀ s, DemandPreparation.demandAt ties (DemandScan.rowBase X t demandBase s) m = demand s)
    (cap : ℕ) (hcap : TermWorker.budget F t (D*dH) bits M ≤ cap) (choice : DyadicRefreshChoice X E hdH conn F) :
    ∃ rs, run cap (blockTapes E hdH conn F X choice bits) m = some rs ∧
      SupplyScan.TermFields X E hdH conn F choice termBase stride (after m (eventLog rs)) ∧
      (∀ s, TermRecordScan.Fields F finProdFinEquiv.symm (fun _ => zero_lt_one)
        (demand s) (choice s).val (SupplyScan.recordBase X termBase stride s) (after m (eventLog rs))) ∧
      (∀ addr, (addr < termBase.val ∨ termBase.val + B * stride ≤ addr) → after m (eventLog rs) addr = m addr) ∧
      RAMBuckets.cost Report.probes rs ≤ B * (1 + TermRecordScan.probesPerRow F t (D*dH)) ∧
      (eventLog rs).length ≤ B * TermWorker.budget F t (D*dH) bits M := by
  let d := fun i : Fin B => demand ((DemandScan.blocks X).symm i)
  have h := (TermWorker.scan_native F ties finProdFinEquiv.symm (fun _ => zero_lt_one) massPos).choose_spec
    B M bits bound L (termAddresses demandBase termBase stride t)
    (TermWorker.addresses_strided demandBase.val termBase.val t stride le_rfl wide sep room) d
    (fun i => hw _) m (termInputs ties X demandBase termBase stride wide sep room m prepared) cap hcap
  dsimp only at h
  obtain ⟨rs,hr,fields,frame,_,nr,_,probes,steps⟩ := h.2 (blockChoicesEquiv E hdH conn F X choice)
  have hs (s) := fields (DemandScan.blocks X s)
  have hs' (s : X.Base × BitWord g) : TermRecordScan.Fields F finProdFinEquiv.symm (fun _ => zero_lt_one)
      (demand s) (choice s).val (SupplyScan.recordBase X termBase stride s) (after m (eventLog rs)) := by
    have hv := congrArg (fun b => (choice b).val) ((DemandScan.blocks X).symm_apply_apply s)
    simpa only [d, blockChoicesEquiv, Equiv.piCongrLeft'_apply,Equiv.symm_apply_apply,termRows_base,hv] using hs s
  have tf := SupplyScan.TermFields.ofValues X E hdH conn F choice termBase stride (after m (eventLog rs))
    (fun s => (termRows_base X demandBase termBase stride wide sep room s) ▸ (L).termFits (DemandScan.blocks X s))
    (fun s => (hs' s).2.1) (fun s => (hs' s).2.2)
  refine ⟨rs,hr,tf,hs',fun addr ha => frame addr (fun i => ?_),?_,steps⟩
  · change addr < ((L).base i).val ∨ ((L).base i).val + 2 + D*dH ≤ addr
    have hi := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    have hb : ((L).base i).val = termBase.val + i.val*stride := Nat.mod_eq_of_lt (by omega)
    rw [hb]; omega
  · rw [cost_reports,nr,Nat.mul_add,Nat.mul_one]
    omega

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native construction of a complete degree-refresh level

The sole data input is a represented old incidence directory. On each legal branch, the
program prepares both segment endpoints, reads the block demands, chooses admitted terms,
installs their supply widths and builds the next six incidence columns. All arrays use
the packed allocation, with a single end-address bound. The same final memory retains the
individual demands, selected grid rows, repetition counts and payload coordinates used by
the local history tests.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Build

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry MotifConversion
open NewSlots RefreshRAM Allocation

variable {bits a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (T : IncidenceDirectory bits) (start stride : ℕ)

local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P bits
local notation "Iₛ" => blockSupplyWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) E hdH conn F choice
local notation "Y" => dyadicRefreshNext X E hdH conn F hD hd choice
local notation "N" => Fintype.card X.Base * 2^a * 2^g
local notation "B" => Fintype.card X.Base * 2^g
local notation "S" => N*2^a
local notation "sourceBase" => word (bits := bits) (Plan.demand P)
local notation "termBase" => word (bits := bits) (Plan.term P)
local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X)

private theorem append_memory (m : Memory bits) (x y : List (Report bits)) :
    after m (eventLog (x++y)) = after (after m (eventLog x)) (eventLog y) := by
  change List.foldl BurstRAM.update m ((x++y).flatMap Report.events) = _
  rw [List.flatMap_append,List.foldl_append]; rfl

private theorem prepare_memory {q : Fin 8 → W bits} {base lanes : W bits} {fit : S ≤ 2^bits}
    {m m' : Memory bits} {rs : List (Report bits)} (run : PrepareRun X T q base ties lanes fit m m' rs) :
    m' = after m (eventLog rs) := by
  rcases run with ⟨rg,rd,re,ds,_,_,rfl,rfl⟩
  simp only [append_memory]

/-- In particular, the actual phase reports have a uniform linear charge in the number
of positions, independently of the old or selected wire widths. -/
theorem charge_le_positions :
    charge (t := t) X E hdH conn F hD hd choice ≤ chargeFactor E hdH conn F t * X.positions := by
  have pos : N = X.positions := bundleCount_positions X (IncidenceDirectory.baseOrder X)
  have blocks : B ≤ N := by
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a))
  have ports : 2^a ≤ N := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g))
  have sites : Fintype.card X.Base * 2^a ≤ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g)
  have baseCount : BaseOutput.baseCount Y = (Fintype.card X.Base * 2^a)*2^a₀ := by
    change Fintype.card (X.Base × Fin (2^a)) * _ = _
    simp only [Fintype.card_prod,Fintype.card_fin]
  have c₁ := Nat.mul_le_mul_right (3*t) blocks
  have c₂ := Nat.mul_le_mul_right (1+TermRecordScan.probesPerRow F t (2^a*dH)) blocks
  have c₃ := Nat.mul_le_mul_right (3*dH) ports
  have c₄ := Nat.mul_le_mul_right (5*2^a₀) sites
  unfold charge chargeFactor
  rw [baseCount,← pos]
  simp only [Nat.add_mul]
  linarith only [c₁,c₂,c₃,c₄]

private theorem bounds (nextWidth : (Y).maxWireWidth < 2^bits) :
    (∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^bits) ∧
    (∀ (b : (X.Base × BitWord g) × Fin (2^a)) (i : Fin dH), Iₛ b.1 (b.2,i) < 2^bits) := by
  have h (b : (X.Base × BitWord g) × Fin (2^a)) (slot : RefreshSlot dH (2^a₀)) :=
    ((Y).width_le_maxWireWidth (refreshedCoordinates.symm (b, refreshSlots hd slot))).trans_lt nextWidth
  change ∀ b slot, newWidths hd _ Iₛ (refreshedCoordinates (refreshedCoordinates.symm _)).1
    (refreshedCoordinates (refreshedCoordinates.symm (b, refreshSlots hd slot))).2 < 2^bits at h
  simp only [Equiv.apply_symm_apply,newWidths,Equiv.symm_apply_apply] at h
  exact ⟨fun b => h b (.inl 0),fun b i => h b (.inr (.inl i))⟩

private theorem demand_bound (s : X.Base × BitWord g) (e : Tie (2^a)) : demand s e ≤ X.maxWireWidth := by
  unfold blockDemandWidths internalWidth
  split <;> exact X.width_le_maxWireWidth _

/-- The packed level produces the directory of the actual selected next state, retains
all fields needed by the local history, and writes only to its reserved interval. -/
theorem build (m : Memory bits) (old : T.Represents X m)
    (before : ∀ c : Fin 6, (T.column c).val + S ≤ start)
    (wide : 2+2^a*dH ≤ stride) (room : (P).stop < 2^bits)
    (termBits : termConstant E hdH conn F ties + 4*Nat.clog 2 (X.maxWireWidth+1) ≤ bits)
    (nextWidth : (Y).maxWireWidth < 2^bits)
    (cap : ℕ) (capFit : TermWorker.budget F t (2^a*dH) bits X.maxWireWidth ≤ cap) :
    let L := prepare_layout X T a₀ dH t stride start before room
    ∃ rs, Run X E hdH conn F hD hd choice ties T start stride cap L m rs ∧
      ((P).output bits).Represents Y (after m (eventLog rs)) ∧
      Stored X E hdH conn F choice ties start stride L.regions.fits (after m (eventLog rs)) ∧
      (∀ addr, addr < start ∨ (P).stop ≤ addr → after m (eventLog rs) addr = m addr) ∧
      RAMBuckets.cost Report.probes rs ≤ charge (t := t) X E hdH conn F hD hd choice := by
  let L := prepare_layout X T a₀ dH t stride start before room
  obtain ⟨external,internal⟩ := bounds X E hdH conn F hD hd choice nextWidth
  obtain ⟨pre,m₁,prun,seg₁,demands,preFrame,pcost⟩ :=
    prepare_demands X T Q sourceBase ties m old (word (2^g)) L.degree L.lanes L.regions L.directory L.gather
      L.baseApart external L.demandRoom L.demandApart
  have pm := prepare_memory X ties T prun
  obtain ⟨terms,trun,term₂,readback₂,termFrame,tcost,_⟩ := term_pass E hdH conn F ties X sourceBase termBase
    stride wide L.demandTerm L.termRoom m₁ X.maxWireWidth termBits (demand_bound X) demands cap capFit choice
  let m₂ := after m₁ (eventLog terms)
  change ∀ addr, addr < (termBase).val ∨ (termBase).val+B*stride ≤ addr → m₂ addr = m₁ addr at termFrame
  have h₀ : start+7*S = (P).demand := rfl
  have h₁ : (P).demand+B*t = (P).term := rfl
  have h₂ : (P).term+B*stride = (P).supply := rfl
  have h₃ : (P).supply ≤ (P).stop := by dsimp only [Plan.stop,Plan.next,Plan.reverseSlot,Plan.targetPort]; omega
  have w₁ : (sourceBase).val = (P).demand := Nat.mod_eq_of_lt (by omega)
  have w₂ : (termBase).val = (P).term := Nat.mod_eq_of_lt (by omega)
  have seg₂ : SegmentFields X Q L.regions.fits m₂ :=
    seg₁.transfer X Q fun c hc i hi => termFrame _ (Or.inl (by rw [w₂]; have := ((P).scratch_interval (by omega) c hc i hi).2; omega))
  obtain ⟨post,frun,next,seg₃,postFrame,fcost⟩ := Finish.finish X E hdH conn F hD hd choice Q termBase stride
    ((P).inputs bits) ((P).output bits) m₂ L.regions.fits seg₂ term₂
    (finish_layout X E hdH conn F hD hd choice t stride start wide room.le) internal
  let rs := (pre ++ terms) ++ post
  let m₃ := after m₂ (eventLog post)
  change ∀ addr, Finish.Outside X E hdH conn F hD hd choice termBase stride ((P).inputs bits) ((P).output bits) addr → m₃ addr = m₂ addr at postFrame
  have fm : after m (eventLog rs) = m₃ := by simp only [rs,m₃,m₂,pm,append_memory]
  have low (j : ℕ) (hj : j < (P).supply) : m₃ j = m₂ j :=
    postFrame j (outside_finish_of_lt_supply X E hdH conn F hD hd choice t stride start room.le j hj)
  have daddr (s : X.Base × BitWord g) (i : Fin t) : (DemandScan.rowBase X t sourceBase s).val + i.val < (P).term := by
    have h := Nat.mul_le_mul_right t (DemandScan.blocks X s).isLt
    rw [Nat.succ_mul] at h
    rw [DemandScan.rowBase,Fin.val_add,w₁]
    have hmod := Nat.mod_le ((DemandScan.blocks X s).val*t) (2^bits)
    have hmod' := Nat.mod_le ((P).demand + ((DemandScan.blocks X s).val*t) % (2^bits)) (2^bits)
    change ((P).demand + ((DemandScan.blocks X s).val*t) % (2^bits)) % (2^bits) + i.val < _
    have := i.isLt; omega
  have demand₃ (s) : DemandPreparation.demandAt ties (DemandScan.rowBase X t sourceBase s) m₃ = demand s := by
    funext e
    obtain ⟨i,rfl⟩ := ties.surjective e
    have h := DemandPreparation.demandAt_address ties (DemandScan.rowBase X t sourceBase s) m₃
      (DemandScan.rowBase_fits X sourceBase L.demandRoom s) i
    have h' := DemandPreparation.demandAt_address ties (DemandScan.rowBase X t sourceBase s) m₁
      (DemandScan.rowBase_fits X sourceBase L.demandRoom s) i
    have bound := daddr s i
    rw [h,low _ (by omega),termFrame _ (Or.inl (by rw [w₂]; exact bound)),← h',demands]
  have termAddr (s : X.Base × BitWord g) :
      (SupplyScan.recordBase X termBase stride s).val + stride ≤ (P).supply := by
    let i := (DemandScan.blocks X s).val
    have h := Nat.mul_le_mul_right stride (DemandScan.blocks X s).isLt
    rw [Nat.succ_mul] at h
    rw [SupplyScan.recordBase,← DemandScan.blocks_val,Fin.val_add,Fin.val_mul,w₂]
    change ((P).term + (((i % 2^bits) * (stride % 2^bits)) % 2^bits)) % 2^bits + stride ≤ _
    rw [Nat.mul_mod_mod,Nat.mod_mul_mod,Nat.add_mod_mod]
    have hr : (P).term + i*stride < 2^bits := by dsimp only [i]; omega
    rw [Nat.mod_eq_of_lt hr]
    dsimp only [i]; omega
  have fields₃ : SupplyScan.TermFields X E hdH conn F choice termBase stride m₃ := by
    refine ⟨term₂.fits,fun s => ?_,fun s e => ?_⟩
    · rw [low]; exact term₂.repetitions s
      have := termAddr s; omega
    · rw [low]; exact term₂.payload s e
      have h := Nat.mul_le_mul_right dH e.1.isLt
      rw [Nat.succ_mul] at h
      have := e.2.isLt; have := termAddr s; omega
  have stored : Stored X E hdH conn F choice ties start stride L.regions.fits m₃ := by
    refine ⟨seg₃,demand₃,fields₃,fun s => ?_⟩
    have h := termAddr s
    refine ⟨?_,?_,fun i => ?_⟩
    · rw [low _ (by omega)]; exact (readback₂ s).1
    · rw [low _ (by omega)]; exact (readback₂ s).2.1
    · rw [low _ (by have := i.isLt; omega)]; exact (readback₂ s).2.2 i
  refine ⟨rs,⟨pre,terms,post,rfl,pm ▸ prun,pm ▸ trun,pm ▸ frun⟩,fm ▸ next,fm ▸ stored,fun addr outside => ?_,?_⟩
  · rw [fm,postFrame _ (outside_finish_of_outside X E hdH conn F hD hd choice t stride start room.le _ outside)]
    rw [termFrame _ (by rw [w₂]; omega)]
    apply preFrame
    · intro c hc i hi
      have hh := (P).scratch_interval (by omega) c hc i hi
      change start ≤ _ ∧ _ < (P).demand at hh
      omega
    · rw [w₁]; omega
  · rw [show rs = (pre++terms)++post from rfl,RAMBuckets.cost_append,RAMBuckets.cost_append,pcost,fcost]
    unfold charge
    omega

end CompressorRecords.PortRefresh.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshScheduledRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Source runs of the physical degree-refresh calendar

The external segments, internal term choice, selected supplies, expander
records and final lane-zero outputs run in order in the same memory. The
decomposition identifies every report of the complete refresh with the
corresponding finite recipe's source table, operand bank and tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open BurstRAM Schedule Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry

open SourceWalk (after_append)

namespace PortRefresh.Scheduled

open LevelRecipe NewSlots Allocation
open scoped Fin.CommRing

variable {w a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (c : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (old : IncidenceDirectory w) (start stride : ℕ)

local notation "s" => shape (t := t) E hdH conn F stride
local notation "J" => Stage s
local notation "P" => Allocation.plan X a₀ dH t stride start
local notation "term" => TermWorker.motifPass F ties (2^a*dH)
local notation "publicData" => TermWorker.motifData F ties finProdFinEquiv.symm w

local notation "src" => Source X E hdH conn F hd c ties old start stride

private theorem demands (cap : ℕ) {ks : List (Fin t)} {m : Memory w} {rs}
    (h : DemandScan.Runs (DemandScan.words (r := 2^g) ties ((P).scratch w) (NewSlots.word (P).demand))
      (P).blocks ks m rs) : SourceWalk (src cap) (ks.map Stage.demand) m rs := by
  induction h with
  | nil => exact .done _
  | cons i hh ht ih => exact .next hh ih

private theorem slots (cap : ℕ) {ks : List (Fin (2^a₀))} {m : Memory w} {rs}
    (h : AllSlots.Runs (fun i ↦ kindOf ((refreshSlots hd).symm i))
      (fun i ↦ AllSlots.words (2^a) (2^g) ((P).inputs w) ((P).output w) ((refreshSlots hd).symm i))
      (P).sites ks m rs) : SourceWalk (src cap) (ks.map Stage.slot) m rs := by
  induction h with
  | nil => exact .done _
  | cons i hh ht ih => exact .next hh ih

private theorem rom (cap : ℕ) (is : List (Fin (2^a*dH))) (m : Memory w) :
    SourceWalk (src cap) (is.map Stage.rom) m (is.map (ExpanderROM.report E ((P).inputs w))) := by
  induction is generalizing m with
  | nil => exact .done _
  | cons i is ih =>
    change SourceWalk _ _ _ ([ExpanderROM.report E ((P).inputs w) i] ++ _)
    apply SourceWalk.next _ (ih _)
    change runSegment _ 12 (some (NewSlots.word i.val)) m (List.replicate (i.val+1-i.val) []) = _
    rw [show i.val+1-i.val = 1 by omega]
    simp only [List.replicate_succ,List.replicate_zero,runSegment,ExpanderROM.report]
    rfl

set_option maxHeartbeats 1400000 in
/-- The complete native refresh refines the fixed ordered recipe list. -/
theorem sources (cap : ℕ) (L : Allocation.PrepareLayout X old a₀ dH t stride start)
    (m : Memory w) (rs : List (Report w))
    (h : Build.Run X E hdH conn F hD hd c ties old start stride cap L m rs) :
    SourceWalk (src cap) (LevelRecipe.order s) m rs := by
  obtain ⟨pre,terms,post,rfl,prep,hrTerm,finish⟩ := h
  obtain ⟨rg,rd,re,ds,ext,demandsRun,_,rfl⟩ := prep
  obtain ⟨hg,hb,he,_⟩ := ext
  let m₀ := after (after (after m (eventLog rg)) (eventLog rd)) (eventLog re)
  let m₁ := after m₀ (eventLog ds)
  let m₂ := after m₁ (eventLog terms)
  simp only [after_append] at finish hrTerm
  obtain ⟨su,roms,os,bs,rfl,hs,hrom,ho,hbase⟩ := finish
  have hw₀ : SourceWalk (src cap) [.gather,.bundles,.offsets] m (rg++rd++re) := by
    rw [List.append_assoc]
    exact SourceWalk.next hg (SourceWalk.next hb (SourceWalk.singleton he))
  have hw₁ := demands X E hdH conn F hd c ties old start stride cap demandsRun
  have hwTerm : src cap .term m₁ terms := by
    have haddr : termAddresses (NewSlots.word (bits := w) (P).demand) (NewSlots.word (bits := w) (P).term)
        stride t = ![NewSlots.word (P).demand,NewSlots.word t,NewSlots.word (P).term,NewSlots.word stride] := by
      funext i; fin_cases i <;> apply Fin.ext <;> simp [termAddresses,NewSlots.word]
    let bank := publicData ![NewSlots.word (P).demand,NewSlots.word t,NewSlots.word (P).term,NewSlots.word stride]
    have sameBank : (fun z ↦ bank (Fin.cast ((.term : J).worker_params hd term) z)) = bank :=
      funext fun z ↦ congrArg bank (Fin.ext rfl)
    change runSegment ((term).table.instantiate w
      (fun z ↦ bank (Fin.cast ((.term : J).worker_params hd term) z))).program cap (some 0) m₁
        (List.ofFn (blockTapes E hdH conn F X c w)) = some terms
    have eqRun := congrArg (fun data : Fin (term).params → BurstRAM.Word w ↦
      runSegment ((term).table.instantiate w data).program cap (some 0) m₁
        (List.ofFn (blockTapes E hdH conn F X c w))) sameBank
    exact eqRun.trans (by simpa only [termRun,TermWorker.program,haddr,bank] using hrTerm)
  have hw₂ : SourceWalk (src cap) [.term,.supply] m₁ (terms++su) :=
    SourceWalk.next hwTerm (SourceWalk.singleton hs)
  have hrom' := ExpanderROM.schedule_run E ((P).inputs w) 0 (after m₂ (eventLog su)) (List.finRange (2^a*dH))
  have er : roms = (List.finRange (2^a*dH)).map (ExpanderROM.report E ((P).inputs w)) := Option.some.inj (hrom.symm.trans hrom')
  have hw₃ := rom X E hdH conn F hd c ties old start stride cap (List.finRange _) (after m₂ (eventLog su))
  rw [← er] at hw₃
  have hw₄ := slots X E hdH conn F hd c ties old start stride cap ho
  have hsize : BaseOutput.baseCount (dyadicRefreshNext X E hdH conn F hD hd c) =
      Fintype.card X.Base * 2^a * 2^a₀ := by
    change Fintype.card (X.Base × Fin (2^a)) * 2^a₀ = _
    simp only [Fintype.card_prod,Fintype.card_fin]
  rw [hsize] at hbase
  have hw₅ : SourceWalk (src cap) [.base] _ bs := SourceWalk.singleton hbase
  have htail := hw₃.append (hw₄.append hw₅)
  have hmiddle := hw₂.append (by simpa only [after_append] using htail)
  have hdem := hw₁.append hmiddle
  have whole := hw₀.append (by simpa only [after_append] using hdem)
  simpa only [LevelRecipe.order,List.append_assoc] using whole

end PortRefresh.Scheduled
end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshStageVisits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplicities of the actual degree-refresh recipes

The flat scan of each recipe has exactly its interval's number of calls.
The expander ROM has one call per hardwired edge. The final base scan
visits only lane zero. These counts match the charged visit scopes in
the online directory budget.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Scheduled

open BurstRAM Schedule Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open LevelRecipe NewSlots Allocation
open scoped Fin.CommRing

variable {w a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (c : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (old : IncidenceDirectory w) (start stride : ℕ)

local notation "sh" => shape (t := t) E hdH conn F stride
local notation "J" => Stage sh

theorem tapes_length (j : J) : (tapes (w := w) X E hdH conn F c start stride j).length =
    visits X E hdH conn F start stride j := by
  cases j <;> simp [tapes,visits,Stage.limit,Stage.first,Allocation.plan]

theorem source_calls {cap : ℕ} {j : J} {m : Memory w} {rs : List (Report w)}
    (run : Source X E hdH conn F hd c ties old start stride cap j m rs) :
    rs.length = visits X E hdH conn F start stride j :=
  (by simpa [branchPaths] using congrArg List.length ((runSegment_iff ..).mp run).2.2 :
    rs.length = (tapes (w := w) X E hdH conn F c start stride j).length).trans
    (tapes_length X E hdH conn F c start stride j)

end CompressorRecords.PortRefresh.Scheduled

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
-- module Solutions.OAIQ684.VPVNP_CompressorCanonicalNativeTapes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Canonical tapes and the physical term packets

Shrinking orders motifs by their dense bundle and CD rank and orders each
layout's supply by role. Refresh uses the base vertex number followed by
the residual lane and the expander's port-major supply order. In these
coordinates the term tapes of both native passes are the canonical worker
tapes of their actual mathematical choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.CanonicalWorker

open BurstRAM Compression Compression.Refresh SelectedTerms PairSimulation.LocalHistory
open PortRefresh
open scoped Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)

section Refresh

variable {g : ℕ} (X : State S.portExponent (S.portExponent+g))
local notation "hd" => Nat.two_pow_pos S.expanderExponent
local notation "hc" => connected (S := S)
local notation "o" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (w : ℕ)

/-- The full native refresh tape, including every supply coordinate, is
the canonical worker tape of the same choice. -/
theorem refresh_tapes : blockTapes S.graph hd hc B.refresh X c w = workerTapes o w c := by
  funext j
  rfl

theorem refresh_choices (start : ℕ) :
    Scheduled.tapes (w := w) (t := (RefreshBlockPlan.shape B).ties) X S.graph hd hc B.refresh c start
      (RefreshBlockPlan.shape B).stride .term = List.ofFn (workerTapes o w c) :=
  congrArg List.ofFn (refresh_tapes B f hf X c w)

/-- In an executed refresh term stage the genuine branch bits are exactly
the selected canonical stream, in the same order. -/
theorem refresh_branches (old : IncidenceDirectory w) (start cap : ℕ) {m : Memory w} {rs : List (Report w)}
    (h : Scheduled.Source X S.graph hd hc B.refresh S.degree_bounds.2 c (RefreshBlockPlan.order B) old
      start (RefreshBlockPlan.shape B).stride cap .term m rs) :
    branchPaths rs = List.ofFn (workerTapes o w c) :=
  ((runSegment_iff ..).mp h).2.2.trans (refresh_choices B f hf X c w start)

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockIndex (refreshStages)

theorem refreshTermIndex_val : (refreshTermIndex B).val = 3+(RefreshBlockPlan.shape B).ties := by
  simp only [refreshTermIndex,BlockIndex.Focus.index,refreshStages,List.length_append,List.length_cons,
    List.length_nil,List.length_map,List.length_finRange]

end Refresh

end CompressorRecords.CanonicalWorker

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDeterministicGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- A deterministic flattened tape witnesses determinism of each source visit. -/
theorem packet_quiet_of_flat {n : ℕ}
    (empty : ps.flatMap (fun p => p.stage.choices) = List.replicate n [])
    (p : SourceOnline.Packet A w) (hp : p ∈ ps) :
    p.stage.choices = List.replicate p.stage.choices.length [] := by
  apply List.eq_replicate_length.mpr
  intro b hb
  have mem : b ∈ ps.flatMap (fun p => p.stage.choices) := List.mem_flatMap.mpr ⟨p,hp,hb⟩
  rw [empty] at mem
  exact (List.mem_replicate.mp mem).2

end CompressorRecords.ScheduledTrace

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

end CompressorRecords.PublishedHeads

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

/-- A fixed sequence of local-slot scans has one report list. -/
theorem AllSlots.Runs.deterministic {kind : Fin t → Kind} {pub : Fin t → Public bits}
    {order : List (Fin t)} {m : Memory bits} {rs ss : List (Report bits)}
    (left : AllSlots.Runs kind pub n order m rs) (right : AllSlots.Runs kind pub n order m ss) : rs = ss := by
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
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshStageSupport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory operands of the installed expander-refresh workers

The worker recipes only read the six inputs from the current level. The
admission grid and supply weights in the selected motif are fixed literals.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open BurstRAM PhaseRecipe

namespace TermWorker

open MotifGrid MotifBlocks MotifConversion MotifSelector
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (demandLiterals)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (gridLiterals)

variable {k : Type*} [_root_.Field k] {J D S : Type} [Fintype J] [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

theorem motifExprs_reads {d n w : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S)
    (head : Fin 4 → Expr) (region : ℕ → Prop) (pub : Fin 5 → BurstRAM.Word w)
    (s : BurstRAM.Word w) (m : Memory w) (ok : ∀ i, (head i).ReadsFrom region pub s m)
    (i : Fin (motifPass B order n).params) :
    (motifExprs B order supply head i).ReadsFrom region pub s m := by
  have demand (scale : ℕ) (j : Fin (d+1)) :
      (demandLiterals order p scale j).ReadsFrom region pub s m := by
    cases j using Fin.lastCases <;> simp [demandLiterals,Expr.ReadsFrom]
  unfold motifExprs
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using ok i
  | right i =>
    rw [Fin.append_right]
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;>
        first | exact demand _ _ | trivial
    | right i =>
      rw [Fin.append_right]
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;>
        first | exact demand _ _ | trivial

end TermWorker

namespace PortRefresh.LevelRecipe

variable {w : ℕ} (D : ℕ → Prop) (pub : Fin 5 → BurstRAM.Word w) (state : Word w) (m : Memory w)

open Compression
variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {I : Input} (h : InputReads D pub state m I)
local notation "R" => Expr.ReadsFrom D pub state m
local notation "s" => RefreshBlockPlan.shape B

include h in
theorem stage_supported (j : Stage s) :
    HeaderOperands.Supported D pub state m (RefreshBlockPlan.stage B I j) := by
  have ps : R (sites s I) := ⟨⟨h.vertices,trivial⟩,h.lanes⟩
  have bl : R (blocks I) := ⟨h.vertices,h.lanes⟩
  have sg : R (segments s I) := ⟨ps,trivial⟩
  have ca : R (capacity s I) := ⟨ps,trivial⟩
  have dm : R (demandStart s I) := ⟨h.start,trivial,sg⟩
  have tm : R (termStart s I) := ⟨dm,bl,trivial⟩
  have sp : R (supplyStart s I) := ⟨tm,bl,trivial⟩
  have tg : R (targetPort s I) := ⟨sp,ps,trivial⟩
  have rv : R (reverseSlot s I) := ⟨tg,trivial,trivial⟩
  have out : R (outputStart s I) := ⟨rv,trivial,trivial⟩
  have col (i : Fin 6) : R (column s I i) := ⟨out,trivial,ca⟩
  have sc (i : Fin 8) : R (scratch s I i) := by
    unfold scratch
    split
    · trivial
    · exact ⟨h.start,trivial,sg⟩
  have initial : R j.initial := by cases j <;> trivial
  have stop : R (j.stop I) := by
    cases j <;> first | exact sg | exact ps | exact bl | exact ⟨ps,trivial⟩
                        | exact ⟨⟨h.vertices,trivial⟩,trivial⟩ | trivial
  let bank := TermWorker.motifExprs B.refresh (RefreshBlockPlan.order B) finProdFinEquiv.symm
  have banks (k : Stage s) (z : Fin (k.arity (RefreshBlockPlan.term B).params)) :
      R (k.bank I S.degree_bounds.2 S.graph (RefreshBlockPlan.order B) bank z) := by
    cases k with
    | gather => fin_cases z; exacts [sc 0,h.lanes,h.oldWidth,sc 1]
    | bundles =>
      fin_cases z
      exacts [h.lanes,h.oldOut,sc 2,sc 3,sc 4,h.oldShift,True.intro,True.intro]
    | offsets => exact sc _
    | demand k =>
      have choose : R (if (RefreshBlockPlan.order B k).1 then scratch s I 1
          else scratch s I 7) := by
        split <;> exact sc _
      fin_cases z <;> first | exact h.lanes | exact choose | exact dm | trivial
    | term =>
      apply TermWorker.motifExprs_reads
      intro n
      fin_cases n <;> first | exact dm | exact tm | trivial
    | supply => fin_cases z <;> first | exact h.lanes | exact tm | exact sp | trivial
    | rom k => fin_cases z <;> first | exact tg | exact rv | trivial
    | slot k =>
      fin_cases z
      exacts [True.intro,True.intro,True.intro,h.lanes,True.intro,sc 2,sc 4,
        tg,rv,sp,col 3,col 4,col 5]
    | base => fin_cases z <;> first | exact h.lanes | exact col _ | trivial
  exact ⟨initial,stop,fun i ↦
    banks j (Fin.cast (j.worker_params S.degree_bounds.2 (RefreshBlockPlan.term B)) i)⟩

end PortRefresh.LevelRecipe
end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCoreHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Current header readback for the native refresh

The scalar publisher supplies the old vertex and residual lane counts. The
pointer publisher supplies the old incidence columns and the scratch origin.
These cells precede the first refresh array, so all stages of the native
refresh continue to read them at their original values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshCore

open BurstRAM Compression PhaseRecipe DescriptorSpace LevelFields PortRefresh NewSlots LevelRecipe
open scoped Fin.CommRing

variable {w : ℕ}

theorem Header.keep {V g head start : ℕ} {old : IncidenceDirectory w} {m m' : Memory w}
    (h : Header V g head start old m) (keep : ∀ n ≤ 60, m' (head + n) = m (head + n)) :
    Header V g head start old m' := by
  refine ⟨h.room,(keep 0 (by decide)).trans h.vertices_eq,(keep 3 (by decide)).trans h.residual,
    fun c ↦ ?_,(keep 60 le_rfl).trans h.scratch⟩
  rw [Nat.add_assoc,keep _ (by have := c.isLt; omega),← Nat.add_assoc]
  exact h.incidence c

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

variable {L : Layout} {first step start g : ℕ} {C : Context w}
variable {s : LevelRecipe.Shape} {X : State s.a (s.a + g)} {old : IncidenceDirectory w}
variable {F : DescriptorSpace.Shape} (field : F.scalarFields = 54) (j : Fin F.tables)
    (zero : j.val = 0)

include field zero in
theorem Header.describes (e : Entry L first C.pub C.state C.memory)
    (h : Header (Fintype.card X.Base) g (levelStart L (first + step)) start old C.memory) :
    Describes (s := s) (RefreshBlockPlan.input F step j) C X start old := by
  let head := levelStart L (first + step)
  have read (n : ℕ) (hn : n ≤ 60) : C.eval (scalar step n) = C.memory (head + n) :=
    eval_scalar e step n ((Nat.add_le_add_left hn _).trans_lt h.room)
  have arr : C.eval (table F step j) = C.memory (head + 60) := by
    simpa only [table,field,zero,Nat.reduceAdd,Nat.add_zero] using read 60 le_rfl
  have inc (c : Fin 6) : C.eval (LevelFields.incidence F step c) = old.column c := by
    unfold LevelFields.incidence
    rw [field,read _ (by have := c.isLt; omega),← Nat.add_assoc]
    exact h.incidence c
  exact ⟨arr.trans h.scratch,(read 0 (by decide)).trans h.vertices_eq,
    (read 3 (by decide)).trans h.residual,inc 0,inc 2,inc 5⟩

include field zero in
/-- Operand support of the six physical level-header loads. -/
theorem Header.reads (e : Entry L first C.pub C.state C.memory) {D : ℕ → Prop}
    {V lanes : ℕ} (h : Header V lanes (levelStart L (first + step)) start old C.memory)
    (pitch : D (C.pub 1 - 1).val) (region : ∀ n ≤ 60, D (levelStart L (first + step) + n)) :
    InputReads D C.pub C.state C.memory (RefreshBlockPlan.input F step j) := by
  have read (n : ℕ) (hn : n ≤ 60) : (scalar step n).ReadsFrom D C.pub C.state C.memory :=
    GreedyVisit.scalar_support D L first step n e pitch (region n hn)
      ((Nat.add_le_add_left hn _).trans_lt h.room)
  refine ⟨?_,read 0 (by decide),read 3 (by decide),?_,?_,?_⟩
  all_goals
    simp only [RefreshBlockPlan.input,table,LevelFields.incidence,field,zero,Fin.val_zero,
      Nat.reduceAdd,Nat.add_zero]
    exact read _ (by decide)

end CompressorRecords.RefreshCore

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshFrontFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guarded refresh gather, directory and segment scans

The first two scans read only the old incidence columns. The offset scan reads the new
scratch columns, using the translated destination stored by the bundle scan. All three
write inside the selected level's allocation and return consecutive ordinal cursors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.FrontFrame

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh
open SourceTransport StageFrame Allocation NewSlots
open scoped Fin.CommRing

open _root_.OAI.Computability.VPVNP.CompressorRecords.RefreshGather (gather_step)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.BundleDirectory (step)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RefreshRAM (bundle_le)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RefreshRAM (destination_at)

variable {w a g : ℕ}

private theorem demand_le (P : Plan) : P.demand ≤ P.stop := by
  dsimp only [Plan.stop, Plan.next, Plan.reverseSlot, Plan.targetPort, Plan.supply, Plan.term]
  omega

private theorem segments_lt (P : Plan) (room : P.stop < 2^w) : P.segments < 2^w := by
  have := demand_le P
  dsimp only [Plan.demand] at this
  omega

private theorem old_cell (P : Plan) (T : IncidenceDirectory w) (room : P.stop < 2^w)
    (before : ∀ c, (T.column c).val+P.segments ≤ P.start) (c : Fin 6) (i : BurstRAM.Word w) (hi : i.val < P.segments) :
    OldCell T P.segments (T.column c+i).val := by
  have hd := demand_le P
  dsimp only [Plan.demand] at hd
  have := before c
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨c,by omega,by omega⟩

private theorem scratch_cell (P : Plan) (room : P.stop < 2^w) (c : Fin 8) (hc : c ≠ 0) (i : BurstRAM.Word w)
    (hi : i.val < P.segments) : LevelCell P (P.scratch w c+i).val := by
  have hd := demand_le P
  obtain ⟨low,high⟩ := P.scratch_interval (hd.trans room.le) c hc i hi
  exact ⟨low,high.trans_le hd⟩

variable (X : State a (a+g)) (T : IncidenceDirectory w) (a₀ dH t stride start : ℕ)
local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P w
local notation "S" => Plan.segments P
local notation "N" => Plan.sites P
local notation "L" => (word (bits := w) (2^g))
local notation "G" => gatherWords Q L T.width
local notation "B" => directoryWords Q L T.baseOut T.shift
local notation "O" => IncidenceDirectory.baseOrder X

/-- The entire gather reads the old width permutation and writes only inside the selected level. -/
theorem gather_scan (before : ∀ c, (T.column c).val+S ≤ start) (room : (P).stop < 2^w)
    (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template RefreshGather.gather 0).instantiate w G).program 24
      (some 0) m (List.replicate S []) = some rs) :
    Scanned 0 S rs ∧ RefreshGather.Gathered G m (after m (eventLog rs)) S ∧
      Reads (OldCell T S) (eventLog rs) ∧ Writes (LevelCell P) (eventLog rs) := by
  let data := G
  have alloc := prepare_layout X T a₀ dH t stride start before room
  have fit := segments_lt (P) room
  apply scan _ 24 0 S (fun j n ↦ RefreshGather.Gathered G m n j) (RefreshGather.events data)
    (OldCell T S) (LevelCell P) (fun j _ _ m ↦ RefreshGather.gather_native data m j) _ (Nat.zero_le _) m rs
    ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim,fun _ _ ↦ rfl⟩ (by simpa only [Nat.sub_zero,Nat.cast_zero] using run)
  intro j _ hj m' h
  let i : BurstRAM.Word w := j
  have hv : i.val = j := Nat.mod_eq_of_lt (hj.trans fit)
  have hi : i.val < S := hv ▸ hj
  have hold := gather_index_lt (Q 0) L i (Fintype.card X.Base)
    (by rw [alloc.degree]; exact Nat.two_pow_pos _) (by rw [alloc.lanes]; exact Nat.two_pow_pos _)
    (by rw [alloc.degree,alloc.lanes]; exact hi)
  rw [alloc.degree,alloc.lanes] at hold
  have old : OldCell T S (RefreshGather.widthAddress data i).val := old_cell (P) T room before 5 _ hold
  have fresh : LevelCell P (data 3+i).val := scratch_cell (P) room 1 (by decide) i hi
  refine ⟨?_,?_,?_⟩
  · simpa only [RefreshGather.gather_after,hv] using gather_step alloc.gather i hi (hv ▸ h)
  · intro addr v mem
    simp [RefreshGather.events] at mem
    exact mem.1 ▸ old
  · intro addr v mem
    simp [RefreshGather.events] at mem
    exact mem.1 ▸ fresh

/-- Every bundle reads an old target and displacement, initializes three scratch cells,
and advances the ordinal and the genuine partial-directory invariant. -/
theorem bundles_scan (before : ∀ c, (T.column c).val+S ≤ start) (room : (P).stop < 2^w)
    (m : Memory w) (source : BundleDirectory.BaseTables (splitSlots X) O B m) (rs : List (Report w))
    (run : runSegment ((template BundleDirectory.visit 0).instantiate w B).program 28
      (some 0) m (List.replicate N []) = some rs) :
    Scanned 0 N rs ∧ BundleDirectory.Prefix (splitSlots X) O B (after m (eventLog rs)) N ∧
      Reads (OldCell T S) (eventLog rs) ∧ Writes (LevelCell P) (eventLog rs) := by
  let data := B
  have alloc := prepare_layout X T a₀ dH t stride start before room
  have ns : N ≤ S := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)
  have fit := ns.trans_lt (segments_lt (P) room)
  apply scan _ 28 0 N (fun j m ↦ BundleDirectory.Prefix (splitSlots X) O B m j) (BundleDirectory.events data)
    (OldCell T S) (LevelCell P) (fun j _ _ m ↦ BundleDirectory.visit_native data m j) _ (Nat.zero_le _) m rs
    ⟨source,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩ (by simpa only [Nat.sub_zero,Nat.cast_zero] using run)
  intro j _ hj m' h
  let i : BurstRAM.Word w := j
  have hv : i.val = j := Nat.mod_eq_of_lt (hj.trans fit)
  have hi : i.val < N := hv ▸ hj
  have arc : (BundleDirectory.sourceArc data i).val < S :=
    ((Nat.mod_le ..).trans (Nat.div_le_self ..)).trans_lt (hi.trans_le ns)
  have a₁ : OldCell T S (data 1+BundleDirectory.sourceArc data i).val := old_cell (P) T room before 0 _ arc
  have a₅ : OldCell T S (data 5+BundleDirectory.sourceArc data i).val := old_cell (P) T room before 2 _ arc
  have a₂ : LevelCell P (data 2+i).val := scratch_cell (P) room 2 (by decide) i (hi.trans_le ns)
  have a₃ : LevelCell P (data 3+i).val := scratch_cell (P) room 3 (by decide) i (hi.trans_le ns)
  have a₄ : LevelCell P (data 4+i).val := scratch_cell (P) room 4 (by decide) i (hi.trans_le ns)
  refine ⟨?_,?_,?_⟩
  · simpa only [BundleDirectory.events_after,hv] using step (splitSlots X) O B alloc.directory m' i hi (hv ▸ h)
  · intro addr v mem
    simp [BundleDirectory.events] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  · intro addr v mem
    simp [BundleDirectory.events] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption

/-- The selected segment permutation stays inside the scratch arrays in every prefix. -/
theorem offsets_scan (room : (P).stop < 2^w) (reg : RefreshRAM.Regions Q S)
    (A : RefreshRAM.Input w) (legal : RefreshRAM.Legal Q S A) (m : Memory w)
    (init : RefreshRAM.AtCursor Q S A m 0) (rs : List (Report w))
    (run : runSegment ((template RefreshRAM.visit 0).instantiate w Q).program 33
      (some 0) m (List.replicate S []) = some rs) :
    Scanned 0 S rs ∧ RefreshRAM.AtCursor Q S A (after m (eventLog rs)) S ∧
      Reads (LevelCell P) (eventLog rs) ∧ Writes (LevelCell P) (eventLog rs) := by
  have fit := segments_lt (P) room
  apply scan _ 33 0 S (fun j m ↦ RefreshRAM.AtCursor Q S A m j) (RefreshRAM.events Q)
    (LevelCell P) (LevelCell P) (fun j _ _ m ↦ RefreshRAM.visit_native Q m j) _ (Nat.zero_le _) m rs init
    (by simpa only [Nat.sub_zero,Nat.cast_zero] using run)
  intro j _ hj m' h
  let i : BurstRAM.Word w := j
  have hv : i.val = j := Nat.mod_eq_of_lt (hj.trans fit)
  have hi : i.val < S := hv ▸ hj
  have hb := (bundle_le Q i).trans_lt hi
  have hd : (RefreshRAM.destination Q m' i).val < S := destination_at h i hi ▸ legal.dst_lt i hi
  have out (c : Fin 8) (hc : c ≠ 0) := scratch_cell (P) room c hc i hi
  have bnd (c : Fin 8) (hc : c ≠ 0) := scratch_cell (P) room c hc (RefreshRAM.bundle Q i) hb
  have dst (c : Fin 8) (hc : c ≠ 0) := scratch_cell (P) room c hc (RefreshRAM.destination Q m' i) hd
  refine ⟨?_,?_,?_⟩
  · simpa only [RefreshRAM.events_after,hv] using RefreshRAM.cursor_step reg legal i hi (hv ▸ h)
  · intro addr v mem
    simp [RefreshRAM.events] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    exacts [bnd 2 (by decide),bnd 3 (by decide),out 1 (by decide),bnd 4 (by decide)]
  · intro addr v mem
    simp [RefreshRAM.events] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    exacts [out 5 (by decide),dst 6 (by decide),dst 7 (by decide),bnd 4 (by decide)]

end CompressorRecords.PortRefresh.FrontFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshExternalReplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Replaying the three ordered external refresh scans

The prepared old incidence data determine the intermediate bundle table and the
initial segment cursor. Uniqueness of each deterministic run identifies these states
in the particular raw reports selected by the complete degree-refresh execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.FrontFrame
open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh StageFrame SourceTransport Allocation NewSlots
open RefreshRAM (AtCursor)

variable {w a g : ℕ} (X : State a (a+g)) (T : IncidenceDirectory w) (a₀ dH t stride start : ℕ)
local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P w
local notation "S" => Plan.segments P
local notation "N" => Plan.sites P
local notation "L" => (word (bits := w) (2^g))
local notation "O" => IncidenceDirectory.baseOrder X

/-- Each stage of the actual physical prepass returns consecutive ordinals and
accesses only its proven footprint, before a scheduler installs its own frame. -/
theorem external_scans (before : ∀ c, (T.column c).val+S ≤ start) (room : (P).stop < 2^w)
    (widths : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^w)
    (m : Memory w) (rep : T.Represents X m) (rg rd re : List (Report w))
    (fit : S ≤ 2^w) (raw : ExternalReports X O Q L T.width T.baseOut T.shift m fit rg rd re) :
    (Scanned 0 S rg ∧ Reads (OldCell T S) (eventLog rg) ∧ Writes (LevelCell P) (eventLog rg)) ∧
    (Scanned 0 N rd ∧ Reads (OldCell T S) (eventLog rd) ∧ Writes (LevelCell P) (eventLog rd)) ∧
    (Scanned 0 S re ∧ Reads (LevelCell P) (eventLog re) ∧ Writes (LevelCell P) (eventLog re)) := by
  have layout := prepare_layout X T a₀ dH t stride start before room
  have ns : N ≤ S := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)
  have nb := (Nat.le_mul_of_pos_right (Fintype.card X.Base*2^a) (Nat.two_pow_pos g)).trans (ns.trans fit)
  have nl : 2^(a+g) ≤ 2^w := by
    rw [pow_add]
    have lim : Fintype.card X.Base * (2^a * 2^g) ≤ 2^w := by rw [← Nat.mul_assoc]; exact ns.trans fit
    exact (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans lim
  let gw := gatherWords Q L T.width
  let dw := directoryWords Q L T.baseOut T.shift
  have base := rep.refresh_base X T m dw layout.lanes rfl rfl nb nl
  obtain ⟨rg',rd',re',raw',mid,init⟩ := external_phases_stages X O Q L T.width T.baseOut T.shift
    layout.degree layout.lanes layout.regions layout.directory m (rep.refresh_widths X T m gw rfl widths)
    base layout.gather layout.baseApart widths
  obtain ⟨hg,hd,he,_⟩ := raw
  obtain ⟨hg',hd',_,_⟩ := raw'
  have eg : rg' = rg := Option.some.inj (hg'.symm.trans hg)
  subst rg'
  have ed : rd' = rd := Option.some.inj (hd'.symm.trans hd)
  subst rd'
  let ord := bundleOrder g O
  let A : RefreshRAM.Input w := graphInput (splitSlots X) ord (splitWidths X)
  have dir : Directory (splitSlots X) ord (splitWidths X) Q A fit :=
    graphInput_directory (splitSlots X) ord (splitWidths X) Q layout.degree widths
  have leg := directory_legal (splitSlots X) ord (splitWidths X) Q A dir widths
  obtain ⟨vg,_,gg⟩ := gather_scan X T a₀ dH t stride start before room m rg hg
  obtain ⟨vd,_,gd⟩ := bundles_scan X T a₀ dH t stride start before room _ mid rd hd
  obtain ⟨ve,_,ge⟩ := offsets_scan X a₀ dH t stride start room layout.regions A leg _ init re he
  exact ⟨⟨vg,gg⟩,⟨vd,gd⟩,ve,ge⟩

end CompressorRecords.PortRefresh.FrontFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshIncidenceWorkerSafety
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Per-call memory regions of refreshed incidence workers

The actual-slot worker reads the scratch directory, ROM or selected supplies
below the output incidence region. Its three writes are in the output
columns. The lane-zero base worker then uses one actual-output read and
three base-column writes inside that same region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.IncidenceWorkerSafety

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry MotifConversion NewSlots Allocation SourceTransport

variable {w : ℕ}

private theorem packed_lt {q Q i d : ℕ} (hq : q<Q) (hi : i<d) : q*d+i < Q*d :=
  calc q*d+i < q*d+d := Nat.add_lt_add_left hi _
       _ = (q+1)*d := (Nat.succ_mul ..).symm
       _ ≤ Q*d := Nat.mul_le_mul_right _ hq

private theorem address_in {base n : ℕ} (fit : base+n ≤ 2^w) (i : W w) (hi : i.val<n) :
    interval base (base+n) (word base+i).val := by
  rw [Fin.val_add,show (word (bits := w) base).val = base from Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left hi _⟩

private theorem encoded_lt {i n : ℕ} (h : i<n) : (word (bits := w) i).val < n := (Nat.mod_le ..).trans_lt h

private theorem word_key {a b : ℕ} (i j : W w) (hi : i.val < a) (hj : j.val < b) :
    (i * word b + j).val < a*b := by
  rw [Fin.val_add,Fin.val_mul,Fin.val_ofNat,Nat.mul_mod_mod,Nat.mod_add_mod]
  exact (Nat.mod_le ..).trans_lt (packed_lt hi hj)

private theorem split_events (kind : Kind) (p : Public w) (m : Memory w) (i : W w) :
    let s := row kind p m i
    let ticks := fun n => List.replicate n (Event.tick : Event w)
    NewSlots.events kind p m i = readPart kind p m i ++ ticks 2 ++ [.write (p 10+s.src) s.dst] ++
      ticks 2 ++ [.write (p 11+s.dst) s.src] ++ ticks 2 ++ [.write (p 12+s.src) s.width] ++ ticks 2 := by
  cases kind <;> rfl

private theorem port_event_reads (kind : Kind) (p : Public w) (m : Memory w) (i : W w)
    (region : ℕ → Prop) (hr : ∀ a ∈ inputs kind p i, region a.val) :
    Reads region (NewSlots.events kind p m i) := by
  intro addr v h
  rw [split_events] at h
  cases kind with
  | external =>
    simp [readPart] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> apply hr <;> simp [inputs]
  | expander =>
    simp [readPart] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> apply hr <;> simp [inputs]
  | padding => simp [readPart] at h

private theorem port_event_writes (kind : Kind) (p : Public w) (m : Memory w) (i : W w)
    (region : ℕ → Prop) (hw : ∀ c, region ((row kind p m i).address p c).val) :
    Writes region (NewSlots.events kind p m i) := by
  intro addr v h
  rw [split_events] at h
  cases kind <;> simp [readPart] at h
  all_goals rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  all_goals first | exact hw .outgoing | exact hw .incoming | exact hw .width

section Slots

variable {a g a₀ dH t stride start : ℕ} {K : Type*} [_root_.Field K] {c₁ c₂ : ℝ}
  (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH)
  (hdH : 0 < dH) (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock K (expanderSupply E hdH conn) (2^a₀) c₁ c₂)
  (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)

local notation "P" => plan X a₀ dH t stride start
local notation "N" => Fintype.card X.Base * 2^a * 2^g
local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "int" => blockSupplyWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) E hdH conn F choice
local notation "I" => Plan.inputs P w
local notation "T" => Plan.output P w
local notation "bank" => AllSlots.words (2^a) (2^g) I T

private theorem input_range (c : RefreshSlot dH (2^a₀)) (fit : AllSlots.Fits (a₀ := a₀) X w)
    (room : (P).stop ≤ 2^w) (i : Fin N) (addr : W w)
    (used : addr ∈ inputs (kindOf c) (bank c) (word i.val)) : interval start (P).next addr.val := by
  have hs : start ≤ (P).demand := Nat.le_add_right ..
  have hdt : (P).demand ≤ (P).supply := by dsimp only [Plan.supply,Plan.term]; omega
  have hst : (P).supply + N*dH = (P).targetPort := rfl
  have htr : (P).targetPort + 2^a*dH = (P).reverseSlot := rfl
  have hrn : (P).reverseSlot + 2^a*dH = (P).next := rfl
  have hn : (P).next ≤ 2^w := by dsimp only [Plan.stop] at room; omega
  let b := word (bits := w) i.val
  have hb := encoded_lt (w := w) i.isLt
  cases c with
  | inl c =>
    change addr ∈ [(P).scratch w 2+b,(P).scratch w 4+b] at used
    have hj : b.val < (P).segments := hb.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a))
    rcases List.mem_cons.mp used with rfl | h
    · have hr := Plan.scratch_interval P (by omega) 2 (by decide) b hj
      exact ⟨hr.1,hr.2.trans_le (by omega)⟩
    · obtain rfl := List.mem_singleton.mp h
      have hr := Plan.scratch_interval P (by omega) 4 (by decide) b hj
      exact ⟨hr.1,hr.2.trans_le (by omega)⟩
  | inr c =>
    cases c with
    | inr _ => exact (List.not_mem_nil used).elim
    | inl k =>
      let p := bank (.inr (.inl k) : RefreshSlot dH (2^a₀))
      let v := BinaryOp.mod.eval (BinaryOp.div.eval b (p 3)) (p 0)
      have hv : v.val < 2^a := by
        change (_ % (word (bits := w) (2^a)).val) % 2^w < _
        rw [show (word (bits := w) (2^a)).val = 2^a from Nat.mod_eq_of_lt fit.ports]
        exact (Nat.mod_le ..).trans_lt (Nat.mod_lt _ (Nat.two_pow_pos a))
      let e := v*p 1+p 4
      let z := b*p 1+p 4
      have he : e.val < 2^a*dH := word_key _ _ hv (encoded_lt k.isLt)
      have hz : z.val < N*dH := word_key _ _ hb (encoded_lt k.isLt)
      change addr ∈ [word (P).targetPort+e,word (P).reverseSlot+e,word (P).supply+z] at used
      rcases List.mem_cons.mp used with rfl | used
      · have ⟨lo,hi⟩ := address_in (base := (P).targetPort) (by omega) e he
        constructor <;> omega
      rcases List.mem_cons.mp used with rfl | used
      · have ⟨lo,hi⟩ := address_in (base := (P).reverseSlot) (by omega) e he
        constructor <;> omega
      obtain rfl := List.mem_singleton.mp used
      have ⟨lo,hi⟩ := address_in (base := (P).supply) (by omega) z hz
      constructor <;> omega

include hd in
private theorem output_bounds (c : RefreshSlot dH (2^a₀)) (fit : AllSlots.Fits (a₀ := a₀) X w)
    (ref : Memory w) (initial : AllSlots.SourceTables X E hdH conn F choice I ref) (i : Fin N) :
    let r := row (kindOf c) (bank c) ref (word i.val)
    r.src.val < (P).capacity ∧ r.dst.val < (P).capacity := by
  let s := (O).symm i
  have hi : i = O s := ((O).apply_symm_apply i).symm
  let p := bank c
  have dims : Dimensions p (Fintype.card X.Base) (2^a) (2^g) dH (2^a₀) :=
    ⟨Nat.mod_eq_of_lt fit.ports, Nat.mod_eq_of_lt (by have := fit.degree; omega),
      Nat.mod_eq_of_lt fit.degree,Nat.mod_eq_of_lt fit.lanes,fit.ids⟩
  have h : NewSlots.Represents X.baseIndex (bitWordFinEquiv g) (row (kindOf c) p ref (word i.val))
      (slotRecord (splitSlots X) (bitWordFinEquiv a) (splitWidths X) E.toSlotGraph hd int s c) := by
    rw [hi]
    rcases c with k | k | k
    · cases Subsingleton.elim k 0
      exact external_record X.baseIndex (bitWordFinEquiv g) hd dims (splitSlots X) (bitWordFinEquiv a)
        (splitWidths X) E.toSlotGraph int s (initial.target s) (initial.total s)
    · exact expander_record X.baseIndex (bitWordFinEquiv g) hd dims (splitSlots X) (bitWordFinEquiv a)
        (splitWidths X) E.toSlotGraph int s k (Nat.mod_eq_of_lt (by change k.val < 2^w; have := fit.degree; have := k.isLt; omega))
        (initial.targetPort (s.2,k)) (initial.reverseSlot (s.2,k)) (initial.supply s k)
    · exact padding_record X.baseIndex (bitWordFinEquiv g) hd dims (splitSlots X) (bitWordFinEquiv a)
        (splitWidths X) E.toSlotGraph int s k (Nat.mod_eq_of_lt (by change k.val < 2^w; have := fit.degree; have := k.isLt; omega))
  exact ⟨h.1 ▸ (arcs X.baseIndex (bitWordFinEquiv g) _).isLt,h.2.1 ▸ (arcs X.baseIndex (bitWordFinEquiv g) _).isLt⟩

include hd in
theorem slot_step (c : RefreshSlot dH (2^a₀)) (fit : AllSlots.Fits (a₀ := a₀) X w)
    (room : (P).stop ≤ 2^w) (ref : Memory w) (initial : AllSlots.SourceTables X E hdH conn F choice I ref)
    (j : ℕ) (hj : j<N) (m : Memory w) (inv : SlotInvariant P ref m) :
    let es := NewSlots.events (kindOf c) (bank c) m (word j)
    SlotInvariant P ref (after m es) ∧ Reads (interval start (P).stop) es ∧ Writes (interval start (P).stop) es := by
  let i : Fin N := ⟨j,hj⟩
  let p := bank c
  have same (a : W w) (ha : a ∈ inputs (kindOf c) p (word j)) :
      m a.val = ref a.val := (inv _ (input_range X c fit room i a ha)).symm
  have hr : row (kindOf c) p m (word j) = row (kindOf c) p ref (word j) := by
    generalize hb : word (bits := w) j = b at same ⊢
    generalize hk : kindOf c = k at same ⊢
    cases k <;> simp [inputs] at same
    · simp only [row,same.1,same.2]
    · simp only [row,same.1,same.2.1,same.2.2]
    · rfl
  have h := output_bounds X E hdH conn F hd choice c fit ref initial i
  have bound (col : Column) : interval (P).next (P).stop ((row (kindOf c) p m (word j)).address p col).val := by
    rw [hr]
    cases col with
    | outgoing => exact (P).column_interval room 3 _ h.1
    | incoming => exact (P).column_interval room 4 _ h.2
    | width => exact (P).column_interval room 5 _ h.1
  have writes := port_event_writes (kindOf c) p m (word j) _ bound
  have order : start ≤ (P).next := by
    dsimp only [Plan.next,Plan.reverseSlot,Plan.targetPort,Plan.supply,Plan.term,Plan.demand]
    change start ≤ start+_+_+_+_+_+_
    omega
  have stop : (P).next ≤ (P).stop := Nat.le_add_right ..
  refine ⟨fun x hx => (inv x hx).trans (SourceTransport.after_outside m writes (by
    intro he; exact (Nat.not_lt_of_ge he.1) hx.2)).symm,?_,fun x v hx => ?_⟩
  · apply port_event_reads
    intro a ha
    have hh := input_range X c fit room i a ha
    exact ⟨hh.1,hh.2.trans_le stop⟩
  · obtain ⟨lo,hi⟩ := writes x v hx
    exact ⟨order.trans lo,hi⟩

open Schedule OrdinalRun

include hd in
/-- The raw genuine slot reports carry the dense ordinal sequence and their
full footprint before scheduler cells are installed. -/
theorem slot_scan (c : RefreshSlot dH (2^a₀)) (fit : AllSlots.Fits (a₀ := a₀) X w)
    (room : (P).stop ≤ 2^w) (ref m : Memory w) (initial : AllSlots.SourceTables X E hdH conn F choice I ref)
    (inv : SlotInvariant P ref m) (rs : List (Report w))
    (run : let M := (template (code (kindOf c)) 0).instantiate w (bank c)
      runSegment M.program (1+(code (kindOf c)).length) (some 0) m (List.replicate N []) = some rs) :
    StageFrame.Scanned 0 N rs ∧ SlotInvariant P ref (after m (eventLog rs)) ∧
      Reads (interval start (P).stop) (eventLog rs) ∧ Writes (interval start (P).stop) (eventLog rs) := by
  let M := (template (code (kindOf c)) 0).instantiate w (bank c)
  exact StageFrame.scan M.program (1+(code (kindOf c)).length) 0 N
    (fun _ m => SlotInvariant P ref m) (NewSlots.events (kindOf c) (bank c))
    (interval start (P).stop) (interval start (P).stop)
    (fun j _ _ m => NewSlots.native _ _ m (word j))
    (fun j _ hj m hin => slot_step X E hdH conn F hd choice c fit room ref initial j hj m hin)
    (Nat.zero_le _) m rs inv (by simpa using run)

end Slots

section Base

open IncidenceDirectory

variable {a l : ℕ} (alloc : Allocation.Plan) (Y : State a l)
local notation "T" => alloc.output w
local notation "p" => BaseOutput.params T a l

private theorem base_source_lt (cap : BaseOutput.actualCount Y = alloc.capacity) (room : alloc.stop ≤ 2^w)
    (j : ℕ) (hj : j < BaseOutput.baseCount Y) : (BaseOutput.source p (word j)).val < alloc.capacity := by
  have fits : alloc.capacity < 2^w := by
    have hp : 0 < alloc.capacity := cap ▸ (by dsimp only [BaseOutput.actualCount] <;> positivity)
    change alloc.next+6*alloc.capacity ≤ 2^w at room; omega
  have hb := Nat.mul_le_mul_right (2^a) (Nat.le_mul_of_pos_right (Fintype.card Y.Base) (Nat.two_pow_pos l))
  change BaseOutput.baseCount Y ≤ BaseOutput.actualCount Y at hb
  have hD : (2^a) < 2^w :=
    (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans_lt (hb.trans_lt (cap ▸ fits))
  have hi := hj.trans (hb.trans_lt (cap ▸ fits))
  have hd : (p 0).val = 2^a := Nat.mod_eq_of_lt hD
  have hval : (word (bits := w) j).val = j := Nat.mod_eq_of_lt hi
  have hv : j / 2^a < Fintype.card Y.Base := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr hj
  have hm : j % 2^a < 2^a := Nat.mod_lt _ (Nat.two_pow_pos a)
  have div : (BinaryOp.div.eval (word (bits := w) j) (p 0)).val = j / 2^a := by
    change ((word (bits := w) j).val/(p 0).val) % _ = _
    rw [hval,hd]; exact Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt hi)
  have rem : (BinaryOp.mod.eval (word (bits := w) j) (p 0)).val = j % 2^a := by
    change ((word (bits := w) j).val % (p 0).val) % _ = _
    rw [hval,hd]; exact Nat.mod_eq_of_lt (hm.trans hD)
  have slot : ((BinaryOp.div.eval (word (bits := w) j) (p 0))*(p 1)).val < Fintype.card Y.Base*2^l := by
    rw [Fin.val_mul,div]
    exact (Nat.mod_le ..).trans_lt ((Nat.mul_le_mul_left _ (Nat.mod_le (2^l) _)).trans_lt
      (Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos l)))
  rw [← cap]
  exact word_key _ _ slot (rem ▸ hm)

theorem base_step (cap : BaseOutput.actualCount Y = alloc.capacity) (room : alloc.stop ≤ 2^w)
    (layout : (T).Layout Y) (j : ℕ) (hj : j<BaseOutput.baseCount Y) (m : Memory w)
    (prev : BaseOutput.Prefix T Y m j) :
    let es := BaseOutput.events p m (word j)
    BaseOutput.Prefix T Y (after m es) (j+1) ∧ Reads (interval alloc.start alloc.stop) es ∧
      Writes (interval alloc.start alloc.stop) es := by
  let es := BaseOutput.events p m (word j)
  let M := (template BaseOutput.visit 0).instantiate w p
  obtain ⟨rs,run,nxt,_,_,_⟩ := BaseOutput.scan_run T Y layout m j 1 prev (by omega)
  change runSegment M.program 29 (some (word j)) m [[]] = some rs at run
  rw [runSegment,BaseOutput.visit_native] at run
  have eq : [⟨es,some (word j+1)⟩] = rs := Option.some.inj run
  subst rs
  have post : BaseOutput.Prefix T Y (after m es) (j+1) := by simpa only [eventLog,List.flatMap_cons,
    List.flatMap_nil,List.append_nil] using nxt
  have low : alloc.start ≤ alloc.next := by
    dsimp only [Plan.next,Plan.reverseSlot,Plan.targetPort,Plan.supply,Plan.term,Plan.demand]
    omega
  have col (c : Fin 6) (i : W w) (hi : i.val < alloc.capacity) :
      interval alloc.start alloc.stop (((T).column c)+i).val := by
    obtain ⟨hl,hu⟩ := alloc.column_interval room c i hi
    exact ⟨low.trans hl,hu⟩
  have hb := Nat.mul_le_mul_right (2^a) (Nat.le_mul_of_pos_right (Fintype.card Y.Base) (Nat.two_pow_pos l))
  change BaseOutput.baseCount Y ≤ BaseOutput.actualCount Y at hb
  let e := (baseOrder Y).symm ⟨j,hj⟩
  have idx : (basePort (w := w) Y e) = word j := by
    rw [basePort_number]; simp [e,CursorRAM.encode,word]
  have matchEq := (BaseOutput.read_row T Y layout m prev.actual e).1
  rw [idx] at matchEq
  have destLt : (BaseOutput.destination p (BaseOutput.mate p m (word j))).val < alloc.capacity := by
    rw [matchEq,basePort_number]
    exact (encoded_lt (w := w) (baseOrder Y (Y.slots.base.target e)).isLt).trans_le (hb.trans cap.le)
  refine ⟨post,?_,?_⟩
  · intro x v h
    simp [BaseOutput.events] at h
    exact h.1 ▸ col 3 _ (base_source_lt alloc Y cap room j hj)
  · intro x v h
    simp [BaseOutput.events] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact col 0 _ ((encoded_lt (w := w) hj).trans_le (hb.trans cap.le))
    · exact col 1 _ destLt
    · exact col 2 _ ((encoded_lt (w := w) hj).trans_le (hb.trans cap.le))

open Schedule OrdinalRun

/-- Raw lane-zero scan footprint and completed prefix, independent of the
scheduler's installation of the base worker's public bank. -/
theorem base_scan (cap : BaseOutput.actualCount Y = alloc.capacity) (room : alloc.stop ≤ 2^w)
    (layout : (T).Layout Y) (m : Memory w) (actual : (T).ActualColumns Y m)
    (rs : List (Report w)) (run : let M := (template BaseOutput.visit 0).instantiate w p
      runSegment M.program 29 (some 0) m (List.replicate (BaseOutput.baseCount Y) []) = some rs) :
    StageFrame.Scanned 0 (BaseOutput.baseCount Y) rs ∧
      BaseOutput.Prefix T Y (after m (eventLog rs)) (BaseOutput.baseCount Y) ∧
      Reads (interval alloc.start alloc.stop) (eventLog rs) ∧ Writes (interval alloc.start alloc.stop) (eventLog rs) := by
  let M := (template BaseOutput.visit 0).instantiate w p
  exact StageFrame.scan M.program 29 0 (BaseOutput.baseCount Y)
    (fun j m => BaseOutput.Prefix T Y m j) (BaseOutput.events p)
    (interval alloc.start alloc.stop) (interval alloc.start alloc.stop)
    (fun j _ _ m => BaseOutput.visit_native p m (word j))
    (fun j _ hj m hin => base_step alloc Y cap room layout j hj m hin) (Nat.zero_le _) m rs
    ⟨actual,fun _ h => (Nat.not_lt_zero _ h).elim⟩ (by simpa using run)

end Base

end CompressorRecords.PortRefresh.IncidenceWorkerSafety

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshMiddleRecords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Intermediate source records of a native degree refresh

A complete native trace is split just before and just after the selected term pass.
The stored demand values, external segments and selected supply records are identified
in those same memories by determinism. The four output scans likewise use the
actual selected source tables and completed incidence columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Build

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open NewSlots RefreshRAM Allocation
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.Build (bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.Build (demand_bound)

variable {w a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (c : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (T : IncidenceDirectory w) (start stride : ℕ)
local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P w
local notation "D" => word (bits := w) (Plan.demand P)
local notation "M" => word (bits := w) (Plan.term P)
local notation "V" => dyadicRefreshNext X E hdH conn F hD hd c
local notation "Fₛ" => blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X)

/-- The old represented graph and the admitted branch establish both sources
needed by the deterministic post-term stages. -/
theorem middle_records (L : PrepareLayout X T a₀ dH t stride start) (initial m₁ : Memory w)
    (old : T.Represents X initial) (pre tr : List (Report w))
    (prep : PrepareRun X T Q D ties (word (2^g)) L.regions.fits initial m₁ pre)
    (wide : 2+2^a*dH ≤ stride) (room : (P).stop < 2^w)
    (termBits : termConstant E hdH conn F ties + 4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (nextWidth : (V).maxWireWidth < 2^w) (cap : ℕ) (capFit : TermWorker.budget F t (2^a*dH) w X.maxWireWidth ≤ cap)
    (native : termRun E hdH conn F ties X D M stride cap (blockTapes E hdH conn F X c w) m₁ = some tr) :
    (∀ s, DemandPreparation.demandAt ties (DemandScan.rowBase X t D s) m₁ = Fₛ s) ∧
      SegmentFields X Q L.regions.fits (after m₁ (eventLog tr)) ∧
      SupplyScan.TermFields X E hdH conn F c M stride (after m₁ (eventLog tr)) := by
  have external := (bounds X E hdH conn F hD hd c nextWidth).1
  obtain ⟨p,m',hp,seg,dem,_,_⟩ := prepare_demands X T Q D ties initial old (word (2^g)) L.degree L.lanes
    L.regions L.directory L.gather L.baseApart external L.demandRoom L.demandApart
  have hm := (PrepareRun.deterministic hp prep).2
  subst m'
  obtain ⟨terms,rt,termFields,_,frame,_,_⟩ := term_pass E hdH conn F ties X D M stride wide L.demandTerm
    L.termRoom m₁ X.maxWireWidth termBits (demand_bound X) dem cap capFit c
  obtain rfl := Option.some.inj (rt.symm.trans native)
  have td : (P).demand ≤ (P).term := Nat.le_add_right ..
  have ts : (P).term ≤ (P).stop := by dsimp only [Plan.stop,Plan.next,Plan.reverseSlot,Plan.targetPort,Plan.supply]; omega
  have wordTerm : (M).val = (P).term := Nat.mod_eq_of_lt (ts.trans_lt room)
  refine ⟨dem,seg.transfer X Q (fun j hj i hi ↦ ?_),termFields⟩
  apply frame
  apply Or.inl
  rw [wordTerm]
  exact ((P).scratch_interval (td.trans (ts.trans room.le)) j hj i hi).2.trans_le td

/-- The post-term scans consume the precise initialized tables. Their old and
new source memories are the actual prefix memories of the reported execution. -/
theorem output_records (m : Memory w) (ss es os : List (Report w)) (wide : 2+2^a*dH ≤ stride)
    (room : (P).stop < 2^w) (nextWidth : (V).maxWireWidth < 2^w) (fit : (P).segments ≤ 2^w)
    (segments : SegmentFields X Q fit m) (terms : SupplyScan.TermFields X E hdH conn F c M stride m)
    (srun : let b := SupplyScan.params (2^a) (2^g) dH M stride F.selectorBits ((P).inputs w).supply
      runSegment ((template SupplyScan.visit 0).instantiate w b).program 34 (some 0) m
        (List.replicate ((P).sites*dH) []) = some ss)
    (erun : ExpanderROM.runRows E ((P).inputs w) (some 0) (after m (eventLog ss)) (List.finRange (2^a*dH)) = some es)
    (orun : let kinds := fun j : Fin (2^a₀) ↦ kindOf ((refreshSlots hd).symm j)
      let data := fun j : Fin (2^a₀) ↦ AllSlots.words (2^a) (2^g) ((P).inputs w) ((P).output w) ((refreshSlots hd).symm j)
      AllSlots.Runs kinds data (P).sites (List.finRange (2^a₀)) (after (after m (eventLog ss)) (eventLog es)) os) :
    let m₂ := after (after m (eventLog ss)) (eventLog es)
    AllSlots.SourceTables X E hdH conn F c ((P).inputs w) m₂ ∧ ((P).output w).ActualColumns V (after m₂ (eventLog os)) := by
  intro m₂
  have layout := finish_layout X E hdH conn F hD hd c t stride start wide room.le
  have internal := (bounds X E hdH conn F hD hd c nextWidth).2
  obtain ⟨ss',es',hs,he,src,_,_,_⟩ := Finish.supply_and_rom X E hdH conn F hD hd c Q M stride
    ((P).inputs w) ((P).output w) m fit segments terms layout internal
  obtain rfl := Option.some.inj (hs.symm.trans srun)
  obtain rfl := Option.some.inj (he.symm.trans erun)
  obtain ⟨os',ro,actual,_,_⟩ := AllSlots.all_slots X E hdH conn F hD hd c ((P).inputs w) ((P).output w) m₂
    src layout.dims layout.incidence layout.slotReads
  obtain rfl := AllSlots.Runs.deterministic ro orun
  exact ⟨src,actual⟩

end CompressorRecords.PortRefresh.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshTermDataFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheduler frames for the refresh demand, supply and expander-ROM workers

These three passes read and write inside the packed refresh allocation.
A single tie pass preserves every previously completed demand cell. Supply
visits preserve the term records and advance the supply prefix. Each fixed
ROM row starts at its own edge ordinal and fills the two reverse-edge cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TermDataFrame

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh
open Compression.DegreeRefresh SpectralGeometry SourceTransport NewSlots Allocation
open scoped Fin.CommRing

open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (src_eq)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (dst_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (halfSlot)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (layout)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (one_step)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (saved_congr)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (pack_lt)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.SupplyScan (physical_addresses)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.SupplyScan (finPair_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.SupplyScan (step)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.ExpanderROM (address)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.ExpanderROM (value)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.ExpanderROM (written)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.Allocation (Plan.address_val)

theorem Scan.run {w fuel first N : ℕ} {Q : Type*} {P : Plan} {program : BurstRAM.Program w Q}
    {inv : ℕ → Memory w → Prop} {events : Memory w → W w → List (Event w)}
    (scan : Scan P program fuel first N inv events) (first_le : first ≤ N) (m : Memory w)
    (rs : List (Report w)) (initial : inv first m)
    (run : runSegment program fuel (some (first : W w)) m (List.replicate (N-first) []) = some rs) :
    StageFrame.Scanned first N rs ∧ inv N (after m (eventLog rs)) ∧
      Reads (InArena P) (eventLog rs) ∧ Writes (InArena P) (eventLog rs) :=
  StageFrame.scan program fuel first N inv events _ _ scan.native scan.step first_le m rs initial run

private theorem ranges (P : Plan) : P.start ≤ P.demand ∧ P.demand ≤ P.term ∧ P.term ≤ P.supply ∧
    P.supply ≤ P.targetPort ∧ P.targetPort ≤ P.reverseSlot ∧ P.reverseSlot ≤ P.next ∧ P.next ≤ P.stop :=
  ⟨Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right ..,
    Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right ..⟩

variable {a g t w : ℕ} (X : State a (a+g)) (a₀ dH stride start : ℕ)
local notation "P" => plan X a₀ dH t stride start
local notation "B" => Fintype.card X.Base * 2^g
local notation "sitesN" => Fintype.card X.Base * 2^a * 2^g
local notation "Q" => Plan.scratch P w

section Demand

variable (ties : Fin t ≃ Tie (2^a))
local notation "dBank" => DemandScan.words (r := 2^g) ties Q (word (Plan.demand P))

private theorem demand_ranges (room : (P).stop < 2^w) (k : Fin t) (j : Fin B) :
    start ≤ (DemandScan.src dBank k j).val ∧ (DemandScan.src dBank k j).val < (P).demand ∧
    (P).demand ≤ (DemandScan.dst dBank k j).val ∧ (DemandScan.dst dBank k j).val < (P).term := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ranges P
  have segments : (P).segments ≤ (P).demand := by dsimp only [Plan.demand]; omega
  have fit : sitesN*2^a ≤ 2^w := by change (P).segments ≤ _; omega
  have lanes : 2^g < 2^w := by
    have h₁ : 2^g ≤ sitesN := Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _))
    have h₂ : sitesN ≤ (P).segments := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  let s := (DemandScan.blocks X).symm j
  have hs := src_eq X ties Q (word (P).demand) fit lanes k s
  rw [(DemandScan.blocks X).apply_symm_apply j] at hs
  let z := idWord (sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)) fit (halfSlot X s (ties k))
  have hz : z.val < (P).segments := (numbered (sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)) _).isLt
  have src : start ≤ (DemandScan.src dBank k j).val ∧ (DemandScan.src dBank k j).val < (P).demand := by
    rw [hs]
    split <;> first | exact (P).scratch_interval (by omega) 1 (by decide) z hz |
      exact (P).scratch_interval (by omega) 7 (by decide) z hz
  have hv : (word (bits := w) (P).demand).val = (P).demand := Nat.mod_eq_of_lt (by omega)
  have hterm : (P).term = (P).demand+B*t := rfl
  have dst := dst_val X ties Q (word (P).demand) (by rw [hv]; omega) j k
  rw [hv] at dst
  have hkey := pack_lt j.isLt k.isLt
  exact ⟨src.1,src.2,by omega,by omega⟩

/-- One tie's native scan and the exact prefix invariant for all earlier
ties and blocks. Its only read is from a segment column and its only store
lies in the dense demand array. -/
theorem demandScan (room : (P).stop < 2^w) (k : Fin t) (ref : Memory w)
    (done : Fin t → Fin B → Prop) :
    Scan P ((template DemandScan.visit 0).instantiate w (dBank k)).program 26 0 B
      (fun j m ↦ DemandScan.Saved dBank ref m (fun u i ↦ done u i ∨ u=k ∧ i.val<j))
      (DemandScan.events (dBank k)) := by
  have valid : DemandScan.Layout dBank B := by
    constructor
    · intro u v i j he
      have h := demand_ranges X a₀ dH stride start ties room u i
      have h' := demand_ranges X a₀ dH stride start ties room v j
      have eq := congrArg Fin.val he
      omega
    · intro u v i j he
      have hterm : (P).demand+B*t ≤ 2^w := by
        have h := ranges P; change (P).term ≤ _; omega
      have hv : (word (bits := w) (P).demand).val = (P).demand := Nat.mod_eq_of_lt (by have h := ranges P; omega)
      have h := congrArg Fin.val he
      rw [dst_val X ties Q (word (P).demand) (by rw [hv]; exact hterm) i u,
        dst_val X ties Q (word (P).demand) (by rw [hv]; exact hterm) j v] at h
      have hpair : i.val*t+u.val = j.val*t+v.val := by omega
      have eq := finProdFinEquiv.injective (show finProdFinEquiv (i,u) = finProdFinEquiv (j,v) from
        Fin.ext (by change u.val+t*i.val=v.val+t*j.val; simpa only [Nat.add_comm, Nat.mul_comm] using hpair))
      exact ⟨congrArg Prod.snd eq,congrArg Prod.fst eq⟩
  refine ⟨fun j _ _ m ↦ DemandScan.native (dBank k) m (j : W w), ?_⟩
  intro j _ hj m current
  let i : Fin B := ⟨j,hj⟩
  obtain ⟨hs,hs',ht,ht'⟩ := demand_ranges X a₀ dH stride start ties room k i
  have h := ranges P
  have r : InArena P (DemandScan.src dBank k i).val := ⟨hs,by omega⟩
  have v : InArena P (DemandScan.dst dBank k i).val := ⟨h.1.trans ht,by omega⟩
  refine ⟨saved_congr dBank ref (one_step dBank ref valid m current k i) ?_, ?_, ?_⟩
  · intro u l
    have hi : l=i ↔ l.val=j := Fin.ext_iff
    change (done u l ∨ u=k ∧ l.val<j) ∨ u=k ∧ l=i ↔ _
    rw [hi, show l.val<j+1 ↔ l.val<j ∨ l.val=j by omega]
    tauto
  · intro addr val read
    simp [DemandScan.events] at read
    exact read.1 ▸ r
  · intro addr val write
    simp [DemandScan.events] at write
    exact write.1 ▸ v

/-- Replay evidence for an actual tie stage, without any prepared scheduler
frame. Its input memory may contain the results of any earlier stages. -/
theorem demand_trace (room : (P).stop < 2^w) (k : Fin t) (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template DemandScan.visit 0).instantiate w (dBank k)).program 26
      (some 0) m (List.replicate B []) = some rs) :
    StageFrame.Scanned 0 B rs ∧ Reads (InArena P) (eventLog rs) ∧ Writes (InArena P) (eventLog rs) := by
  let done : Fin t → Fin B → Prop := fun _ _ ↦ False
  have h := demandScan X a₀ dH stride start ties room k m done
  have initial : DemandScan.Saved dBank m m (fun u i ↦ done u i ∨ u=k ∧ i.val<0) :=
    ⟨fun _ _ h ↦ False.elim (by simp [done] at h),fun _ _ ↦ rfl⟩
  obtain ⟨shape,_,rd,wr⟩ := h.run (Nat.zero_le _) m rs initial (by simpa only [Nat.sub_zero,Nat.cast_zero] using run)
  exact ⟨shape,rd,wr⟩

end Demand

section Supply

variable {K : Type*} [_root_.Field K] {K₁ K₂ : ℝ}
  (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock K (expanderSupply E hdH conn) (2^a₀) K₁ K₂)
local notation "sBank" => SupplyScan.params (bits := w) (2^a) (2^g) dH (word (Plan.term P)) stride F.selectorBits
  (word (Plan.supply P))
local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)

private theorem supply_ranges (room : (P).stop < 2^w) (rowSize : 2+2^a*dH ≤ stride)
    (i : W w) (hi : i.val < sitesN*dH) :
    (P).term ≤ (SupplyScan.header sBank i+1).val ∧ (SupplyScan.header sBank i+1).val < (P).supply ∧
    (P).term ≤ (SupplyScan.payload sBank i).val ∧ (SupplyScan.payload sBank i).val < (P).supply ∧
    (P).supply ≤ (sBank 6+i).val ∧ (sBank 6+i).val < (P).targetPort := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ranges P
  have upto : (P).targetPort = (P).supply + sitesN*dH := rfl
  have endTerm : (P).supply = (P).term + B*stride := rfl
  have hsites : 0 < sitesN := by positivity
  have siteFit : sitesN < 2^w := (Nat.le_mul_of_pos_right _ hdH).trans_lt (by omega)
  have vpos : 0 < Fintype.card X.Base := Fintype.card_pos
  have portsFit : 2^a < 2^w := ((Nat.le_mul_of_pos_left _ vpos).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g))).trans_lt siteFit
  have laneFit : 2^g < 2^w := (Nat.le_mul_of_pos_left _ (Nat.mul_pos vpos (Nat.two_pow_pos a))).trans_lt siteFit
  have dims : SupplyScan.Fits (dH := dH) X w :=
    ⟨portsFit, laneFit, (Nat.le_mul_of_pos_left _ hsites).trans_lt (by omega), by omega⟩
  let pos := (finProdFinEquiv (m := sitesN) (n := dH)).symm ⟨i.val,hi⟩
  let s := (O).symm pos.1
  let k := pos.2
  let key := (DemandScan.blocks X s.1).val
  have hk : key < B := (DemandScan.blocks X s.1).isLt
  have endRow := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at endRow
  have bval : (SupplyScan.recordBase X (word (bits := w) (P).term) stride s.1).val =
      (P).term+key*stride := by
    dsimp only [key]
    rw [DemandScan.blocks_val]
    change (((P).term % 2^w + (((_ : ℕ) % 2^w)*(stride % 2^w)) % 2^w) % 2^w) = _
    rw [Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.add_mod_mod,Nat.mod_add_mod]
    apply Nat.mod_eq_of_lt
    rw [← DemandScan.blocks_val]
    change (P).term+key*stride < 2^w
    omega
  have index : (O s).val*dH+k.val = i.val := by
    have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨i.val,hi⟩ : Fin (sitesN*dH)))
    rw [show (finProdFinEquiv pos).val = pos.1.val*dH+pos.2.val from finPair_val ..] at h
    simpa only [s,k,Equiv.apply_symm_apply] using h
  have eqw : word ((O s).val*dH+k.val) = i := by rw [index]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hrow : (SupplyScan.recordBase X (word (bits := w) (P).term) stride s.1).val+2+2^a*dH < 2^w := by
    rw [bval]; omega
  obtain ⟨hh,hp⟩ := physical_addresses X E hdH conn F (word (P).term) stride (word (P).supply) dims s k hrow
  rw [eqw,bval] at hh hp
  have hc := pack_lt s.2.isLt k.isLt
  have ho : (sBank 6+i).val = (P).supply+i.val :=
    Plan.address_val (len := sitesN*dH) (by omega) i hi
  rw [hh,hp,ho]
  constructor <;> omega

/-- The actual term-operand reads stay below the selected supply column.
Therefore later visits retain their source values while earlier output
rows stay intact. -/
theorem supplyScan (room : (P).stop < 2^w) (rowSize : 2+2^a*dH ≤ stride) (ref : Memory w) :
    Scan P ((template SupplyScan.visit 0).instantiate w sBank).program 34 0 (sitesN*dH)
      (fun j m ↦ SupplyScan.Prefix sBank ref m j) (SupplyScan.events sBank) := by
  have bounds := supply_ranges (t := t) X a₀ dH stride start E hdH conn F room rowSize
  have apart : SupplyScan.Apart sBank (sitesN*dH) := by
    intro i j hi hj
    have x := bounds i hi
    have y := bounds j hj
    constructor <;> omega
  refine ⟨fun j _ _ m ↦ SupplyScan.visit_native sBank m (j : W w), ?_⟩
  intro j _ hj m current
  let i := (j : W w)
  have upto : (P).targetPort = (P).supply+sitesN*dH := rfl
  have h := ranges P
  have hv : i.val = j := Nat.mod_eq_of_lt (by omega)
  have hi : i.val < sitesN*dH := hv ▸ hj
  obtain ⟨hh,hh',hp,hp',ho,ho'⟩ := bounds i hi
  have readH : InArena P (SupplyScan.header sBank i+1).val := ⟨by omega,by omega⟩
  have readP : InArena P (SupplyScan.payload sBank i).val := ⟨by omega,by omega⟩
  have writeO : InArena P (sBank 6+i).val := ⟨by omega,by omega⟩
  refine ⟨?_,?_,?_⟩
  · rw [SupplyScan.events_after]
    have next := step sBank ref m apart i hi (by rwa [hv])
    rwa [hv] at next
  · intro addr val read
    simp only [SupplyScan.events,List.mem_cons,List.not_mem_nil,Event.read.injEq,
      reduceCtorEq, false_or, or_false] at read
    rcases read with ⟨ha,_⟩ | ⟨ha,_⟩
    · exact ha ▸ readH
    · exact ha ▸ readP
  · intro addr val wr
    simp [SupplyScan.events] at wr
    exact wr.1 ▸ writeO

/-- Replay evidence for the whole dense supply column. -/
theorem supply_trace (room : (P).stop < 2^w) (rowSize : 2+2^a*dH ≤ stride)
    (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template SupplyScan.visit 0).instantiate w sBank).program 34
      (some 0) m (List.replicate (sitesN*dH) []) = some rs) :
    StageFrame.Scanned 0 (sitesN*dH) rs ∧ Reads (InArena P) (eventLog rs) ∧ Writes (InArena P) (eventLog rs) := by
  have h := supplyScan (t := t) X a₀ dH stride start E hdH conn F room rowSize m
  have initial : SupplyScan.Prefix sBank m m 0 := ⟨fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi),fun _ _ ↦ rfl⟩
  obtain ⟨shape,_,rd,wr⟩ := h.run (Nat.zero_le _) m rs initial (by simpa only [Nat.sub_zero,Nat.cast_zero] using run)
  exact ⟨shape,rd,wr⟩

end Supply

section ROM

variable (E : RegularArcGraph (Fin (2^a)) dH)
local notation "I" => Plan.inputs P w

/-- Publication of the two reverse-edge cells for one fixed ROM row. -/
theorem romScan (room : (P).stop < 2^w) (i : Fin (2^a*dH)) :
    let words := ExpanderROM.words E I i
    Scan P ((template ExpanderROM.put 0).instantiate w words).program 12 i.val (i.val+1)
      (fun j m ↦ j=i.val ∨ m ((P).targetPort+i.val) = word (E.reverse (finProdFinEquiv.symm i)).1.val ∧
        m ((P).reverseSlot+i.val) = word (E.reverse (finProdFinEquiv.symm i)).2.val)
      (fun _ _ ↦ ExpanderROM.events words) := by
  intro words
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ranges P
  have headR : (P).targetPort+2^a*dH = (P).reverseSlot := rfl
  have headN : (P).reverseSlot+2^a*dH = (P).next := rfl
  have hp : (I).targetPort.val = (P).targetPort := Nat.mod_eq_of_lt (by omega)
  have hs : (I).reverseSlot.val = (P).reverseSlot := Nat.mod_eq_of_lt (by omega)
  have reg : ExpanderROM.Regions I (2^a*dH) := by
    constructor
    · rw [hp]; omega
    · rw [hs]; omega
    · exact Or.inl (by rw [hp,hs,headR])
  have hi : (word (bits := w) i.val).val = i.val := Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have portVal : (words 3+words 0).val = (P).targetPort+i.val :=
    (Plan.address_val (len := 2^a*dH) (by omega) _ (hi ▸ i.isLt)).trans (congrArg (_+·) hi)
  have slotVal : (words 4+words 0).val = (P).reverseSlot+i.val :=
    (Plan.address_val (len := 2^a*dH) (by omega) _ (hi ▸ i.isLt)).trans (congrArg (_+·) hi)
  have hp' : InArena P (words 3+words 0).val := ⟨by rw [portVal]; omega,by rw [portVal]; have := i.isLt; omega⟩
  have hs' : InArena P (words 4+words 0).val := ⟨by rw [slotVal]; omega,by rw [slotVal]; have := i.isLt; omega⟩
  refine ⟨?_,?_⟩
  · intro j hlo hhi m
    have : j = i.val := by omega
    subst j
    exact ExpanderROM.native words _ m
  · intro j _ _ m _
    have hport := written E I reg i m true
    have hslot := written E I reg i m false
    change after m (ExpanderROM.events words) (words 3+words 0).val = _ at hport
    change after m (ExpanderROM.events words) (words 4+words 0).val = _ at hslot
    rw [portVal] at hport
    rw [slotVal] at hslot
    refine ⟨.inr ⟨hport,hslot⟩,?_,?_⟩
    · intro addr val read
      simp [ExpanderROM.events] at read
    · intro addr val wr
      simp [ExpanderROM.events] at wr
      rcases wr with ⟨ha,_⟩ | ⟨ha,_⟩
      · exact ha ▸ hp'
      · exact ha ▸ hs'

/-- The hardwired ROM stage has exactly one source report, even when its
initial edge ordinal is positive. -/
theorem rom_trace (room : (P).stop < 2^w) (i : Fin (2^a*dH)) (m : Memory w) :
    let rep := ExpanderROM.report E I i
    StageFrame.Scanned i.val (i.val+1) [rep] ∧ Reads (InArena P) (eventLog [rep]) ∧
      Writes (InArena P) (eventLog [rep]) := by
  intro rep
  let pub := ExpanderROM.words E I i
  let M := (template ExpanderROM.put 0).instantiate w pub
  have run : runSegment M.program 12 (some (i.val : W w)) m [[]] = some [rep] := by
    rw [runSegment,ExpanderROM.native]
    rfl
  obtain ⟨shape,_,rd,wr⟩ := (romScan (t := t) X a₀ dH stride start E room i).run
    (Nat.le_succ _) m [rep] (.inl rfl) (by rw [Nat.add_sub_cancel_left]; exact run)
  exact ⟨shape,rd,wr⟩

end ROM
end CompressorRecords.PortRefresh.TermDataFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceZip
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joining chronological source evidence

Fixed stage lengths identify the same report boundaries in two walks. This lets
a physical source execution carry independently verified cursor and memory facts.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords
open BurstRAM
open scoped Fin.CommRing

/-- Two proofs about the same chronological sequence can be joined once their
per-stage report counts agree. Empty stages and nonzero entry cursors are allowed. -/
theorem SourceWalk.zip {w : ℕ} {J : Type*} {p q : J → Memory w → List (Report w) → Prop}
    {js : List J} {m : Memory w} {rs ts : List (Report w)} (one : SourceWalk p js m rs)
    (two : SourceWalk q js m ts) (same : rs=ts)
    (lengths : ∀ j m xs ys, p j m xs → q j m ys → xs.length = ys.length) :
    SourceWalk (fun j m xs ↦ p j m xs ∧ q j m xs) js m rs := by
  induction one generalizing ts with
  | done => exact .done _
  | next head _ ih =>
    cases two with
    | next other tail =>
      obtain ⟨rfl,rfl⟩ := List.append_inj same (lengths _ _ _ _ head other)
      exact .next ⟨head,other⟩ (ih tail rfl)

theorem StageFrame.Scanned.length {w j N : ℕ} {rs : List (Report w)} (s : Scanned j N rs) :
    rs.length = N-j := by
  induction s with
  | done => simp
  | next live _ _ ih => rw [List.length_cons,ih]; omega

/-- Successful calls in an arbitrary tape advance the concrete ordinal by one. -/
theorem StageFrame.scanned_tapes {w : ℕ} {Q : Type*} (P : BurstRAM.Program w Q) (fuel N : ℕ)
    (inc : ∀ j < N, ∀ mem bs rep, execute P fuel (P.start (j : Word w)) mem bs = some rep →
      rep.result = some ((j+1 : ℕ) : Word w)) (j : ℕ) (m : Memory w) (bs : List (List Bool))
    (rs : List (Report w)) (size : j+bs.length = N)
    (run : runSegment P fuel (some (j : Word w)) m bs = some rs) : Scanned j N rs := by
  induction bs generalizing j m rs with
  | nil =>
    have e : j=N := by simpa using size
    change some []=some rs at run
    cases Option.some.inj run
    exact e ▸ .done _
  | cons b bs ih =>
    have live : j<N := by simp only [List.length_cons] at size; omega
    cases h : execute P fuel (P.start (j : Word w)) m b with
    | none => simp [runSegment,h] at run
    | some rep =>
      have ret := inc j live m b rep h
      rw [runSegment,h] at run
      simp only [ret,Option.map_eq_some_iff] at run
      obtain ⟨tail,ht,rfl⟩ := run
      exact .next live ret (ih (j+1) _ _ (by simp only [List.length_cons] at size; omega) ht)

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshVerifiedStages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cursor and address checks for the complete native refresh schedule

The certified walk follows the actual selected term tape through the external
scans, demands, term row, supplies, fixed expander, slot scans and final base rows.
Old columns supply the first two scans. Every remaining access stays inside the
packed level. The resulting checks can be attached to the global online calendar.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.PortRefresh.Scheduled

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open LevelRecipe NewSlots Allocation StageFrame SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.Build (bounds)

variable {w a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (c : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (old : IncidenceDirectory w) (start stride : ℕ)
local notation "P" => plan X a₀ dH t stride start
local notation "I" => Plan.inputs P w
local notation "T" => Plan.output P w
local notation "Q" => Plan.scratch P w
local notation "S₀" => shape (t := t) E hdH conn F stride
local notation "D" => word (bits := w) (Plan.demand P)
local notation "M" => word (bits := w) (Plan.term P)
local notation "Y" => dyadicRefreshNext X E hdH conn F hD hd c
local notation "src" => Source X E hdH conn F hd c ties old start stride
local notation "area" => TermDataFrame.InArena P

local notation "checked" => StageBounds (t := t) X E hdH conn F start stride

private theorem lift_bounds {first N low : ℕ} {rs : List (Report w)} {r s write : ℕ → Prop}
    (x : Scanned first N rs ∧ Reads r (eventLog rs) ∧ Writes s (eventLog rs))
    (rd : ∀ a, r a → low ≤ a) (wr : ∀ a, s a → write a) :
    Scanned first N rs ∧ Reads (low ≤ ·) (eventLog rs) ∧ Writes write (eventLog rs) :=
  ⟨x.1,fun a v h ↦ rd _ (x.2.1 a v h),fun a v h ↦ wr _ (x.2.2 a v h)⟩

private theorem term_bounds (L : PrepareLayout X old a₀ dH t stride start) (low cap : ℕ)
    (low_le : low ≤ start) (wide : 2+2^a*dH ≤ stride) (room : (P).stop < 2^w)
    (m : Memory w) (rs : List (Report w))
    (run : termRun E hdH conn F ties X D M stride cap (blockTapes E hdH conn F X c w) m = some rs) :
    checked low .term m rs := by
  let B := (P).blocks
  let n := 2^a*dH
  let b := termAddresses D M stride t
  let ord := (finProdFinEquiv (m := 2^a) (n := dH)).symm
  let L₀ := termRows X D M stride wide L.demandTerm L.termRoom
  let prog := TermWorker.program F ties ord b
  let tape := List.ofFn (blockTapes E hdH conn F X c w)
  have rt : runSegment prog cap (some (0 : W w)) m tape = some rs := run
  have has := TermWorker.addresses_strided (m := B) (d := t) (n := n) (D).val (M).val t stride le_rfl wide L.demandTerm L.termRoom
  have len : 0+tape.length=B := by simp [tape,B,plan]
  have shape := scanned_tapes prog cap B (fun j hj mem bs rep hr ↦ by
    let i : Fin B := ⟨j,hj⟩
    obtain ⟨s,u⟩ := has i
    have sourceFits : (TermWorker.source b (word j)).val+t ≤ 2^w := s.symm ▸ L₀.sourceFits i
    have destFits : (TermWorker.base b (word j)).val+2+n < 2^w := u.symm ▸ L₀.termFits i
    simpa only [Nat.cast_add_one,word,Fin.ofNat_eq_cast] using (TermWorker.Footprint.call F ties ord b (word j) mem cap bs rep sourceFits destFits hr).1)
      0 m tape rs len rt
  have fp := TermWorker.Footprint.strided_segment F ties ord (D).val (M).val t stride le_rfl wide
    L.demandTerm L.termRoom 0 cap m tape rs len.le rt
  have ht : (P).term ≤ (P).stop := by dsimp only [Plan.stop,Plan.next,Plan.reverseSlot,Plan.targetPort,Plan.supply]; omega
  have hd : (P).demand ≤ (P).term := Nat.le_add_right ..
  have ds : (D).val = (P).demand := Nat.mod_eq_of_lt (hd.trans_lt (ht.trans_lt room))
  have ms : (M).val = (P).term := Nat.mod_eq_of_lt (ht.trans_lt room)
  have lower : start ≤ (P).demand := Nat.le_add_right ..
  have top : (M).val+B*stride ≤ (P).stop := by
    rw [ms]
    change (P).supply ≤ (P).stop
    dsimp only [Plan.stop,Plan.next,Plan.reverseSlot,Plan.targetPort]; omega
  exact lift_bounds ⟨shape,fp⟩ (fun x hx ↦ low_le.trans (lower.trans (ds ▸ hx.1)))
    (fun x hx ↦ ⟨lower.trans (hd.trans (ms ▸ hx.1)),hx.2.trans_le top⟩)

private theorem demand_bounds (low : ℕ) (low_le : low ≤ start) (room : (P).stop < 2^w)
    {ks : List (Fin t)} {m : Memory w} {rs : List (Report w)}
    (run : DemandScan.Runs (DemandScan.words (r := 2^g) ties Q D) (P).blocks ks m rs) :
    SourceWalk (checked low) (ks.map Stage.demand) m rs := by
  induction run with
  | nil => exact .done _
  | cons j h _ ih =>
    have scan := TermDataFrame.demand_trace X a₀ dH stride start ties room j _ _ h
    exact .next (lift_bounds scan (fun _ h ↦ low_le.trans h.1) (fun _ h ↦ h)) ih

private theorem rom_bounds (low : ℕ) (low_le : low ≤ start) (room : (P).stop < 2^w)
    (js : List (Fin (2^a*dH))) (m : Memory w) :
    SourceWalk (checked low) (js.map Stage.rom) m (js.map (ExpanderROM.report E I)) := by
  induction js generalizing m with
  | nil => exact .done _
  | cons j js ih =>
    have scan := TermDataFrame.rom_trace (t := t) X a₀ dH stride start E room j m
    change SourceWalk _ _ _ ([ExpanderROM.report E I j] ++ _)
    exact .next (lift_bounds scan (fun _ h ↦ low_le.trans h.1) (fun _ h ↦ h)) (ih _)

private theorem slot_bounds (low : ℕ) (low_le : low ≤ start) (room : (P).stop < 2^w)
    (fit : AllSlots.Fits (a₀ := a₀) X w) (ref : Memory w) (sourceTables : AllSlots.SourceTables X E hdH conn F c I ref)
    {ks : List (Fin (2^a₀))} {m : Memory w} {rs : List (Report w)}
    (agree : IncidenceWorkerSafety.SlotInvariant P ref m)
    (run : AllSlots.Runs (fun j ↦ kindOf ((refreshSlots hd).symm j))
      (fun j ↦ AllSlots.words (2^a) (2^g) I T ((refreshSlots hd).symm j)) (P).sites ks m rs) :
    SourceWalk (checked low) (ks.map Stage.slot) m rs := by
  induction run with
  | nil => exact .done _
  | cons j h _ ih =>
    obtain ⟨shape,ag,fp⟩ := IncidenceWorkerSafety.slot_scan (t := t) (stride := stride) (start := start)
      X E hdH conn F hd c ((refreshSlots hd).symm j) fit room.le ref _ sourceTables agree _ h
    exact .next (lift_bounds ⟨shape,fp⟩ (fun _ h ↦ low_le.trans h.1) (fun _ h ↦ h)) (ih ag)

/-- All raw stages of the selected physical execution, together with their
scheduler guards and concrete data read/write bounds. -/
theorem verified_sources (low cap : ℕ) (L : PrepareLayout X old a₀ dH t stride start)
    (m : Memory w) (rs : List (Report w)) (rep : old.Represents X m)
    (oldAbove : ∀ j, low ≤ (old.column j).val)
    (before : ∀ j, (old.column j).val+(P).segments ≤ start)
    (wide : 2+2^a*dH ≤ stride) (room : (P).stop < 2^w)
    (termBits : termConstant E hdH conn F ties + 4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (nextWidth : (Y).maxWireWidth < 2^w) (capFit : TermWorker.budget F t (2^a*dH) w X.maxWireWidth ≤ cap)
    (run : Build.Run X E hdH conn F hD hd c ties old start stride cap L m rs) :
    SourceWalk (fun j mem logs ↦ src cap j mem logs ∧ checked low j mem logs) (order S₀) m rs := by
  have raw := sources X E hdH conn F hD hd c ties old start stride cap L m rs run
  apply raw.zip _ rfl (fun j mem xs ys h₁ h₂ ↦ (source_calls X E hdH conn F hd c ties old start stride h₁).trans
    (StageFrame.Scanned.length h₂.1).symm)
  obtain ⟨pre,terms,post,rfl,hpre,hterm,hpost⟩ := run
  let m₁ := after m (eventLog pre)
  let m₂ := after m₁ (eventLog terms)
  have mid := Build.middle_records X E hdH conn F hD hd c ties old start stride L m m₁ rep pre terms hpre wide room
    termBits nextWidth cap capFit hterm
  obtain ⟨su,roms,os,bs,rfl,hs,hr,ho,hb⟩ := hpost
  have afterTerm := Build.output_records (t := t) X E hdH conn F hD hd c start stride m₂ su roms os wide room nextWidth
    L.regions.fits mid.2.1 mid.2.2 hs hr ho
  have low_le : low ≤ start := (oldAbove 0).trans ((Nat.le_add_right ..).trans (before 0))
  have lowOld (x) (hx : FrontFrame.OldCell old (P).segments x) : low ≤ x := by
    obtain ⟨j,hj,_⟩ := hx
    exact (oldAbove j).trans hj
  have lowArena (x) (hx : area x) : low ≤ x := low_le.trans hx.1
  have next := finish_layout X E hdH conn F hD hd c t stride start wide room.le
  have hterm' := term_bounds X E hdH conn F c ties old start stride L low cap low_le wide room m₁ terms hterm
  have hsup := TermDataFrame.supply_trace (t := t) X a₀ dH stride start E hdH conn F room wide m₂ su hs
  have htermSu : SourceWalk (checked low) [.term,.supply] m₁ (terms++su) :=
    .next hterm' (.singleton (lift_bounds hsup lowArena (fun _ h ↦ h)))
  let m₃ := after m₂ (eventLog su)
  have he' := ExpanderROM.schedule_run E I 0 m₃ (List.finRange (2^a*dH))
  have same := Option.some.inj (hr.symm.trans he')
  have hw₃ := rom_bounds (t := t) X E hdH conn F start stride low low_le room (List.finRange _) m₃
  rw [← same] at hw₃
  let m₄ := after m₃ (eventLog roms)
  have hw₄ := slot_bounds X E hdH conn F hd c start stride low low_le room next.dims m₄ afterTerm.1 (fun _ _ ↦ rfl) ho
  have cap_eq : BaseOutput.actualCount (Y) = (P).capacity := by
    change Fintype.card (X.Base × Fin (2^a)) * 2^g * 2^a₀ = _
    simp only [Fintype.card_prod,Fintype.card_fin]; rfl
  obtain ⟨baseShape,_,baseFp⟩ := IncidenceWorkerSafety.base_scan (P) (Y) cap_eq room.le next.incidence
    (after m₄ (eventLog os)) afterTerm.2 bs hb
  have hsize : BaseOutput.baseCount (Y) = Fintype.card X.Base*2^a*2^a₀ := by
    change Fintype.card (X.Base × Fin (2^a))*2^a₀ = _
    simp only [Fintype.card_prod,Fintype.card_fin]
  rw [hsize] at baseShape
  have hw₅ : SourceWalk (checked low) [.base] (after m₄ (eventLog os)) bs :=
    .singleton (lift_bounds ⟨baseShape,baseFp⟩ lowArena (fun _ h ↦ h))
  have tail := hw₃.append (hw₄.append hw₅)
  have rest := htermSu.append (by simpa only [SourceWalk.after_append] using tail)
  obtain ⟨rg,rd,re,ds,ext,dem,_,rfl⟩ := hpre
  have extFit := FrontFrame.external_scans X old a₀ dH t stride start before room
    (bounds X E hdH conn F hD hd c nextWidth).1 m rep rg rd re L.regions.fits ext
  let m₀ := after (after (after m (eventLog rg)) (eventLog rd)) (eventLog re)
  have hfirst : SourceWalk (checked low) [.gather,.bundles,.offsets] m (rg++rd++re) := by
    rw [List.append_assoc]
    exact .next (lift_bounds extFit.1 lowOld (fun _ h ↦ h)) (.next (lift_bounds extFit.2.1 lowOld (fun _ h ↦ h))
      (.singleton (lift_bounds extFit.2.2 lowArena (fun _ h ↦ h))))
  have hdem := demand_bounds X E hdH conn F ties start stride low low_le room dem
  have hdemRest := hdem.append (by simpa only [m₁,SourceWalk.after_append] using rest)
  have full := hfirst.append (by simpa only [SourceWalk.after_append] using hdemRest)
  simpa only [order,List.append_assoc] using full

end CompressorRecords.PortRefresh.Scheduled

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshWindowRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected native reports for the full expander-refresh window

At each chronological worker, the six input formulas read the previously
published counts and pointer bank. Its source program uses the same words
as the expander - refresh construction. Its stores are confined to the new
arrays, retaining the header for the next worker in the window.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM Compression Compression.DegreeRefresh Compression.Refresh
open PortRefresh PortRefresh.LevelRecipe PhaseRecipe BlockPlanner Schedule
open DescriptorSpace SourceTransport NewSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (X : State S.portExponent (S.portExponent + g))
local notation "hd" => S.degree_bounds.2
local notation "hc" => portConnected (S := S)
local notation "sh" => RefreshBlockPlan.shape B
local notation "ties" => RefreshBlockPlan.order B
local notation "I" => RefreshBlockPlan.input (BlockProgram.geometry B) S.steps (0 : Fin 6)
local notation "scr" => BlockProgram.script B

private theorem fuel_bounds {s : LevelRecipe.Shape} (d : s.dH + 1 ≤ s.degree) {cap : ℕ}
    (pos : 0 < cap)
    (j : Stage s) : 0 < Scheduled.fuel d cap j ∧ Scheduled.fuel d cap j ≤ max 64 cap := by
  cases j with
  | term => exact ⟨pos,Nat.le_max_right ..⟩
  | slot k =>
    change 0 < 1 + (code (kindOf ((refreshSlots d).symm k))).length ∧
      1 + (code (kindOf ((refreshSlots d).symm k))).length ≤ max 64 cap
    exact ⟨by omega,(by cases kindOf ((refreshSlots d).symm k) <;> decide :
      1 + (code (kindOf ((refreshSlots d).symm k))).length ≤ 64).trans (Nat.le_max_left ..)⟩
  | _ => simp only [Scheduled.fuel]; omega

variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh)
variable (old : IncidenceDirectory w) (start cap : ℕ)
local notation "p" => Allocation.plan X (sh).a₀ (sh).dH (sh).ties (sh).stride start
local notation "native" => Scheduled.Source X S.graph (Nat.two_pow_pos _) hc B.refresh hd c ties
  old start (sh).stride cap
local notation "region" => TermDataFrame.InArena p
local notation "bounds" => Scheduled.StageBounds (t := (sh).ties) X S.graph
  (Nat.two_pow_pos _) hc B.refresh start (sh).stride

variable (base : BurstRAM.Word w) (positions blocks t : ℕ)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Schedule.Ports.data pt
local notation "firstLevel" => Script.levelsPerBlock scr * t
local notation "st" => (levelStart L firstLevel : BurstRAM.Word w)
local notation "head" => levelStart L (firstLevel + S.steps)
local notation "H" => levelStart L 0
local notation "D" => Window.operandRegion scr L base
local notation "R" => Window.Raw (A := scr) L base t (max 64 cap)

set_option maxHeartbeats 800000 in
-- The native bank and compiled bank have dependent arities in each of the nine cases.
private theorem stage_raw (bits : List (List Bool)) (m : Memory w) (rs : List (Report w))
    (j : Stage sh)
    (h : Header (Fintype.card X.Base) g head start old m)
    (pitch : m ((pt).directory - 1).val = (levelWords L : BurstRAM.Word w))
    (pos : 0 < cap) (room : (p).stop < 2 ^ w) (low : H ≤ start)
    (r : StageRun B X old start cap j bits m rs) (b : bounds H j m rs) : R
      (RefreshBlockPlan.stage B I j) m rs := by
  let C : Context w := ⟨pub,st,m⟩
  have entry : LevelFields.Entry L firstLevel C.pub C.state C.memory := ⟨rfl,pitch⟩
  have describes : Describes (s := sh) I C X start old := Header.describes
    (F := BlockProgram.geometry B) (s := sh) (X := X) (step := S.steps) rfl (0 : Fin 6) rfl entry h
  have support : InputReads D C.pub C.state C.memory I := Header.reads (F := BlockProgram.geometry
    B) (step := S.steps) rfl (0 : Fin 6) rfl entry h
    (.inr (.inl rfl)) (fun n _ ↦ .inr (.inr ((levelStart_mono L (Nat.zero_le _)).trans
      (Nat.le_add_right ..))))
  have ec := counters I C X start old describes j
  have eb := motif_workerBank_eq I hd S.graph ties C X start old (Nat.two_pow_pos _) hc B.refresh
    describes j
  let data := fun i ↦ j.nativeBank hd S.graph ties X start old
    (TermWorker.motifData B.refresh ties finProdFinEquiv.symm w) (Fin.cast (j.worker_params hd
      (RefreshBlockPlan.term B)) i)
  have bank : (fun i ↦ C.eval ((RefreshBlockPlan.stage B I j).params i)) = data := funext eb
  have fuel := fuel_bounds hd pos j
  refine ⟨Scheduled.fuel hd cap j,bits,fuel.2,⟨fuel.1,?_,?_,b.2.1,?_⟩,stage_supported D pub st m B
    support j⟩
  · change runSegment (((RefreshBlockPlan.stage B I j).worker.table.instantiate w
      (fun i ↦ C.eval ((RefreshBlockPlan.stage B I j).params i))).program) _ (some
        (C.eval j.initial)) m bits = some rs
    rw [bank,ec.1]
    exact r
  · change SourceOnline.Progress (C.eval (j.stop I)) (C.eval j.initial) rs
    rw [ec.1,ec.2]
    have fit := limit_fits (s := sh) (w := w) (g := g) hd X start room.le j
    exact b.1.toProgress fit
  · exact fun a v ha ↦ low.trans (b.2.2 a v ha).1

set_option maxHeartbeats 800000 in
-- The induction threads the full typed layout and the worker index through each stage.
/-- Transform the verified chronological native execution into the actual
worker recipes. The entire interval writes only the allocated refresh arena. -/
theorem raw_stages (bits : Stage sh → List (List Bool)) (js : List (Stage sh)) (m : Memory w)
    (rs : List (Report w))
    (header : Header (Fintype.card X.Base) g head start old m)
    (pitch : m ((pt).directory - 1).val = (levelWords L : BurstRAM.Word w)) (pos : 0 < cap)
    (room : (p).stop < 2 ^ w) (before : head + 60 < start) (fit : H < 2 ^ w)
    (run : SourceWalk (fun j mem logs ↦ StageRun B X old start cap j (bits j) mem logs
      ∧ bounds H j mem logs) js m rs) :
    SourceWalk R (js.map (RefreshBlockPlan.stage B I)) m rs ∧ Writes region (eventLog rs) := by
  have below := Window.lowCells (A := scr) L base rfl rfl fit
  have hhead := levelStart_mono L (show 0 ≤ firstLevel + S.steps from Nat.zero_le _)
  have low : H ≤ start := by omega
  have loop (js : List (Stage sh)) (mem : Memory w) (logs : List (Report w))
      (walk : SourceWalk (fun j u ls ↦ StageRun B X old start cap j (bits j) u ls
        ∧ bounds H j u ls) js mem logs)
      (hh : Header (Fintype.card X.Base) g head start old mem)
      (hp : mem ((pt).directory - 1).val = (levelWords L : BurstRAM.Word w)) :
      SourceWalk R (js.map (RefreshBlockPlan.stage B I)) mem logs ∧ Writes region
        (eventLog logs) := by
    induction walk with
    | done => exact ⟨.done _,fun _ _ h ↦ by cases h⟩
    | @next j js u xs ys h _ ih =>
      have w₀ := h.2.2.2
      have keep (addr : ℕ) (lt : addr < start) : after u (eventLog xs) addr = u addr :=
        after_outside u w₀ (fun inside ↦ (Nat.not_le_of_lt lt) inside.1)
      have next := ih (hh.keep (fun i hi ↦ keep _ (by omega))) ((keep _
        (below.2.trans_le low)).trans hp)
      refine ⟨.next (stage_raw B X old start cap base positions blocks t
        (bits j) u xs j hh hp pos room low h.1 h.2) next.1,?_⟩
      intro a v h
      simp only [eventLog,List.flatMap_append,List.mem_append] at h
      exact h.elim (w₀ a v) (next.2 a v)
  exact loop _ _ _ run header pitch

theorem raw_window (m : Memory w) (rs : List (Report w))
    (header : Header (Fintype.card X.Base) g head start old m)
    (pitch : m ((pt).directory - 1).val = (levelWords L : BurstRAM.Word w)) (pos : 0 < cap)
    (room : (p).stop < 2 ^ w) (before : head + 60 < start) (fit : H < 2 ^ w)
    (run : SourceWalk (fun j mem logs ↦ native j mem logs ∧ bounds H j mem logs) (order sh) m rs) :
    SourceWalk R ((order sh).map (RefreshBlockPlan.stage B I)) m rs ∧ Writes region (eventLog rs) :=
  raw_stages B X old start cap base positions blocks t
    (Scheduled.tapes (t := (sh).ties) (w := w) X S.graph (Nat.two_pow_pos _) hc B.refresh c start
      (sh).stride)
    (order sh) m rs header pitch pos room before fit run

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCoreBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online realization of the selected refresh's descriptor arrays

The graph at the old canonical incidence columns is the only graph read by
the source. Its size controls the packed allocation. The resulting packets
occupy exactly group one of the refresh calendar and retain both the
successor incidence and the chosen local motif records.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM BlockPlanner Schedule DescriptorSpace Compression Compression.DegreeRefresh
open Compression.Refresh
open PortRefresh PortRefresh.Allocation PortRefresh.LevelRecipe SourceTransport SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent + g))
variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos
    S.port_order).1 B.refresh)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "cur" => Script.levelsPerBlock scr * t + S.steps
local notation "start" => arrayBase L cur
local notation "s₀" => RefreshBlockPlan.shape B
local notation "ties" => RefreshBlockPlan.order B
local notation "P" => plan X (S.degreeExponent 0) (s₀).dH (s₀).ties (s₀).stride start
local notation "hC" => (S.port_bound.connected_and_pos S.port_order).1
local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "Y" => dyadicRefreshNext X S.graph hE hC B.refresh S.port_order S.degree_bounds.2 c
local notation "N" => X.positions * 2 ^ S.portExponent
local notation "old" => packedIncidence L w cur N
local notation "W" => BlockGroups.refresh B 1

/-- The upper bound and origin of every old source column, with room for all
physical slots of the incoming graph before the first scratch cell. -/
theorem source_region (current : Fin (L).levels) (idx : current.val = cur)
    (size : X.positions ≤ positions) (fit : endAddress L < 2 ^ w) (j : Fin 6) :
    levelStart L 0 ≤ ((old).column j).val ∧ ((old).column j).val + (P).segments ≤ start := by
  have degree : 2 ^ S.portExponent ≤ slotDegree S := le_max_left ..
  have capacity : N ≤ slotCapacity L := Nat.mul_le_mul size degree
  have room := packed_incidence_room L fit current capacity
  rw [idx] at room
  have hj := Nat.mul_le_mul_right (N) j.isLt
  rw [Nat.succ_mul] at hj
  have head : ((old).column j).val = incidenceStart L cur + j.val * (N) := by
    rw [packed_column]
    exact Nat.mod_eq_of_lt (by change incidenceStart L cur + j.val * (N) < 2 ^ w; omega)
  have seg : (P).segments = N := congrArg (· * 2 ^ S.portExponent)
    (bundleCount_positions X (IncidenceDirectory.baseOrder X))
  rw [head,seg]
  refine ⟨(levelStart_mono L (Nat.zero_le _)).trans ((Nat.le_add_right ..).trans
    (Nat.le_add_right ..)),?_⟩
  change incidenceStart L cur + j.val * (N) + (N) ≤ incidenceStart L cur + 6 * slotCapacity L
  exact (by omega : incidenceStart L cur + j.val * (N) + (N) ≤ incidenceStart L cur + 6 * (N)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 6 capacity) _)

set_option maxHeartbeats 900000 in
-- The calendar walk reuses the chosen graph and its typed motif grid.
theorem build_group (termCap cap : ℕ) (m : Memory w) (ht : t < blocks) (size : X.positions ≤
    positions)
    (fit : endAddress L < 2 ^ w) (rows : m (pt).rows.val = (directoryRows L : BurstRAM.Word w))
    (pitch : m ((pt).directory - 1).val = (levelWords L : BurstRAM.Word w))
    (clock : scanCap scr (max 64 termCap) ≤ cap)
    (header : Header (Fintype.card X.Base) g (levelStart L cur) start old m)
    (represented : (old).Represents X m)
    (termBits : termConstant S.graph hE hC B.refresh ties + 4 * Nat.clog 2 (X.maxWireWidth + 1) ≤ w)
    (nextWidth : (Y).maxWireWidth < 2 ^ w)
    (budget : TermWorker.budget B.refresh (s₀).ties ((s₀).ports * (s₀).dH) w X.maxWireWidth ≤
      termCap)
    (positive : 0 < termCap) :
    ∃ ps : List (Packet scr w), SourceOnline.Group scr L base cap ((scr).initial.length + t *
      (scr).block.length + (W).before.length)
      (directoryRows L) m ps ∧ ps.map (fun p ↦ p.stage.phase) = (W).indices ∧
      Built B base positions blocks t X c termCap m (ps.flatMap SourceWalk.Packet.reports) := by
  have idx : cur < (L).levels := by
    have bound := Nat.mul_le_mul_left (S.steps + 1) ht
    rw [Nat.mul_succ] at bound
    change (S.steps + 1) * t + S.steps < 1 + (S.steps + 1) * blocks
    omega
  let current : Fin (L).levels := ⟨cur,idx⟩
  have source := source_region B base positions blocks t X current rfl size fit
  have room := (BlockLevelFit.refresh B base.val positions blocks current rfl X size fit).1.word
  change (plan X (S.degreeExponent 0) (s₀).dH (s₀).ties (s₀).stride (start + 0 * tableWords
    L)).stop < 2 ^ w at room
  simp only [Nat.zero_mul,Nat.add_zero] at room
  let alloc := prepare_layout X old (S.degreeExponent 0) (s₀).dH (s₀).ties (s₀).stride start
    (fun j ↦ (source j).2) room
  obtain ⟨rs,run,rep,stored,_,charge⟩ := Build.build X S.graph hE hC B.refresh S.port_order
    S.degree_bounds.2 c
    ties old start (s₀).stride m represented (fun j ↦ (source j).2) le_rfl room termBits nextWidth
      termCap budget
  have native := Scheduled.verified_sources X S.graph hE hC B.refresh S.port_order
    S.degree_bounds.2 c
    ties old start (s₀).stride (levelStart L 0) termCap alloc m rs represented
    (fun j ↦ (source j).1) (fun j ↦ (source j).2) le_rfl room termBits nextWidth budget run
  have before : levelStart L cur + 60 < start := by
    change levelStart L cur + 60 < levelStart L cur + 66 + 6 * slotCapacity L
    omega
  have Hfit := (levelStart_mono L (Nat.zero_le _)).trans_lt fit
  obtain ⟨raw,wr⟩ := raw_window B X c old start termCap base positions blocks t m rs header pitch
    positive room before Hfit native
  have clocks (j : Fin (scr).size) := scanCap_clocks
    (p := ⟨HeaderPacket.attach scr j (pt).data 0 m (max 64 termCap) [],m,[]⟩) _ le_rfl clock
  have existsPart : 1 < (BlockGroups.refreshParts B).length := by
    rw [BlockGroups.refreshParts_length]
    decide
  have live (j : Fin ((BlockGroups.refreshParts B)[1]'existsPart).length) :
      Window.ordinal (A := scr) t ((W).index j) < directoryRows L := by
    rw [(W).ordinal_index,BlockProgram.directory_rows,(scr).calendar_total]
    have pos := ((W).position j).isLt
    have mul := Nat.mul_le_mul_right (scr).block.length ht
    rw [Nat.succ_mul] at mul
    omega
  obtain ⟨ps,grp,phases,logs⟩ := (W).group L base t rfl rfl Hfit cap (max 64 termCap) m rs raw
    rows pitch live (fun j _ ↦ (clocks j).1) (fun j _ ↦ (clocks j).2)
  refine ⟨ps,grp,phases,?_⟩
  rw [logs]
  exact ⟨alloc.regions.fits,⟨alloc,run⟩,rep,stored,wr,charge.trans
    (Build.charge_le_positions (t := (s₀).ties) X S.graph hE hC B.refresh S.port_order
      S.degree_bounds.2 c)⟩

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceObservableFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovering a write footprint from native replay and an external frame

Once a native schedule reads only its data region, the same reports execute
on every memory agreeing there. A write to an outside cell would force its
final value independently of its initial value. Thus a frame theorem valid
for all such initial memories excludes even temporary writes to the cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceTransport

open BurstRAM

variable {w : ℕ} {J : Type*} {src : J → Memory w → List (Report w) → Prop}
variable {data : ℕ → Prop}

theorem walk_deterministic (det : ∀ j m a b, src j m a → src j m b → a = b)
    {js : List J} {m : Memory w} {as bs : List (Report w)}
    (h : SourceWalk src js m as) (g : SourceWalk src js m bs) : as = bs := by
  induction h generalizing bs with
  | done => cases g; rfl
  | @next j js m a b ha hb ih =>
    cases g with
    | @next _ _ _ a' b' ha' hb' =>
      obtain rfl := det j m a a' ha ha'
      exact congrArg (a++·) (ih hb')

end CompressorRecords.SourceTransport

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSelectorLogs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact preparation, selector and suffix reports of the refresh calendar

Split the actual native source at its term ordinal. The prefix is the
preparation reported by the graph builder. The selector consumes the
canonical worker tapes. Every other stage reads an empty choice tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PhaseRecipe BlockPlanner Schedule
open DescriptorSpace PortRefresh PortRefresh.LevelRecipe PortRefresh.Allocation SourceTransport
open scoped Fin.CommRing

variable {w : ℕ}

private theorem split_walk {J : Type*} {src : J → Memory w → List (Report w) → Prop}
    (a b : List J) {m : Memory w} {rs : List (Report w)} (walk : SourceWalk src (a++b) m rs) :
    ∃ left right, rs=left++right ∧ SourceWalk src a m left ∧ SourceWalk src b (after m (eventLog left)) right := by
  induction a generalizing m rs with
  | nil => exact ⟨[],rs,rfl,.done _,walk⟩
  | cons j js ih =>
    cases walk with
    | @next _ _ _ head tail current more =>
      obtain ⟨pre,post,eqn,hp,hs⟩ := ih more
      refine ⟨head++pre,post,by rw [eqn,List.append_assoc],.next current hp,?_⟩
      rw [SourceWalk.after_append]; exact hs

private theorem weaken {J : Type*} {src dst : J → Memory w → List (Report w) → Prop}
    (imp : ∀ j m rs, src j m rs → dst j m rs) {js : List J} {m : Memory w} {rs : List (Report w)}
    (h : SourceWalk src js m rs) : SourceWalk dst js m rs := by
  induction h with
  | done => exact .done _
  | next h _ ih => exact .next (imp _ _ _ h) ih

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
local notation "sh" => RefreshBlockPlan.shape B
local notation "hd" => S.degree_bounds.2
local notation "hc" => (S.port_bound.connected_and_pos S.port_order).1
local notation "he" => Nat.two_pow_pos S.expanderExponent
local notation "ties" => RefreshBlockPlan.order B

variable {g : ℕ} (X : State S.portExponent (S.portExponent+g))
variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos S.port_order).1 B.refresh)
variable (old : IncidenceDirectory w) (start termCap low : ℕ)

local notation "P" => plan X (sh).a₀ (sh).dH (sh).ties (sh).stride start
local notation "native" => Scheduled.Source X S.graph he hc B.refresh hd c ties old start (sh).stride termCap
local notation "bounds" => Scheduled.StageBounds (t := (sh).ties) X S.graph he hc B.refresh start (sh).stride low
local notation "checked" => fun j m rs => native j m rs ∧ bounds j m rs
local notation "Q" => Plan.scratch P w
local notation "D" => NewSlots.word (bits := w) (Plan.demand P)
local notation "recordBase" => NewSlots.word (bits := w) (Plan.term P)
local notation "frame" => PrepareLayout X old (sh).a₀ (sh).dH (sh).ties (sh).stride start

open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.Scheduled (demands)

private theorem prepare_walk {L : frame} {m : Memory w} {rs : List (Report w)}
    (h : PrepareRun X old Q D ties (NewSlots.word (2^g)) L.regions.fits m (after m (eventLog rs)) rs) :
    SourceWalk native (RefreshPrepare.stages B) m rs := by
  obtain ⟨rg,rb,ro,ds,⟨hg,hb,ho,_⟩,rows,_,rfl⟩ := h
  have front : SourceWalk native [.gather,.bundles,.offsets] m (rg++rb++ro) := by
    rw [List.append_assoc]; exact .next hg (.next hb (.singleton ho))
  apply front.append
  rw [SourceWalk.after_append,SourceWalk.after_append]
  exact demands X S.graph he hc B.refresh hd c ties old start (sh).stride termCap rows

/-- All chronological calls of either side of the selector are deterministic. -/
theorem side_quiet {js : List (Stage sh)} {m : Memory w} {rs : List (Report w)}
    (quiet : ∀ j ∈ js, j ≠ .term) (run : SourceWalk checked js m rs) :
    branchPaths rs = List.replicate rs.length [] := by
  induction run with
  | done => rfl
  | @next j js m pre post one _ ih =>
    have eqn := ((runSegment_iff ..).mp one.1).2.2
    have ne := quiet j List.mem_cons_self
    have h : branchPaths pre = List.replicate pre.length [] := by
      have h' : branchPaths pre = List.replicate (j.limit X start-j.first) [] := by
        cases j <;> first | exact eqn | exact (ne rfl).elim
      have len := congrArg List.length h'
      simp only [branchPaths,List.length_map,List.length_replicate] at len
      rwa [len]
    have rest := ih (fun j hj => quiet j (List.mem_cons_of_mem _ hj))
    rw [branchPaths,List.map_append,List.length_append,List.replicate_add]
    change branchPaths pre ++ branchPaths post = _
    rw [h,rest]

/-- The exact split of the reports simultaneously retains the real native
stage proofs and the graph builder's preparation/term/suffix memory interfaces. -/
theorem split_logs {m : Memory w} {rs : List (Report w)} (L : frame)
    (build : Build.Run X S.graph he hc B.refresh S.port_order hd c ties old start (sh).stride termCap L m rs)
    (actual : SourceWalk checked (LevelRecipe.order sh) m rs) :
    ∃ pre terms tail, rs=pre++terms++tail ∧
      (let m₁ := after m (eventLog pre)
       let m₂ := after m₁ (eventLog terms)
       SourceWalk checked (RefreshPrepare.stages B) m pre ∧ checked .term m₁ terms ∧
       SourceWalk checked (afterTerm B) m₂ tail ∧
       PrepareRun X old Q D ties (NewSlots.word (2^g)) L.regions.fits m m₁ pre ∧
       termRun S.graph he hc B.refresh ties X D recordBase (sh).stride termCap (blockTapes S.graph he hc B.refresh X c w) m₁ = some terms ∧
       Finish.Run X S.graph he hc B.refresh S.port_order hd c recordBase (sh).stride ((P).inputs w) ((P).output w) m₂ tail) := by
  obtain ⟨prep,ts,suf,eqn,hp,ht,hs⟩ := build
  rw [stage_split] at actual
  obtain ⟨pre,rest,all,hpre,hrest⟩ := split_walk (RefreshPrepare.stages B) (.term::afterTerm B) actual
  cases hrest with
  | @next _ _ _ termLog tail chosen last =>
    have same : pre=prep := walk_deterministic (src := native) (fun _ _ _ _ a b => Option.some.inj (a.symm.trans b))
      (weaken (dst := native) (fun _ _ _ h => h.1) hpre) (prepare_walk B X c old start termCap (L := L) hp)
    subst prep
    have lengthEq : termLog.length=ts.length := by
      have ln := congrArg List.length (((runSegment_iff ..).mp chosen.1).2.2)
      have lt := congrArg List.length (((runSegment_iff ..).mp ht).2.2)
      simpa only [branchPaths,List.length_map] using ln.trans lt.symm
    have ab : pre++(termLog++tail) = pre++(ts++suf) := (all.symm.trans eqn).trans (List.append_assoc ..)
    have ss := List.append_cancel_left ab
    obtain ⟨rfl,rfl⟩ := List.append_inj ss lengthEq
    refine ⟨pre,termLog,tail,?_,hpre,chosen,last,hp,ht,hs⟩
    exact all.trans (List.append_assoc ..).symm

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSplitWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three consecutive online windows around the refresh selector

Each native subwalk retains its reports while the dispatcher computes its
own rows. The earlier physical columns and the level header survive all
three subwalks, since every worker writes only to its refresh workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PhaseRecipe BlockPlanner Schedule
open DescriptorSpace PortRefresh PortRefresh.LevelRecipe PortRefresh.Allocation SourceTransport SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
local notation "scr" => BlockProgram.script B
local notation "sh" => RefreshBlockPlan.shape B
local notation "I" => RefreshCore.input B
local notation "W" => BlockGroups.refresh B 1

theorem select_before : (selectWindow B).before.length = (W).before.length+(RefreshPrepare.stages B).length := by
  change ((W).before ++ _).length = _
  rw [List.length_append]; congr 1
  simp [lists,List.length_map]

theorem finish_before : (finishWindow B).before.length =
    (W).before.length+(RefreshPrepare.stages B).length+1 := by
  change ((W).before ++ _).length = _
  rw [List.length_append]
  simp [lists,List.length_map,Nat.add_assoc]

theorem select_index : (selectWindow B).index 0 = RefreshCore.index B (CanonicalWorker.refreshTermIndex B) := by
  have len : (RefreshPrepare.stages B).length = 3+(sh).ties := by simp [RefreshPrepare.stages]; omega
  apply Fin.ext
  rw [Window.index_val,select_before,RefreshCore.index,Window.index_val,Fin.val_cast,CanonicalWorker.refreshTermIndex_val,len]
  change (scr).initial.length+((W).before.length+(3+(sh).ties))+0 =
    (scr).initial.length+(W).before.length+(3+(sh).ties)
  omega

variable {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent+g))
variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos S.port_order).1 B.refresh)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "cur" => Script.levelsPerBlock scr*t+S.steps
local notation "head" => levelStart L cur
local notation "H" => levelStart L 0
local notation "start" => arrayBase L cur
local notation "old" => packedIncidence L w cur (X.positions*2^S.portExponent)
local notation "P" => plan X (sh).a₀ (sh).dH (sh).ties (sh).stride start
local notation "hc" => (S.port_bound.connected_and_pos S.port_order).1
local notation "he" => Nat.two_pow_pos S.expanderExponent
local notation "hd" => S.degree_bounds.2
local notation "ties" => RefreshBlockPlan.order B

variable (termCap : ℕ)
local notation "src" => Scheduled.Source X S.graph he hc B.refresh hd c ties old start (sh).stride termCap
local notation "bounded" => Scheduled.StageBounds (t := (sh).ties) X S.graph he hc B.refresh start (sh).stride H

/-- Attach one contiguous subwalk and retain its exact report list and
the state of the header needed by the next subwalk. -/
theorem attach_part (js : List (Stage sh)) (win : Window scr (js.map (RefreshBlockPlan.stage B I)))
    {m : Memory w} {rs : List (Report w)} (entry : EntryState B base positions blocks t X m)
    (ht : t < blocks) (fit : H < 2^w) (room : (P).stop < 2^w) (before : head+60 < start)
    (positive : 0 < termCap) (cap : ℕ) (clock : SourceOnline.scanCap scr (max 64 termCap) ≤ cap)
    (walk : SourceWalk (fun j m rs => src j m rs ∧ bounded j m rs) js m rs) :
    ∃ ps : List (SourceOnline.Packet scr w),
      Group scr L base cap ((scr).initial.length+t*(scr).block.length+win.before.length) (directoryRows L) m ps ∧
      ps.map (fun p => p.stage.phase) = win.indices ∧ ps.flatMap SourceWalk.Packet.reports = rs ∧
      EntryState B base positions blocks t X (after m (eventLog rs)) := by
  obtain ⟨raw,wr⟩ := raw_stages B X old start termCap base positions blocks t
    (Scheduled.tapes (t := (sh).ties) (w := w) X S.graph he hc B.refresh c start (sh).stride)
    js m rs entry.header entry.pitch positive room before fit walk
  have live (j : Fin (js.map (RefreshBlockPlan.stage B I)).length) : Window.ordinal (A:=scr) t (win.index j) < directoryRows L := by
    rw [win.ordinal_index,BlockProgram.directory_rows,(scr).calendar_total]
    have mul := Nat.mul_le_mul_right (scr).block.length ht
    rw [Nat.succ_mul] at mul
    have loc := (win.position j).isLt
    omega
  have clocks (j : Fin (scr).size) := scanCap_clocks
    (p := ⟨HeaderPacket.attach scr j (pt).data 0 m (max 64 termCap) [],m,[]⟩) _ le_rfl clock
  obtain ⟨ps,grp,labels,reports⟩ := win.group L base t rfl rfl fit cap (max 64 termCap) m rs raw
    entry.rows entry.pitch live (fun j _ => (clocks j).1) (fun j _ => (clocks j).2)
  have keep (x : ℕ) (lt : x < start) : after m (eventLog rs) x = m x :=
    after_outside m wr (fun h => (Nat.not_le_of_lt lt) h.1)
  have lo := levelStart_mono L (Nat.zero_le cur)
  have gap := Window.lowCells (A := scr) L base rfl rfl fit
  exact ⟨ps,grp,labels,reports,entry.header.keep (fun j hj => keep _ (by omega)),
    (keep _ (gap.1.trans (by omega))).trans entry.rows,(keep _ (gap.2.trans (by omega))).trans entry.pitch⟩

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshGroupSplit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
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
local notation "cur" => Script.levelsPerBlock scr*t+S.steps
local notation "head" => levelStart L cur
local notation "H" => levelStart L 0
local notation "start" => arrayBase L cur
local notation "old" => packedIncidence L w cur (X.positions*2^S.portExponent)
local notation "sh" => RefreshBlockPlan.shape B
local notation "P" => plan X (sh).a₀ (sh).dH (sh).ties (sh).stride start
local notation "hc" => (S.port_bound.connected_and_pos S.port_order).1
local notation "he" => Nat.two_pow_pos S.expanderExponent
local notation "hd" => S.degree_bounds.2
local notation "ties" => RefreshBlockPlan.order B
local notation "W" => BlockGroups.refresh B 1
local notation "ord" => (scr).initial.length+t*(scr).block.length+(W).before.length
local notation "total" => directoryRows L
local notation "o" => PassOrigin.refresh (B:=B) (f:=f) (hf:=hf) X

variable {B f hf base positions blocks t X c}

variable (B f hf base positions blocks t X c)

private theorem quiet_packets {A : Script} {u : Memory w} {ps : List (SourceOnline.Packet A w)} {rs : List (Report w)}
    (chron : SourceWalk.Chronological SourceOnline.Visit.Runs u ps) (logs : ps.flatMap SourceWalk.Packet.reports = rs)
    (empty : branchPaths rs = List.replicate rs.length []) :
    ∀ p ∈ ps, p.stage.choices = List.replicate p.stage.choices.length [] :=
  ScheduledTrace.packet_quiet_of_flat (((PublishedHeads.chronological_tapes u ps chron).trans
    (congrArg branchPaths logs)).trans empty)

private theorem one_packet {A : Script} {ps : List (SourceOnline.Packet A w)} (h : ps.length = 1) :
    ∃ p, ps = [p] := by
  cases ps with
  | nil => simp at h
  | cons p ps =>
    have hl : ps.length=0 := by rw [List.length_cons] at h; omega
    exact ⟨p,by rw [List.eq_nil_iff_length_eq_zero.mpr hl]⟩

set_option maxHeartbeats 1500000 in
/-- Install the three actual windows for a specified already-verified
refresh run. Their concatenated packets reproduce its exact report list. -/
theorem split_verified (termCap cap : ℕ) (m : Memory w) (rs : List (Report w))
    (ht : t < blocks) (fit : H < 2^w) (room : (P).stop < 2^w) (before : head+60 < start)
    (positive : 0 < termCap) (clock : scanCap scr (max 64 termCap) ≤ cap)
    (entry : EntryState B base positions blocks t X m)
    (alloc : PrepareLayout X old (sh).a₀ (sh).dH (sh).ties (sh).stride start)
    (build : Build.Run X S.graph he hc B.refresh S.port_order hd c ties old start (sh).stride termCap alloc m rs)
    (actual : SourceWalk (fun j u logs => Scheduled.Source X S.graph he hc B.refresh hd c ties old start (sh).stride termCap j u logs ∧
      Scheduled.StageBounds (t := (sh).ties) X S.graph he hc B.refresh start (sh).stride H j u logs)
      (LevelRecipe.order sh) m rs) :
    ∃ pre sel tail, SelectedSplit B f hf base positions blocks t X c termCap cap m pre sel tail ∧
      (pre++sel::tail).flatMap SourceWalk.Packet.reports = rs := by
  obtain ⟨rp,rt,rf,all,bp,bt,bf,prep,term,finish⟩ := split_logs B X c old start termCap H alloc build actual
  let prefixMem := after m (eventLog rp)
  let suffixMem := after prefixMem (eventLog rt)
  obtain ⟨pre,hp,pLab,pLog,next⟩ := attach_part B base positions blocks t X c termCap (RefreshPrepare.stages B)
    (RefreshPrepare.window B) entry ht fit room before positive cap clock bp
  obtain ⟨ss,hs,sLab,sLog,last⟩ := attach_part B base positions blocks t X c termCap [.term]
    (selectWindow B) next ht fit room before positive cap clock (.singleton bt)
  obtain ⟨tail,htail,tLab,tLog,_⟩ := attach_part B base positions blocks t X c termCap (afterTerm B)
    (finishWindow B) last ht fit room before positive cap clock bf
  have npre : pre.length = (RefreshPrepare.stages B).length := by
    simpa only [List.length_map,Window.indices,List.length_ofFn] using congrArg List.length pLab
  have one : ss.length = 1 := by simpa only [List.length_map,Window.indices,List.length_ofFn,List.length_cons,List.length_nil] using congrArg List.length sLab
  obtain ⟨sel,rfl⟩ := one_packet one
  have slog : sel.reports=rt := by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using sLog
  have ppost : post m pre = prefixMem := by rw [post,pLog]
  have sinput : sel.input = prefixMem := hs.chronological.1
  have sout : sel.output = suffixMem := by rw [SourceWalk.Packet.output,sinput,slog]
  have ord₁ : (scr).initial.length+t*(scr).block.length+(selectWindow B).before.length = ord+pre.length := by
    rw [select_before,npre]; omega
  have ord₂ : (scr).initial.length+t*(scr).block.length+(finishWindow B).before.length = ord+pre.length+1 := by
    rw [finish_before,npre]; omega
  have hp' : Group scr L base cap ord total m pre := hp
  have hs' : Group scr L base cap (ord+pre.length) total (post m pre) [sel] := by rw [ppost,← ord₁]; exact hs
  have ht' : Group scr L base cap (ord+pre.length+1) total (post (post m pre) [sel]) tail := by
    rw [← ord₂,ppost,post,List.flatMap_cons,List.flatMap_nil,List.append_nil,slog]; exact htail
  have rest := hs'.append ht'
  have whole : Group scr L base cap ord total m (pre++sel::tail) := hp'.append rest
  have index' : sel.stage.phase=(selectWindow B).index 0 := by
    simp only [List.map_cons,List.map_nil,Window.indices,List.ofFn_succ,List.ofFn_zero,List.cons.injEq,and_true] at sLab
    exact sLab.trans (congrArg (selectWindow B).index (Fin.ext (by rfl)))
  have qp := side_quiet B X c old start termCap H (by
    intro j hj
    rintro rfl
    simp [RefreshPrepare.stages] at hj) bp
  have qt := side_quiet B X c old start termCap H (by
    intro j hj; rintro rfl
    simp [afterTerm] at hj) bf
  have sc : branchPaths sel.reports = sel.stage.choices := ((runSegment_iff ..).mp hs.chronological.2.1).2.2
  have tape : sel.stage.choices = List.ofFn (workerTapes o w c) := sc.symm.trans
    ((congrArg branchPaths slog).trans (CanonicalWorker.refresh_branches B f hf X c w old start termCap bt.1))
  refine ⟨pre,sel,tail,⟨whole,pLab,index'.trans (select_index B),tLab,?_,quiet_packets hp.chronological pLog qp,
    tape,quiet_packets htail.chronological tLog qt,alloc.regions.fits,?_,?_,?_⟩,?_⟩
  · rw [npre]; simp [RefreshPrepare.stages]; omega
  · rw [ppost,pLog]; exact prep
  · rw [sinput,slog]; exact term
  · rw [sout,tLog]; exact finish
  · simp only [List.flatMap_append,List.flatMap_cons,pLog,slog,tLog,List.append_assoc] at all ⊢
    exact all.symm

set_option maxHeartbeats 1400000 in
/-- Split a complete refresh construction already produced by the core
builder. Its report list and final stored memory are the same after packet
attachment. The prefix and singleton now retain their individual reports. -/
theorem split_built (termCap cap : ℕ) (m : Memory w) (rs : List (Report w))
    (ht : t < blocks) (size : X.positions ≤ positions) (fit : endAddress L < 2^w)
    (entry : EntryState B base positions blocks t X m)
    (represented : (old).Represents X m)
    (termBits : termConstant S.graph he hc B.refresh ties+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (nextWidth : (dyadicRefreshNext X S.graph he hc B.refresh S.port_order hd c).maxWireWidth < 2^w)
    (budget : TermWorker.budget B.refresh (sh).ties ((sh).ports*(sh).dH) w X.maxWireWidth ≤ termCap)
    (positive : 0 < termCap) (clock : scanCap scr (max 64 termCap) ≤ cap)
    (built : Built B base positions blocks t X c termCap m rs) :
    ∃ pre sel tail, SelectedSplit B f hf base positions blocks t X c termCap cap m pre sel tail ∧
      (pre++sel::tail).flatMap SourceWalk.Packet.reports = rs := by
  have idx : cur < (L).levels := by
    have h := Nat.mul_le_mul_left (S.steps+1) ht
    rw [Nat.mul_succ] at h
    change (S.steps+1)*t+S.steps < 1+(S.steps+1)*blocks; omega
  let current : Fin (L).levels := ⟨cur,idx⟩
  have source := source_region B base positions blocks t X current rfl size fit
  have room := (BlockLevelFit.refresh B base.val positions blocks current rfl X size fit).1.word
  change (plan X (S.degreeExponent 0) (sh).dH (sh).ties (sh).stride (start+0*tableWords L)).stop < 2^w at room
  simp only [Nat.zero_mul,Nat.add_zero] at room
  obtain ⟨alloc,run⟩ := built.source
  have actual := Scheduled.verified_sources X S.graph he hc B.refresh S.port_order hd c ties old start
    (sh).stride H termCap alloc m rs represented (fun j => (source j).1) (fun j => (source j).2)
    le_rfl room termBits nextWidth budget run
  have before : head+60 < start := by change head+60 < head+66+6*slotCapacity L; omega
  exact split_verified B f hf base positions blocks t X c termCap cap m rs ht
    ((levelStart_mono L (Nat.zero_le _)).trans_lt fit) room before positive clock entry alloc run actual

/-- Execute the complete selected refresh and retain its exact selector
split alongside the represented next graph and all stored history fields. -/
theorem build_split_oai (termCap cap : ℕ) (m : Memory w) (ht : t < blocks) (size : X.positions ≤ positions)
    (fit : endAddress L < 2^w) (entry : EntryState B base positions blocks t X m)
    (represented : (old).Represents X m)
    (termBits : termConstant S.graph he hc B.refresh ties+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (nextWidth : (dyadicRefreshNext X S.graph he hc B.refresh S.port_order hd c).maxWireWidth < 2^w)
    (budget : TermWorker.budget B.refresh (sh).ties ((sh).ports*(sh).dH) w X.maxWireWidth ≤ termCap)
    (positive : 0 < termCap) (clock : scanCap scr (max 64 termCap) ≤ cap) :
    ∃ pre sel tail, SelectedSplit B f hf base positions blocks t X c termCap cap m pre sel tail ∧
      Built B base positions blocks t X c termCap m ((pre++sel::tail).flatMap SourceWalk.Packet.reports) := by
  obtain ⟨ps,_,_,built⟩ := build_group B base positions blocks t X c termCap cap m ht size fit entry.rows entry.pitch
    clock entry.header represented termBits nextWidth budget positive
  obtain ⟨pre,sel,tail,h,hr⟩ := split_built B f hf base positions blocks t X c termCap cap m _ ht size fit entry
    represented termBits nextWidth budget positive clock built
  exact ⟨pre,sel,tail,h,hr ▸ built⟩

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.RefreshCore.build_split_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.RefreshCore.build_split_oai.{u_1, u_2}
