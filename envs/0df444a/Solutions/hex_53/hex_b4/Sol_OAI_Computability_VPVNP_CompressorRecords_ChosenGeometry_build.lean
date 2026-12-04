-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ChosenGeometry.build
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:34.289152+00:00
-- url     : https://prove2.me/submissions/b4858550-4693-4c7d-a3d5-4dcae402a226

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- The physical write log implements precisely the two updates used in the next call. -/
theorem after_collectEvents (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w) :
    after mem (collectEvents pub mem i) = collectUpdate pub mem i := rfl

theorem collectEvents_work (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w) :
    (collectEvents pub mem i).length = 22 ∧ countProbes (collectEvents pub mem i) = 4 := by
  exact ⟨rfl, rfl⟩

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimageScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The preimage-list pass of the descriptor builder

Store the selected placement in increasing old-site order, followed by a count per new
site and a rectangular array of bounded preimage lists. The native visit from
`CompressorRecordPreimages` appends one old-site identifier to exactly its selected row.
The complete pass builds the placement fibers in scan order using five calls-plus-probes
per old site, starting with a zero count in each new-site row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem preimagePrefix_succ (place : Word w → Word w) (owner : Word w) (k : ℕ) :
    preimagePrefix place owner (k + 1) =
      preimagePrefix place owner k ++ (if place (Fin.ofNat (2 ^ w) k) = owner then [(Fin.ofNat (2 ^ w) k)] else []) := by
  simp only [preimagePrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.filter_append, List.filter_cons, List.filter_nil, beq_iff_eq]

private theorem preimagePrefix_mono (place : Word w → Word w) (owner : Word w) :
    Monotone (fun k => (preimagePrefix place owner k).length) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [preimagePrefix_succ, List.length_append]
  omega

/-- A valid row of a different owner is disjoint from the current owner's row. -/
private theorem rows_apart {pub : Fin 6 → Word w} (a : RowRegions pub)
    {v u : Word w} (hv : v < pub 2) (hu : u < pub 2) (hne : v ≠ u) :
    (rowAt pub v).val + (pub 4).val ≤ (rowAt pub u).val ∨
    (rowAt pub u).val + (pub 4).val ≤ (rowAt pub v).val := by
  rw [rowAt_val a hv, rowAt_val a hu]
  have hn : v.val ≠ u.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · left
    have hh := Nat.mul_le_mul_right (pub 4).val (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega
  · right
    have hh := Nat.mul_le_mul_right (pub 4).val (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega

private theorem count_before_row {pub : Fin 6 → Word w} (a : RowRegions pub)
    {u v : Word w} (hu : u < pub 2) (hv : v < pub 2) :
    (countAt pub u).val < (rowAt pub v).val := by
  rw [countAt_val a hu, rowAt_val a hv]
  change u.val < (pub 2).val at hu
  have := a.countsBeforeRows
  omega

theorem preimagesAt_step {pub : Fin 6 → Word w} (a : RowRegions pub) {place : Word w → Word w}
    (legal : ∀ i : Word w, i < pub 0 → place i < pub 2)
    (capacity : ∀ v : Word w, v < pub 2 →
      (preimagePrefix place v (pub 0).val).length ≤ (pub 4).val)
    {i : Word w} (hi : i < pub 0) {mem : Memory w} (h : PreimagesAt pub place mem i.val) :
    ownerAt pub mem i < pub 2 ∧ mem (countAt pub (ownerAt pub mem i)).val < pub 4 ∧
      PreimagesAt pub place (collectUpdate pub mem i) (i.val + 1) := by
  let v := place i
  have hv : v < pub 2 := legal i hi
  have howner : ownerAt pub mem i = v := h.owners i hi
  have row := h.rows v hv
  have hi' : i.val + 1 ≤ (pub 0).val := hi
  have hiCast : Fin.ofNat (2 ^ w) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hprefix : preimagePrefix place v (i.val + 1) = preimagePrefix place v i.val ++ [i] := by
    rw [preimagePrefix_succ, hiCast, ite_eq_left (show place i = v from rfl)]
  have hlen : (preimagePrefix place v i.val).length < (pub 4).val := by
    have hh := (preimagePrefix_mono place v hi').trans (capacity v hv)
    simp only [hprefix, List.length_append, List.length_singleton] at hh
    omega
  have hcap : (mem (countAt pub v).val).val < (pub 4).val := row.1.trans_lt hlen
  refine ⟨howner ▸ hv, howner ▸ hcap, ?_⟩
  let addr := rowAt pub v + mem (countAt pub v).val
  have haddr : addr.val = (rowAt pub v).val + (mem (countAt pub v).val).val := by
    have := row_fits a hv
    rw [show addr = _ from rfl, Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  have hwrite : collectUpdate pub mem i =
      writeMemory (writeMemory mem addr i) (countAt pub v) (mem (countAt pub v).val + 1) := by
    simp [collectUpdate, howner, addr]
  rw [hwrite]
  constructor
  · intro j hj
    have hstart := a.ownersBeforeCounts
    change j.val < (pub 0).val at hj
    have hbefore : (pub 1 + j).val < (countAt pub v).val := by
      rw [countAt_val a hv, Fin.val_add, Nat.mod_eq_of_lt (by have := (pub 3).isLt; omega)]
      omega
    have hrow := count_before_row a hv hv
    simpa [ownerAt, writeMemory, hbefore.ne, show (pub 1 + j).val ≠ addr.val by omega]
      using h.owners j hj
  · intro u hu
    by_cases he : u = v
    · subst u
      rw [hprefix]
      exact appendRecord_represents row hlen (row_fits a hv) (Or.inl (count_before_row a hv hv))
    · rw [preimagePrefix_succ, hiCast, ite_eq_right (Ne.symm he), List.append_nil]
      have hca : (countAt pub u).val ≠ (countAt pub v).val := by
        rw [countAt_val a hu, countAt_val a hv]
        exact fun hh => he (Fin.ext (Nat.add_left_cancel hh))
      have hur := count_before_row a hu hv
      have huc := count_before_row a hv hu
      obtain ⟨hl, hvals⟩ := h.rows u hu
      constructor
      · simpa [writeMemory, hca, show (countAt pub u).val ≠ addr.val by omega] using hl
      · intro b
        have hb := (preimagePrefix_mono place u (Nat.le_of_lt hi)).trans (capacity u hu)
        change (preimagePrefix place u i.val).length ≤ (pub 4).val at hb
        have hbl := b.isLt
        have hrows := rows_apart a hu hv he
        simpa [writeMemory, show (rowAt pub u).val + b.val ≠ (countAt pub v).val by omega,
          show (rowAt pub u).val + b.val ≠ addr.val by omega] using hvals b

/-- All calls of the actual preimage pass, starting at any valid intermediate cursor.
The final memory contains the complete ordered fibers through the resulting cursor. -/
theorem collectPreimages_run {pub : Fin 6 → Word w} (a : RowRegions pub)
    {place : Word w → Word w} (legal : ∀ i : Word w, i < pub 0 → place i < pub 2)
    (capacity : ∀ v : Word w, v < pub 2 →
      (preimagePrefix place v (pub 0).val).length ≤ (pub 4).val)
    {mem : Memory w} {k : ℕ} (h : PreimagesAt pub place mem k)
    (steps : ℕ) (hb : k + steps ≤ (pub 0).val) :
    let M := (template collectPreimage 3).instantiate w pub
    ∃ rs, runSegment M.program 23 (some (Fin.ofNat (2^w) k)) mem (List.replicate steps []) = some rs ∧
      PreimagesAt pub place (after mem (eventLog rs)) (k + steps) ∧
      rs.length = steps ∧ ∀ r ∈ rs, r.events.length = 22 ∧ countProbes r.events = 4 := by
  let M := (template collectPreimage 3).instantiate w pub
  induction steps generalizing k mem with
  | zero => exact ⟨[], rfl, h, rfl, by simp⟩
  | succ s ih =>
    let i := Fin.ofNat (2 ^ w) k
    have hmax := (pub 0).isLt
    have hval : i.val = k := Nat.mod_eq_of_lt (by omega)
    have hi : i < pub 0 := by change i.val < _; omega
    obtain ⟨ho, hcap, hnext⟩ := preimagesAt_step a legal capacity hi (hval ▸ h)
    have h1 : 1 % (2^w) = 1 := Nat.mod_eq_of_lt (by omega)
    have hnexti : i + 1 = Fin.ofNat (2^w) (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one' _, h1, hval]
      rfl
    let es := collectEvents pub mem i
    let r : Report w := ⟨es, some (i + 1)⟩
    obtain ⟨rs, hrun, hrows, hlength, hcounts⟩ := ih (k := k + 1) (hval ▸ hnext) (by omega)
    refine ⟨r :: rs, ?_, ?_, by simp [hlength], ?_⟩
    · change runSegment M.program 23 (some i) mem (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, collectPreimage_native pub mem i hi ho hcap]
      simp only [M, r, es, after_collectEvents, hnexti, hrun, Option.map_some]
    · have hm : after mem (eventLog (r :: rs)) = after (collectUpdate pub mem i) (eventLog rs) := by
        change List.foldl update mem (es ++ eventLog rs) = _
        rw [List.foldl_append]
        rfl
      simpa [hm, Nat.add_assoc, Nat.add_comm 1 s] using hrows
    · intro rep hr
      rcases List.mem_cons.mp hr with rfl | hs
      · exact collectEvents_work pub mem i
      · exact hcounts rep hs

/-- In particular the pass uses exactly one call and four external probes per old site. -/
theorem preimagePass_cost {rs : List (Report w)} (h : ∀ r ∈ rs, countProbes r.events = 4) :
    RAMBuckets.cost (fun r : Report w => countProbes r.events) rs = 5 * rs.length := by
  induction rs with
  | nil => simp [RAMBuckets.cost]
  | cons r rs ih =>
    rw [RAMBuckets.cost, h r (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      List.length_cons, Nat.mul_succ]
    omega

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordScores
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing the common layout from two word counters

In the second descriptor scan of Appendix E, each term contributes its squared supply
widths to two totals. Clearing the fixed denominators yields nonnegative integers, and
the common positive arc mass cancels. One native word block accumulates an edge's
contribution with two probes. One comparison of the two counters picks the same layout
as the real energy comparison of §7.2, including the tie case.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression.ShrinkEnergy

variable {M T : Type*} [Fintype M] [Fintype T]

theorem layoutScore_energy (q : T → ℚ) (hq : ∀ e, 0 < q e) (width : M → Bool → T → ℕ)
    (p : ℝ) (l : Bool) :
    groupEnergy p (fun i => (q i : ℝ)) width l =
      (layoutScore q width l : ℝ) / ((MotifAdmission.denominator q : ℝ) * p) := by
  rw [groupEnergy, layoutScore, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := MotifAdmission.norm_sq_eq q hq (width m l)
  rw [MotifGrid.norm_sq (MotifGrid.realWidths q) _ (fun e => Rat.cast_pos.mpr (hq e))] at h
  rw [← div_div, ← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [div_div, mul_comm]
  rfl

theorem selectLayout_eq (q : T → ℚ) (hq : ∀ e, 0 < q e) (width : M → Bool → T → ℕ)
    (p : ℝ) (hp : 0 < p) : selectLayout q width = chosenLayout p (fun i => (q i : ℝ)) width := by
  have hcmp : groupEnergy p (fun i => (q i : ℝ)) width false ≤
      groupEnergy p (fun i => (q i : ℝ)) width true ↔
      layoutScore q width false ≤ layoutScore q width true := by
    rw [layoutScore_energy q hq width p, layoutScore_energy q hq width p,
      div_le_div_iff_of_pos_right (mul_pos (Nat.cast_pos.mpr (MotifAdmission.denominator_pos _)) hp),
      Nat.cast_le]
  by_cases h : layoutScore q width false ≤ layoutScore q width true
  · simp [selectLayout, chosenLayout, hcmp.mpr h, not_lt_of_ge h]
  · simp [selectLayout, chosenLayout, (mt hcmp.mp h), lt_of_not_ge h]

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTermScores
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- Enumerating the eight axes by layout and role is the same as summing the four
role scores of the selected layout over the dense motif rows. -/
theorem total_fin_axes (L : Tables w) (m : Memory w) (n : ℕ) (axes : Fin 8 → Axis w)
    (side : ∀ j : Fin 2 × Fin 4, (axes (finProdFinEquiv j)).side = finTwoEquiv j.1)
    (l : Bool) :
    total L m n (List.ofFn axes) l =
      ∑ t : Fin 4, ∑ j : Fin n, (axes (finProdFinEquiv (finTwoEquiv.symm l, t))).weight.val *
        supplyWidth L (axes (finProdFinEquiv (finTwoEquiv.symm l, t))) m j.val ^ 2 := by
  let f (i : Fin 8) := if (axes i).side = l then axisTotal L m n (axes i) else 0
  change ((List.ofFn axes).map _).sum = _
  rw [List.map_ofFn, List.sum_ofFn]
  change ∑ i, f i = _
  rw [← (finProdFinEquiv (m := 2) (n := 4)).sum_comp f, Fintype.sum_prod_type]
  have hs (b : Fin 2) (t : Fin 4) : (axes (finProdFinEquiv (b,t))).side = l ↔ b = finTwoEquiv.symm l := by
    rw [side]; exact finTwoEquiv.eq_symm_apply.symm
  simp only [f, hs, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, if_true]
  apply Finset.sum_congr rfl
  intro t _
  exact (Fin.sum_univ_eq_sum_range (fun i => (axes (finProdFinEquiv (finTwoEquiv.symm l,t))).weight.val *
    supplyWidth L (axes (finProdFinEquiv (finTwoEquiv.symm l,t))) m i ^ 2) n).symm

theorem execute_worker (L : Tables w) (A : Axis w) (m : Memory w) (i : Word w) :
    let M := workerMachine L A
    execute M.program 27 (M.program.start i) m [] = some (workerReport L A m i) := by
  rfl

theorem worker_after (L : Tables w) (A : Axis w) (m : Memory w) (i : Word w) :
    after m (workerReport L A m i).events = writeMemory m (counter L A.side) (nextScore L A m i) := rfl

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

/-- Consecutive dense term rows and a disjoint two-word scratch region implement all
the read/write separation required by the eight passes. -/
theorem Layout.ofIntervals (L : Tables w) (n : ℕ) (axes : List (Axis w))
    (rowSize : 1 < L.termStride.val) (fields : ∀ A ∈ axes, 2+A.coordinate.val < L.termStride.val)
    (termFit : L.termBase.val+n*L.termStride.val ≤ 2^w) (scoreFit : L.scoreBase.val+1 < 2^w)
    (regions : L.termBase.val+n*L.termStride.val ≤ L.scoreBase.val ∨ L.scoreBase.val+2 ≤ L.termBase.val)
    (level : L.levelCell.val < L.scoreBase.val ∨ L.scoreBase.val+1 < L.levelCell.val) : Layout L n axes := by
  have hv (l : Bool) : (counter L l).val = L.scoreBase.val+l.toNat := by
    have hb : l.toNat ≤ 1 := by cases l <;> decide
    rw [counter, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  have endRow (i : ℕ) (hi : i < n) : (i+1)*L.termStride.val ≤ n*L.termStride.val :=
    Nat.mul_le_mul_right _ hi
  constructor
  · intro l k h
    have he := congrArg Fin.val h
    rw [hv, hv] at he
    cases l <;> cases k <;> simp_all
  · intro l h
    have he := congrArg Fin.val h
    rw [hv] at he
    have hb : l.toNat ≤ 1 := by cases l <;> decide
    omega
  · intro i hi l h
    have he := congrArg Fin.val h
    have heR := endRow i hi
    rw [Nat.add_mul, Nat.one_mul] at heR
    rw [repetitions_val L (by omega), hv] at he
    have hb : l.toNat ≤ 1 := by cases l <;> decide
    omega
  · intro A ha i hi l h
    have he := congrArg Fin.val h
    have hf := fields A ha
    have heR := endRow i hi
    rw [Nat.add_mul, Nat.one_mul] at heR
    rw [payload_val L A (by omega), hv] at he
    have hb : l.toNat ≤ 1 := by cases l <;> decide
    omega

private theorem word_succ (k : ℕ) : word (w := w) k + 1 = word (k+1) := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_one', Fin.val_ofNat, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem nextScore_eq (L : Tables w) (A : Axis w) (initial current : Memory w)
    (i : ℕ) (score : Bool → ℕ) (snap : Snapshot L initial current score)
    (hr : ∀ l, repetitions L (word i) ≠ counter L l)
    (hv : ∀ l, payload L A (word i) ≠ counter L l) :
    nextScore L A current (word i) = word (score A.side + A.weight.val * supplyWidth L A initial i ^ 2) := by
  have hrep := snap.frame _ fun l => Fin.val_ne_of_ne (hr l)
  have hpay := snap.frame _ fun l => Fin.val_ne_of_ne (hv l)
  apply Fin.ext
  simp only [nextScore, hrep, hpay, snap.stored, supplyWidth, pow_two, Fin.val_add, Fin.val_mul,
    Fin.val_ofNat, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem snapshot_step (L : Tables w) (A : Axis w) (initial current : Memory w)
    (i : ℕ) (score : Bool → ℕ) (snap : Snapshot L initial current score)
    (distinct : Function.Injective (counter L))
    (hr : ∀ l, repetitions L (word i) ≠ counter L l)
    (hv : ∀ l, payload L A (word i) ≠ counter L l) :
    Snapshot L initial (after current (workerReport L A current (word i)).events)
      (fun l => score l + if A.side = l then A.weight.val * supplyWidth L A initial i ^ 2 else 0) := by
  rw [worker_after, nextScore_eq L A initial current i score snap hr hv]
  constructor
  · intro l
    by_cases h : A.side = l
    · subst l; simp [writeMemory]
    · have hne := Fin.val_ne_of_ne (fun he => h (distinct he.symm) : counter L l ≠ counter L A.side)
      simp [writeMemory, hne, h, snap.stored]
  · intro j hj
    simp [writeMemory, hj, snap.frame j hj]

private theorem probes_append (rs ts : List (Report w)) :
    RAMBuckets.probeCount Report.probes (rs++ts) =
      RAMBuckets.probeCount Report.probes rs + RAMBuckets.probeCount Report.probes ts := by
  have h := RAMBuckets.cost_append Report.probes rs ts
  simp only [RAMBuckets.cost_eq_length_add_probes, List.length_append] at h
  omega

/-- All rows of one role pass, from a fresh private register file at each call. -/
theorem pass (L : Tables w) (A : Axis w) (n : ℕ) (initial current : Memory w)
    (start : Bool → ℕ) (snap : Snapshot L initial current start)
    (distinct : Function.Injective (counter L))
    (hr : ∀ i < n, ∀ l, repetitions L (word i) ≠ counter L l)
    (hv : ∀ i < n, ∀ l, payload L A (word i) ≠ counter L l) :
    ∃ rs, runSegment (workerMachine L A).program 27 (some 0) current (List.replicate n []) = some rs ∧
      Snapshot L initial (after current (eventLog rs))
        (fun l => start l + if A.side = l then axisTotal L initial n A else 0) ∧
      endState (some 0) rs = some (word n) ∧ rs.length = n ∧
      RAMBuckets.probeCount Report.probes rs = 4*n := by
  induction n with
  | zero => exact ⟨[], rfl, by simpa [axisTotal, eventLog, after] using snap, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨rs, hrun, hs, hend, hlen, hcost⟩ := ih
      (fun i hi => hr i (by omega)) (fun i hi => hv i (by omega))
    let m := after current (eventLog rs)
    let r := workerReport L A m (word n)
    have step := snapshot_step L A initial m n _ hs distinct (hr n (by omega)) (hv n (by omega))
    refine ⟨rs ++ [r], ?_, ?_, ?_, by simp [hlen], ?_⟩
    · rw [List.replicate_succ', PrimedSchedule.runSegment_append, hrun, Option.bind_some, hend]
      simp [runSegment, execute_worker, r, m, workerReport]
    · have hm : after current (eventLog (rs ++ [r])) = after m r.events := by
        simp [eventLog, m, after]
      rw [hm]
      convert step using 1
      all_goals try with_reducible_and_instances rfl
      funext l
      by_cases h : A.side = l <;> simp [h, axisTotal, Finset.sum_range_succ, Nat.add_assoc]
    · rw [endState_append, hend]
      change some (word n + 1) = some (word (n+1))
      rw [word_succ]
    · rw [probes_append, hcost]
      change 4 * n + 4 = 4*(n+1)
      omega

theorem run_axes (L : Tables w) (n : ℕ) (axes : List (Axis w))
    (initial current : Memory w) (start : Bool → ℕ) (snap : Snapshot L initial current start)
    (layout : Layout L n axes) :
    ∃ rs, runAxes L n axes current = some rs ∧
      Snapshot L initial (after current (eventLog rs)) (fun l => start l + total L initial n axes l) ∧
      rs.length = axes.length*n ∧ RAMBuckets.probeCount Report.probes rs = axes.length*(4*n) := by
  induction axes generalizing current start with
  | nil => exact ⟨[], rfl, by simpa [total, eventLog, after] using snap, by simp, by simp [RAMBuckets.probeCount]⟩
  | cons A axes ih =>
    obtain ⟨rs, hr, hs, _, hn, hc⟩ := pass L A n initial current start snap layout.distinct
      layout.rep (layout.coord A (List.mem_cons_self ..))
    let m := after current (eventLog rs)
    have smaller : Layout L n axes :=
      ⟨layout.distinct, layout.output, layout.rep, fun a ha => layout.coord a (List.mem_cons_of_mem _ ha)⟩
    obtain ⟨ts, ht, hst, htn, htc⟩ := ih m _ hs smaller
    refine ⟨rs++ts, ?_, ?_, ?_, ?_⟩
    · rw [runAxes, hr]
      change (runAxes L n axes m).bind _ = _
      rw [ht]
      rfl
    · have hm : after current (eventLog (rs++ts)) = after m (eventLog ts) := by simp [eventLog, after, m]
      rw [hm]
      simpa [total, Nat.add_assoc] using hst
    · simp [hn, htn, Nat.add_mul, Nat.add_comm]
    · simp [probes_append, hc, htc, Nat.add_mul, Nat.add_comm]

theorem counter_false (L : Tables w) : counter L false = L.scoreBase := by
  change L.scoreBase + 0 = _
  rw [add_zero]

theorem counter_true (L : Tables w) : counter L true = L.scoreBase + 1 := rfl

theorem execute_clear (L : Tables w) (m : Memory w) :
    let M := clearMachine L
    execute M.program 7 (M.program.start 0) m [] = some (clearReport L) := rfl

theorem clear_snapshot (L : Tables w) (m : Memory w) :
    Snapshot L m (after m (clearReport L).events) (fun _ => 0) := by
  change Snapshot L m (writeMemory (writeMemory m L.scoreBase 0) (L.scoreBase+1) 0) _
  constructor
  · intro l
    cases l <;> simp [counter_false, counter_true, writeMemory]
  · intro j hj
    have h0 : j ≠ L.scoreBase.val := counter_false L ▸ hj false
    have h1 : j ≠ (L.scoreBase+1).val := hj true
    simp only [writeMemory, ite_eq_right h0, ite_eq_right h1]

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

theorem run_eight (L : Tables w) (n : ℕ) (axes : Fin 8 → Axis w) (m : Memory w)
    (layout : Layout L n (List.ofFn axes)) (fit : ∀ l, total L m n (List.ofFn axes) l < 2^w) :
    let score := total L m n (List.ofFn axes)
    let selected : Word w := if score true < score false then 1 else 0
    ∃ rs, run L n (List.ofFn axes) m = some rs ∧
      (∀ l, (after m (eventLog rs) (counter L l).val).val = score l) ∧
      after m (eventLog rs) L.levelCell.val = selected ∧
      (∀ j, j ≠ L.levelCell.val → (∀ l, j ≠ (counter L l).val) → after m (eventLog rs) j = m j) ∧
      endState (some 0) rs = some selected ∧ rs.length = 8*n+2 ∧
      RAMBuckets.probeCount Report.probes rs = 32*n+5 := by
  dsimp only
  let c := clearReport L
  let m₁ := after m c.events
  obtain ⟨rs, hrun, hs, hlen, hcost⟩ := run_axes L n (List.ofFn axes) m m₁ _ (clear_snapshot L m) layout
  let m₂ := after m₁ (eventLog rs)
  let d := compareReport L m₂
  have stored (l : Bool) : (m₂ (counter L l).val).val = total L m n (List.ofFn axes) l := by
    have h := congrArg Fin.val (hs.stored l)
    change (m₂ (counter L l).val).val = (0 + total L m n (List.ofFn axes) l) % (2^w) at h
    rwa [Nat.zero_add, Nat.mod_eq_of_lt (fit l)] at h
  have chosen : bit L m₂ = if total L m n (List.ofFn axes) true < total L m n (List.ofFn axes) false
      then 1 else 0 := by
    change (if (m₂ (L.scoreBase+1).val).val < (m₂ L.scoreBase.val).val then _ else _) = _
    rw [← counter_true L, ← counter_false L, stored, stored]
  have hm : after m (eventLog (c :: (rs ++ [d]))) = writeMemory m₂ L.levelCell (bit L m₂) := by
    change after m (c.events ++ eventLog (rs++[d])) = _
    rw [show after m (c.events ++ eventLog (rs++[d])) = after m₁ (eventLog (rs++[d])) from List.foldl_append]
    simp only [eventLog, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      after, List.foldl_append]
    rfl
  refine ⟨c :: (rs++[d]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [run, execute_clear]
    change (runAxes L n (List.ofFn axes) m₁).bind _ = _
    rw [hrun]
    change (execute (compareMachine L).program 10 ((compareMachine L).program.start 0) m₂ []).bind _ = _
    rw [execute_compare]
    rfl
  · intro l
    rw [hm, writeMemory, ite_eq_right (Fin.val_ne_of_ne (layout.output l).symm), stored]
  · simp [hm, writeMemory, chosen]
  · intro j hj hjs
    rw [hm, writeMemory, ite_eq_right hj]
    exact hs.frame j hjs
  · change endState c.result (rs ++ [d]) = _
    rw [endState_append]
    change some (bit L m₂) = _
    rw [chosen]
  · simp [hlen]
  · change 2 + RAMBuckets.probeCount Report.probes (rs ++ [d]) = _
    rw [probes_append, hcost, List.length_ofFn]
    change 2 + (8*(4*n)+3) = _
    omega

end CompressorRecords.TermScores

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.Slots.incidentBaseEquiv_val _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem join_xor (g x t : ℕ) {y l : ℕ} (hy : y < 2^g) (hl : l < 2^g) :
    join g x y ^^^ join g t l = join g (x ^^^ t) (y ^^^ l) := by
  rw [← Nat.mod_add_div (join g x y ^^^ join g t l) (2^g)]
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, join_mod g x hy, join_mod g t hl,
    join_div g x hy, join_div g t hl, join]
  ac_rfl

/-- The color bit selected by the indexed greedy coloring, in big-endian lane order. -/
theorem bitWord_test {c : ℕ} (u : BitWord c) (j : Fin c) :
    (bitWordFinEquiv c u).val.testBit (c-1-j.val) = decide (u j = 1) := by
  induction c with
  | zero => exact j.elim0
  | succ n ih =>
    rw [bitWordFinEquiv_val, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (bitWordFinEquiv n (Fin.tail u)).isLt]
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, lt_self_iff_false, ite_false, if_false, Nat.sub_self]
      generalize u 0 = b
      decide +revert
    | succ j =>
      have h : n - (j.val+1) < n := by have := j.isLt; omega
      rw [Fin.val_succ, Nat.add_sub_cancel, ite_eq_left h, show n-(j.val+1)=n-1-j.val by omega, ih]
      rfl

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

private theorem lowNumber_add (u v : BitWord (J a) × BitWord g) :
    lowNumber (u+v) = lowNumber u ^^^ lowNumber v := by
  unfold lowNumber
  rw [join_xor _ _ _ (Fin.isLt _) (Fin.isLt _)]
  simp only [Prod.fst_add, Prod.snd_add, bitWordFinEquiv_add_val]

private theorem lowNumber_offset (u : BitWord (J a) × BitWord g) (s : BitWord (J a)) :
    lowNumber (u.1+s,u.2) = lowNumber u ^^^ ((bitWordFinEquiv (J a) s).val * 2^g) := by
  have hz : (bitWordFinEquiv g (0 : BitWord g)).val = 0 := by
    simpa using bitWordFinEquiv_add_val (0 : BitWord g) 0
  have h := lowNumber_add u (s,0)
  simpa [lowNumber, join, hz] using h

/-- Correctness for every old site, including the color and tie conventions of Appendix C. -/
theorem row_exact (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g)))
    (order : V ≃ Fin n) {color offset mate displacement : ℕ → ℕ}
    (d : Directory G order color offset mate displacement) (layout : Bool) (x : Old V a g) :
    let P := orderedDyadicPacking G order
    let e := P.assignedBundle x
    row a (colors a) (J a) g layout color offset mate displacement (oldNumber order x) =
      ⟨packedNumber order x.1, packedNumber order e.1, packedNumber order (P.siteGraph.target e).1,
       join a (packedNumber order e.1) e.2.val, decide (P.thick x), packedNumber order (P.placement layout x)⟩ := by
  let P := orderedDyadicPacking G order
  let h := bitWordFinEquiv a x.2.2
  let v := x.1.1
  let e := P.assignedBundle x
  have htag : lowNumber e.1.2 = lowNumber x.1.2 ^^^ (offset (order v).val * 2^g) := by
    rw [d.offset_at]
    exact lowNumber_offset x.1.2 (P.offset v)
  have hs := packingFields_number (G.displacement (v,h))
  have hsmod : displacement (join a (order v).val h.val) % 2^(J a+g) =
      lowNumber (P.siteShift (v,h)) := by
    have hlow : lowNumber ((packingFields a g) (G.displacement (v,h))).2.2 < 2^(J a+g) :=
      join_lt (Fin.isLt _) (Fin.isLt _)
    rw [d.shift_at, hs, join_mod _ _ hlow]
    rfl
  have hb : mate (join a (order v).val h.val) / 2^a = (order (G.base.target (v,h)).1).val := by
    rw [d.mate_at, join_div _ _ (Fin.isLt _)]
  have ht : (bitWordFinEquiv (colors a) x.2.1).val.testBit (colors a-1-color (order v).val) =
      decide (P.thick x) := by rw [d.color_at]; exact bitWord_test _ _
  have hA : packedNumber order e.1 = join (J a+g) (order v).val
      (lowNumber x.1.2 ^^^ (offset (order v).val * 2^g)) := by rw [← htag]; rfl
  have hB : packedNumber order (P.siteGraph.target e).1 =
      join (J a+g) (order (G.base.target (v,h)).1).val (lowNumber e.1.2 ^^^ lowNumber (P.siteShift (v,h))) := by
    rw [← lowNumber_add]
    rfl
  let sa := join (J a+g) (order v).val (lowNumber x.1.2 ^^^ (offset (order v).val * 2^g))
  let sb := join (J a+g) (mate (join a (order v).val h.val) / 2^a)
    ((lowNumber x.1.2 ^^^ (offset (order v).val * 2^g)) ^^^
      (displacement (join a (order v).val h.val) % 2^(J a+g)))
  have eqB : sb = packedNumber order (P.siteGraph.target e).1 := by
    dsimp only [sb]; rw [hb, hsmod, ← htag, ← hB]
  unfold row
  rw [decode_oldNumber]
  change Row.mk (packedNumber order x.1) sa sb (join a sa h.val) _
      (if _ then packedNumber order x.1 else if layout then sb else sa) =
    Row.mk _ (packedNumber order e.1) (packedNumber order (P.siteGraph.target e).1)
      (join a (packedNumber order e.1) h.val) (decide (P.thick x)) (packedNumber order (P.placement layout x))
  rw [ht, eqB, show sa = packedNumber order e.1 from hA.symm]
  by_cases hx : P.thick x <;> cases layout <;> simp [PackingData.placement, hx, e]


end CompressorRecords.Shrink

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

theorem visit_work (p : Fin 14 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 64 ∧ countProbes (events p m i) = 8 := ⟨rfl,rfl⟩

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan of the shrinking placement rows

The four input columns are looked up in the original greedy and incidence
directories. Their addresses can vary with the decoded base and arc. Every
visited old position receives four private-to-that-position output cells.
The only restriction on input placement is disjointness from the output
cells, so the scan can use directories produced by earlier passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Four consecutive output regions of capacity `N`. The old directory may
be anywhere outside the reserved output interval, on either side of it. -/
theorem Regions.packed (p : Fin 14 → Word w) {base N : ℕ}
    (fit : base + 4*N ≤ 2 ^ w) (cols : ∀ t : Fin 4, (p (t.natAdd 10)).val = base+t.val*N)
    (old : ∀ (c : Fin 4) (i : Word w), i.val < N →
      readAddr p c i < base ∨ base+4*N ≤ readAddr p c i) : Regions p N := by
  have within (t : Fin 4) (i : Word w) (hi : i.val < N) : t.val*N + i.val < 4*N := by
    have h := Nat.mul_le_mul_right N t.isLt
    rw [Nat.succ_mul] at h
    omega
  have addr (t : Fin 4) (i : Word w) (hi : i.val < N) :
      outAddr p t i = base + (t.val*N+i.val) := by
    have h := within t i hi
    rw [outAddr, Fin.val_add, cols, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨by omega, ?_, ?_⟩
  · intro t u i j hi hj
    rw [addr t i hi, addr u j hj, Nat.add_left_cancel_iff]
    constructor
    · intro h
      have he : i = j := Fin.ext ((Nat.mul_add_mod_of_lt hi (a := t.val)).symm.trans
        ((congrArg (· % N) h).trans (Nat.mul_add_mod_of_lt hj)))
      subst j
      exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h)), rfl⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  · intro c t i j hi hj
    have hold := old c i hi
    have ht := within t j hj
    rw [addr t j hj]
    omega

private theorem store_other (p : Fin 14 → Word w) (m : Memory w) (i : Word w)
    (out : Outputs (Word w)) (addr : ℕ) (h : ∀ t : Fin 4, addr ≠ outAddr p t i) :
    store p m i out addr = m addr := by
  have h₀ : addr ≠ (p 10 + i).val := h 0
  have h₁ : addr ≠ (p 11 + i).val := h 1
  have h₂ : addr ≠ (p 12 + i).val := h 2
  have h₃ : addr ≠ (p 13 + i).val := h 3
  simp only [store, writeMemory, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]

private theorem store_field {p : Fin 14 → Word w} {N : ℕ} (reg : Regions p N)
    (m : Memory w) (i : Word w) (hi : i.val < N) (out : Outputs (Word w)) (t : Fin 4) :
    store p m i out (outAddr p t i) = out.field t := by
  have eqv (u : Fin 4) : (outAddr p t i = outAddr p u i) ↔ t = u := by
    simp only [reg.unique t u i i hi hi, and_true]
  change (if outAddr p t i = outAddr p 3 i then out.target
    else if outAddr p t i = outAddr p 2 i then out.assigned
    else if outAddr p t i = outAddr p 1 i then out.thick
    else if outAddr p t i = outAddr p 0 i then out.owner else m (outAddr p t i)) = out.field t
  simp only [eqv]
  fin_cases t <;> rfl

private theorem events_same {p : Fin 14 → Word w} {m snapshot : Memory w} (i : Word w)
    (agree : ∀ c : Fin 4, m (readAddr p c i) = snapshot (readAddr p c i)) :
    events p m i = events p snapshot i := by
  let f := decode p i
  have hcols : readColumns p m f = readColumns p snapshot f :=
    Prod.ext (agree 0) (Prod.ext (agree 1) (Prod.ext (agree 2) (agree 3)))
  dsimp only [f] at hcols
  simp only [events, outputs, hcols]

private theorem after_snapshot (p : Fin 14 → Word w) (snapshot m : Memory w) (i : Word w) :
    after m (events p snapshot i) = store p m i (outputs p snapshot i) := rfl

private theorem after_succ (p : Fin 14 → Word w) (snapshot m : Memory w) (k n : ℕ) :
    after m (eventLog (scanReports p snapshot k (n+1))) =
      after (store p m (Fin.ofNat _ k) (outputs p snapshot (Fin.ofNat _ k)))
        (eventLog (scanReports p snapshot (k+1) n)) := by
  simp only [scanReports, eventLog, List.flatMap_cons, after, List.foldl_append]
  rfl

private theorem scan_native_aux {p : Fin 14 → Word w} {N : ℕ} (reg : Regions p N)
    (snapshot : Memory w) (k n : ℕ) (m : Memory w) (bound : k+n ≤ N)
    (agree : ∀ c i, i.val < N → m (readAddr p c i) = snapshot (readAddr p c i)) :
    let M := (template visit 0).instantiate w p
    runSegment M.program 65 (some (Fin.ofNat _ k)) m (List.replicate n []) =
      some (scanReports p snapshot k n) := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih =>
    let i := Fin.ofNat (2^w) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by have := reg.fits; omega)
    have hi : i.val < N := by omega
    have hn : i+1 = Fin.ofNat (2^w) (k+1) := by
      apply Fin.ext
      simp [i, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
    have he := events_same i (fun c ↦ agree c i hi)
    have hnext := ih (k+1) (store p m i (outputs p snapshot i)) (by omega)
      (fun c j hj ↦ (store_other _ _ _ _ _ (fun t ↦ reg.inputs c t j i hj hi)).trans (agree c j hj))
    dsimp only
    rw [List.replicate_succ, runSegment, visit_native p m i, he, hn]
    simp only [after_snapshot, hnext, Option.map_some, scanReports, i]

/-- The complete native segment, with no change to the four input columns. -/
theorem scan_native (p : Fin 14 → Word w) (N k n : ℕ) (m : Memory w) (reg : Regions p N)
    (bound : k+n ≤ N) :
    let M := (template visit 0).instantiate w p
    runSegment M.program 65 (some (Fin.ofNat _ k)) m (List.replicate n []) =
      some (scanReports p m k n) :=
  scan_native_aux reg m k n m bound (fun _ _ _ ↦ rfl)

private theorem scan_preserve {p : Fin 14 → Word w} {N : ℕ} (reg : Regions p N)
    (snapshot m : Memory w) (k n addr : ℕ) (bound : k+n ≤ N)
    (outside : ∀ (t : Fin 4) (i : Word w), k ≤ i.val → i.val < k+n → addr ≠ outAddr p t i) :
    after m (eventLog (scanReports p snapshot k n)) addr = m addr := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih =>
    let i := Fin.ofNat (2^w) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by have := reg.fits; omega)
    rw [after_succ, ih _ (k+1) (by omega) (fun t j hj hlt ↦ outside t j (by omega) (by omega))]
    exact store_other _ _ _ _ _ (fun t ↦ outside t i (by omega) (by omega))

private theorem scan_field {p : Fin 14 → Word w} {N : ℕ} (reg : Regions p N)
    (snapshot m : Memory w) (k n : ℕ) (bound : k+n ≤ N)
    (t : Fin 4) (i : Word w) (hi : k ≤ i.val) (hi' : i.val < k+n) :
    after m (eventLog (scanReports p snapshot k n)) (outAddr p t i) = (outputs p snapshot i).field t := by
  induction n generalizing k m with
  | zero => omega
  | succ n ih =>
    rw [after_succ]
    rcases eq_or_lt_of_le hi with he | he
    · have hv : Fin.ofNat (2^w) k = i := Fin.ext (by simp [he])
      rw [hv]
      rw [scan_preserve reg snapshot _ _ _ _ (by omega)]
      · exact store_field reg _ i (by omega) _ t
      · intro u j hj hlt h
        have hij := ((reg.unique t u i j (by omega) (by omega)).mp h).2
        subst j
        omega
    · exact ih _ _ (by omega) (by omega) (by omega)

private theorem scan_accounting (p : Fin 14 → Word w) (m : Memory w) (k n : ℕ) :
    let rs := scanReports p m k n
    endState (some (Fin.ofNat _ k)) rs = some (Fin.ofNat _ (k+n)) ∧ rs.length = n ∧
      (∀ r ∈ rs, r.events.length = 64 ∧ countProbes r.events = 8) ∧
      RAMBuckets.cost (fun r : Report w ↦ countProbes r.events) rs = 9*n := by
  induction n generalizing k with
  | zero => exact ⟨rfl, rfl, by simp [scanReports], rfl⟩
  | succ n ih =>
    obtain ⟨hend,hlen,hwork,hcost⟩ := ih (k+1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [scanReports, endState, hend]
      congr 2
      omega
    · simp only [scanReports, List.length_cons, hlen]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact visit_work p m _
      · exact hwork r h
    · rw [scanReports, RAMBuckets.cost, (visit_work p m _).2, hcost, Nat.mul_succ]
      omega

/-- Execute the whole interval from its initial memory. Every one of the
four output columns agrees with the graph placement computed from the four
original input values. -/
theorem scan_run (p : Fin 14 → Word w) (N k n : ℕ) (m : Memory w) (regions : Regions p N)
    (bound : k+n ≤ N) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 65 (some (Fin.ofNat _ k)) m (List.replicate n []) = some rs ∧
      ScanResult p N k n m rs := by
  obtain ⟨he,hl,hw,hc⟩ := scan_accounting p m k n
  refine ⟨scanReports p m k n, scan_native p N k n m regions bound, he, hl, hw, hc,
    scan_field regions m m k n bound, fun addr ↦ scan_preserve regions m m k n addr bound, ?_⟩
  intro c i hi
  apply scan_preserve regions m m k n _ bound
  exact fun t j _ hlt ↦ regions.inputs c t i j hi (hlt.trans_le bound)

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem word_val {n : ℕ} (h : n < 2^w) : (word w n).val = n := Nat.mod_eq_of_lt h

private theorem word_of_val (z : Word w) : word w z.val = z := Fin.ext (word_val z.isLt)

private theorem word_add (x y : ℕ) : word w x + word w y = word w (x+y) := by
  apply Fin.ext; exact (Nat.add_mod ..).symm

private theorem word_mul (x y : ℕ) : word w x * word w y = word w (x*y) := by
  apply Fin.ext; exact (Nat.mul_mod ..).symm

private theorem word_sub_val (x y : Word w) (h : y.val ≤ x.val) : (x-y).val = x.val-y.val := by
  rw [Fin.val_sub, show 2^w-y.val+x.val = x.val-y.val+2^w by have := y.isLt; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem bit_value (z k : ℕ) : z / 2^k % 2 = (z.testBit k).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (z / 2^k) with h | h <;> simp [h]

private theorem shiftBit_val (z last col : Word w) (hc : col.val ≤ last.val)
    (hw : last.val < w) (hw2 : 2 < 2^w) :
    (mod (BinaryOp.shiftRight.eval z (last-col)) 2).val =
      (z.val.testBit (last.val-col.val)).toNat := by
  have hk := word_sub_val last col hc
  have fit : (last-col).val < w := by omega
  have h2 : (2 : Word w).val = 2 := Nat.mod_eq_of_lt hw2
  have hz : z.val >>> (last.val-col.val) < 2^w := by
    rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self ..).trans_lt z.isLt
  rw [mod_val, BinaryOp.eval, ite_eq_left fit, hk, Fin.val_ofNat, Nat.mod_eq_of_lt hz, h2,
    Nat.shiftRight_eq_div_pow, bit_value]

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

private theorem select_bit (z : Word w) (b : Bool) (hz : z.val = b.toNat) (x y : Word w) :
    select z x y = if b then y else x := by
  cases b with
  | false => have e : z = 0 := Fin.ext hz; simp [e]
  | true =>
    have e : z = 1 := by
      apply Fin.ext
      have h : 1 < 2^w := by have := z.isLt; simp at hz; omega
      exact hz.trans (Nat.mod_eq_of_lt h).symm
    simp [e]

set_option maxHeartbeats 850000 in
/-- Numeric correctness for one native position. Output addresses remain words, so
only values used inside bit-field operations require a fit bound. -/
theorem outputs_row {p : Fin 14 → Word w} {a c j g : ℕ} {layout : Bool}
    (hp : Params p a c j g layout) (m : Memory w) (i : Word w)
    (hc : column p m 6 (Shrink.decode a c (j+g) i.val).base ≤ c-1)
    (hj : column p m 7 (Shrink.decode a c (j+g) i.val).base < 2^j) :
    let r := Shrink.row a c j g layout (column p m 6) (column p m 7) (column p m 8) (column p m 9) i.val
    outputs p m i = ⟨word w r.owner, word w r.thick.toNat, word w r.assigned, word w r.target⟩ := by
  let f := Shrink.decode a c (j+g) i.val
  let e := f.base*2^a+f.slot
  let co := m (p 6 + word w f.base).val
  let off := m (p 7 + word w f.base).val
  let mate := m (p 8 + word w e).val
  let shift := m (p 9 + word w e).val
  let t := f.mask.testBit (c-1-co.val)
  let lo := f.low ^^^ (off.val*2^g)
  let chunk := p 1*p 0
  let A := Shrink.join (j+g) f.base lo
  let B := Shrink.join (j+g) (mate.val / 2^a) (lo ^^^ (shift.val % 2^(j+g)))
  let pack := Shrink.join (j+g) f.base f.low
  have hdeg : p 2 = word w (2^a) := by rw [← hp.degree, word_of_val]
  have hchunk : chunk = word w (2^(j+g)) := by rw [← chunk_val hp, word_of_val]
  have hr : p 0 = word w (2^g) := by rw [← hp.lane, word_of_val]
  have he : baseArc p ⟨word w f.base,word w f.mask,word w f.slot,word w f.low⟩ = word w e := by
    simp only [baseArc,hdeg,word_mul,word_add,e]
  have hm : f.mask < 2^w := by
    dsimp [f,Shrink.decode]
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (hp.mask ▸ (p 3).isLt)
  have hl : f.low < 2^w := by
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans hp.low_fit
  have hoff : off.val * 2^g < 2^w := by
    exact (Nat.mul_lt_mul_of_pos_right hj (Nat.two_pow_pos _)).trans (by simpa [pow_add] using hp.low_fit)
  have hbit : (mod (BinaryOp.shiftRight.eval (word w f.mask) (p 4-co)) 2).val = t.toNat := by
    rw [shiftBit_val _ _ _ (hp.last ▸ hc) (hp.last ▸ hp.color_fit) hp.two_fit, word_val hm, hp.last]
  have hlow : xor (word w f.low) (off*p 0) = word w lo := by
    rw [← word_of_val off, hr, word_mul]
    change word w ((word w f.low).val ^^^ (word w (off.val*2^g)).val) = _
    rw [word_val hl, word_val hoff]
  have hlowfit : lo < 2^w := Nat.xor_lt_two_pow hl hoff
  have hB : div mate (p 2) * chunk + xor (word w lo) (mod shift chunk) = word w B := by
    have hdiv : div mate (p 2) = word w (mate.val/2^a) := by simp [div, BinaryOp.eval,hp.degree,word]
    have hx : xor (word w lo) (mod shift chunk) = word w (lo ^^^ (shift.val % 2^(j+g))) := by
      change word w ((word w lo).val ^^^ (mod shift chunk).val) = _
      rw [word_val hlowfit, mod_val, show chunk.val = _ from chunk_val hp]
    rw [hdiv, hx, hchunk, word_mul, word_add]; rfl
  have hA : word w f.base * chunk + word w lo = word w A := by rw [hchunk, word_mul, word_add]; rfl
  have hpack : word w f.base * chunk + word w f.low = word w pack := by rw [hchunk, word_mul, word_add]; rfl
  let fw : Fields w := ⟨word w f.base,word w f.mask,word w f.slot,word w f.low⟩
  have hdc : decode p i = fw := decode_exact hp i
  have hcs : readColumns p m fw = (co,off,mate,shift) := by
    dsimp only [readColumns,fw]
    rw [he]
  unfold outputs
  rw [hdc]
  dsimp only
  rw [hcs]
  change Outputs.mk (select _ (select _ (word w f.base*chunk+xor (word w f.low) (off*p 0))
    (div mate (p 2)*chunk+xor (xor (word w f.low) (off*p 0)) (mod shift chunk)))
    (word w f.base*chunk+word w f.low)) _ _ _ = _
  dsimp only [fw]
  rw [hlow, hA, hB, hpack, select_bit _ t hbit, hp.choose]
  rw [show word w A * p 2 + word w f.slot = word w (A*2^a+f.slot) by rw [hdeg, word_mul, word_add]]
  have ht : mod (BinaryOp.shiftRight.eval (word w f.mask) (p 4-co)) 2 = word w t.toNat := by
    rw [← hbit, word_of_val]
  rw [ht]
  change Outputs.mk (if t then word w pack else select (if layout then 1 else 0) (word w A) (word w B))
      (word w t.toNat) (word w (A*2^a+f.slot)) (word w B) =
    Outputs.mk (word w (if t then pack else if layout then B else A))
      (word w t.toNat) (word w (A*2^a+f.slot)) (word w B)
  cases layout <;> cases t <;> simp

/-- Word values written by the opcode table on a genuine old position, in the
numbering used by the next level's site and incidence directories. -/
theorem outputs_exact {V : Type} {a g n : ℕ} (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g)))
    (order : V ≃ Fin n) (p : Fin 14 → Word w) (m : Memory w) (layout : Bool)
    (hp : Params p a (Shrink.colors a) (Shrink.J a) g layout)
    (d : Shrink.Directory G order (column p m 6) (column p m 7) (column p m 8) (column p m 9))
    (hOld : n * 2^(packingLaneBits a g) ≤ 2^w)
    (hSlots : n * (2^(Shrink.J a) * 2^g) * 2^a ≤ 2^w) (x : Shrink.Old V a g) :
    let P := orderedDyadicPacking G order
    let i := word w (Shrink.oldNumber order x)
    let out := outputs p m i
    (out.owner.val, out.thick.val, out.assigned.val, out.target.val) =
      (Shrink.packedNumber order (P.placement layout x), (decide (P.thick x)).toNat,
       Shrink.join a (Shrink.packedNumber order (P.assignedBundle x).1) (P.assignedBundle x).2.val,
       Shrink.packedNumber order (P.siteGraph.target (P.assignedBundle x)).1) := by
  let P := orderedDyadicPacking G order
  let i := word w (Shrink.oldNumber order x)
  have hi : i.val = Shrink.oldNumber order x := by
    apply word_val
    rw [← Shrink.oldIndex_val]
    exact (Fin.isLt _).trans_le hOld
  have hd := Shrink.decode_oldNumber order x
  have hco : column p m 6 (Shrink.decode a (Shrink.colors a) (Shrink.J a+g) i.val).base ≤ Shrink.colors a-1 := by
    rw [hi, hd, d.color_at]
    exact Nat.le_sub_one_of_lt (P.color x.1.1).isLt
  have hj : column p m 7 (Shrink.decode a (Shrink.colors a) (Shrink.J a+g) i.val).base < 2^(Shrink.J a) := by
    rw [hi,hd,d.offset_at]; exact Fin.isLt _
  have he := outputs_row hp m i hco hj
  dsimp only at he ⊢
  rw [hi, Shrink.row_exact G order d] at he
  change ((outputs p m i).owner.val, (outputs p m i).thick.val, (outputs p m i).assigned.val,
    (outputs p m i).target.val) = _
  rw [he]
  have hsite (v : Shrink.Packed V a g) :
      Shrink.packedNumber order v < n * (2^(Shrink.J a) * 2^g) := by
    rw [← Shrink.packedIndex_val]; exact Fin.isLt _
  have hsiteWord (v : Shrink.Packed V a g) : Shrink.packedNumber order v < 2^w :=
    (hsite v).trans_le ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans hSlots)
  have hefit : Shrink.join a (Shrink.packedNumber order (P.assignedBundle x).1) (P.assignedBundle x).2.val < 2^w := by
    unfold Shrink.join
    calc
      _ < Shrink.packedNumber order (P.assignedBundle x).1 * 2^a + 2^a := by
        exact Nat.add_lt_add_left (Fin.isLt _) _
      _ = (Shrink.packedNumber order (P.assignedBundle x).1+1)*2^a := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (hsite (P.assignedBundle x).1)).trans hSlots
  have boundBit (b : Bool) : b.toNat < 2 := by cases b <;> decide
  have htfit := (boundBit (decide (P.thick x))).trans hp.two_fit
  change ((word w (Shrink.packedNumber order (P.placement layout x))).val,
    (word w (decide (P.thick x)).toNat).val,
    (word w (Shrink.join a (Shrink.packedNumber order (P.assignedBundle x).1) (P.assignedBundle x).2.val)).val,
    (word w (Shrink.packedNumber order (P.siteGraph.target (P.assignedBundle x)).1)).val) = _
  rw [word_val (hsiteWord _), word_val htfit, word_val hefit, word_val (hsiteWord _)]

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placement columns on the typed shrinking graph

The four output columns of the native old-position scan encode the owner, the
thickness bit, the assigned outgoing bundle and the bundle's target. The
indexed old positions include the tag, mask, slot label and residual lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM Compression PrimedStackRAM

variable {V : Type} {w a g n : ℕ}
variable (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin n)

theorem ScanResult.placementColumns (p : Fin 14 → Word w) (layout : Bool) (m : Memory w)
    (hp : Params p a (Shrink.colors a) (Shrink.J a) g layout)
    (d : Shrink.Directory G order (column p m 6) (column p m 7) (column p m 8) (column p m 9))
    (hOld : PositionCount n a g ≤ 2^w)
    (hSlots : n*(2^(Shrink.J a)*2^g)*2^a ≤ 2^w) {rs : List (Report w)}
    (h : ScanResult p (PositionCount n a g) 0 (PositionCount n a g) m rs) :
    PlacementColumns G order p layout (after m (eventLog rs)) := by
  constructor
  intro x P i
  have hx : Shrink.oldNumber order x < PositionCount n a g := by
    rw [← Shrink.oldIndex_val]; exact Fin.isLt _
  have hi : i.val < 0 + PositionCount n a g := by
    change (Shrink.oldNumber order x) % (2^w) < _
    rw [Nat.mod_eq_of_lt (hx.trans_le hOld), Nat.zero_add]
    exact hx
  rw [h.readback 0 i (Nat.zero_le _) hi, h.readback 1 i (Nat.zero_le _) hi,
    h.readback 2 i (Nat.zero_le _) hi, h.readback 3 i (Nat.zero_le _) hi]
  exact outputs_exact G order p m layout hp d hOld hSlots x

/-- The shrinking scan on the entire old graph fills the typed placement arrays. -/
theorem placement_run (p : Fin 14 → Word w) (layout : Bool) (m : Memory w)
    (hp : Params p a (Shrink.colors a) (Shrink.J a) g layout)
    (d : Shrink.Directory G order (column p m 6) (column p m 7) (column p m 8) (column p m 9))
    (regions : Regions p (PositionCount n a g))
    (hSlots : n*(2^(Shrink.J a)*2^g)*2^a ≤ 2^w) :
    let N := PositionCount n a g
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 65 (some (word w 0)) m (List.replicate N []) = some rs ∧
      ScanResult p N 0 N m rs ∧ PlacementColumns G order p layout (after m (eventLog rs)) := by
  intro N M
  obtain ⟨rs,he,h⟩ := scan_run p N 0 N m regions (by omega)
  exact ⟨rs,he,h,h.placementColumns G order p layout m hp d regions.fits hSlots⟩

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
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem collectUpdate_frame {pub : Fin 6 → Word w} (regions : RowRegions pub)
    (mem : Memory w) (i : Word w) (ho : ownerAt pub mem i < pub 2)
    (hcap : mem (countAt pub (ownerAt pub mem i)).val < pub 4) (addr : ℕ)
    (outside : OutsidePreimageWrites pub addr) : collectUpdate pub mem i addr = mem addr := by
  let owner := ownerAt pub mem i
  let length := mem (countAt pub owner).val
  change owner.val < (pub 2).val at ho
  change length.val < (pub 4).val at hcap
  have hc := regions.countsBeforeRows
  have hf := regions.rowsFit
  have hb := (pub 5).isLt
  have hcval : (countAt pub owner).val = (pub 3).val + owner.val := by
    rw [countAt, Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  have hmul := Nat.mul_le_mul_right (pub 4).val (Nat.succ_le_of_lt ho)
  rw [Nat.succ_mul] at hmul
  have hrval : (rowAt pub owner + length).val = (pub 5).val + owner.val * (pub 4).val + length.val := by
    rw [Fin.val_add, rowAt, Fin.val_add, Fin.val_mul, Nat.add_mod_mod,
      Nat.mod_eq_of_lt (show (pub 5).val + owner.val * (pub 4).val < 2^w by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hcount, hrow⟩ := outside
  have ha : addr ≠ (countAt pub owner).val := by rw [hcval]; omega
  have hd : addr ≠ (rowAt pub owner + length).val := by rw [hrval]; omega
  change writeMemory (writeMemory mem (rowAt pub owner + length) i) (countAt pub owner) (length+1) addr = _
  simp only [writeMemory, ite_eq_right ha, ite_eq_right hd]

/-- Any successful native scan retains its exact end cursor and preserves each
address outside the two writable intervals. This applies directly to the reports
produced by `collectPreimages_run`. -/
theorem collectPreimages_cursor_frame {pub : Fin 6 → Word w} (regions : RowRegions pub)
    {mem : Memory w} {k steps : ℕ} {rs : List (Report w)}
    (hrun : runSegment ((template collectPreimage 3).instantiate w pub).program 23
      (some (Fin.ofNat (2^w) k)) mem (List.replicate steps []) = some rs) :
    endState (some (Fin.ofNat (2^w) k)) rs = some (Fin.ofNat (2^w) (k+steps)) ∧
      ∀ addr, OutsidePreimageWrites pub addr → after mem (eventLog rs) addr = mem addr := by
  induction steps generalizing k mem rs with
  | zero =>
    change some [] = some rs at hrun
    cases hrun
    exact ⟨rfl, fun _ _ => rfl⟩
  | succ steps ih =>
    let i := Fin.ofNat (2^w) k
    let owner := ownerAt pub mem i
    let valid := i < pub 0 ∧ owner < pub 2 ∧ mem (countAt pub owner).val < pub 4
    rw [List.replicate_succ, runSegment] at hrun
    by_cases h : valid
    · obtain ⟨hi, ho, hcap⟩ := h
      rw [collectPreimage_native pub mem i hi ho hcap] at hrun
      have hnext : i + 1 = Fin.ofNat (2^w) (k+1) := by
        apply Fin.ext
        simp [i, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
      simp only [after_collectEvents, hnext, Option.map_eq_some_iff] at hrun
      obtain ⟨tail, htail, rfl⟩ := hrun
      obtain ⟨hs, hf⟩ := ih htail
      refine ⟨?_, ?_⟩
      · change endState (some (Fin.ofNat (2^w) (k+1))) tail = _
        rw [hs, show k+1+steps = k+(steps+1) by omega]
      · intro addr ha
        change ((collectEvents pub mem i ++ eventLog tail).foldl update mem) addr = _
        rw [List.foldl_append]
        exact (hf addr ha).trans (collectUpdate_frame regions mem i ho hcap addr ha)
    · rw [collectPreimage_reject pub mem i h] at hrun
      cases hrun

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

theorem visit_work (p : Fin 11 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 64 ∧ countProbes (events p m i) = 10 := ⟨rfl,rfl⟩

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
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- All four values of the selected demand role record. The CD flag is defined
on every old arc; the other three outputs agree with A, B, D on every actual motif. -/
theorem roles_exact (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w)
    {p : Fin 11 → Word w} {shr : Fin 14 → Word w} {m : Memory w} {layout : Bool}
    (h : Inputs p shr T) (inc : T.ActualColumns X m)
    (place : ShrinkRAM.PlacementColumns X.slots X.baseIndex shr layout m) (hd : (p 0).val = 2^a)
    (fit : Fintype.card X.Base * 2^(packingLaneBits a g) * 2^a ≤ 2^w)
    (e : BundleKeys.OldArc X.Base a g) {i : Word w} (hi : i.val = (BundleKeys.oldArcOrder X.baseIndex e).val) :
    let P := X.packingData
    let z := roles p m i
    z.cd = (if Slots.isCD P e then 1 else 0) ∧
      ∀ hm : Slots.isCD P e, z.A = (packedNumber X.baseIndex (P.roleA ⟨e,hm⟩) : Word w) ∧
        z.B = (packedNumber X.baseIndex (P.roleB ⟨e,hm⟩) : Word w) ∧
        z.D = (packedNumber X.baseIndex (P.roleD layout ⟨e,hm⟩) : Word w) := by
  let P := X.packingData
  let s := sourcePosition e
  let t := sourcePosition (P.actual e)
  let code (x : Old X.Base a g) := ShrinkRAM.word w (oldNumber X.baseIndex x)
  obtain ⟨hs,ht⟩ := site_inputs X T inc hd h.incidence fit e hi
  have reads (x : Old X.Base a g) :
      m (p 6+code x).val = ((decide (P.thick x)).toNat : Word w) ∧
      ShrinkRAM.div (m (p 8+code x).val) (p 0) = (packedNumber X.baseIndex (P.assignedBundle x).1 : Word w) ∧
      m (p 9+code x).val = (packedNumber X.baseIndex (P.siteGraph.target (P.assignedBundle x)).1 : Word w) ∧
      m (p 7+code x).val = (packedNumber X.baseIndex (P.placement layout x) : Word w) := by
    have ⟨ho,hth,ha,hb⟩ := Prod.mk.inj (place.atSite x) |>.imp_right Prod.mk.inj |>.imp_right (And.imp_right Prod.mk.inj)
    change (m (shr 10+code x).val).val = _ at ho
    change (m (shr 11+code x).val).val = _ at hth
    change (m (shr 12+code x).val).val = _ at ha
    change (m (shr 13+code x).val).val = _ at hb
    rw [h.thick,h.owner,h.assigned,h.target]
    refine ⟨of_val hth, ?_, of_val hb, of_val ho⟩
    apply of_val
    rw [div_val, ha, hd, Shrink.join, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (P.assignedBundle x).2.isLt, Nat.add_zero]
  let cPos := if P.thick s then t else s
  let dPos := if P.thick s then s else t
  have ends : endpoints p m i = (code cPos, code dPos) := by
    unfold endpoints
    rw [hs,ht]
    change (code s + m (p 6+code s).val*(code t-code s),code t-m (p 6+code s).val*(code t-code s)) = _
    rw [(reads s).1]
    by_cases hts : P.thick s <;> simp [hts,cPos,dPos]
  dsimp only
  constructor
  · change 1 - m (p 6+BundleRAM.sourceSite p i).val*m (p 6+BundleRAM.targetSite p m i).val =
      if ¬(P.thick s ∧ P.thick t) then 1 else 0
    rw [hs,ht,(reads s).1,(reads t).1]
    by_cases h₁ : P.thick s <;> by_cases h₂ : P.thick t <;> simp [h₁,h₂]
  · intro hm
    change ShrinkRAM.div (m (p 8+(endpoints p m i).1).val) (p 0) = _ ∧
      m (p 9+(endpoints p m i).1).val = _ ∧ m (p 7+(endpoints p m i).2).val = _
    rw [ends]
    exact ⟨(reads cPos).2.1,(reads cPos).2.2.1,(reads dPos).2.2.2⟩

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- Sequential native execution with four exact output columns, all unrelated cells
framed, and ten probes per directed old port. -/
theorem scan_run {p : Fin 11 → Word w} {old m : Memory w} {N k n : ℕ}
    (reg : Regions p old N) (h : Written p old m k) (bound : k+n ≤ N) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 65 (some (ShrinkRAM.word w k)) m (List.replicate n []) = some rs ∧
      Written p old (after m (eventLog rs)) (k+n) ∧ rs.length = n ∧
      (∀ r ∈ rs, r.events.length = 64 ∧ countProbes r.events = 10) ∧
      RAMBuckets.cost Report.probes rs = 11*n := by
  let M := (template visit 0).instantiate w p
  induction n generalizing k m with
  | zero => exact ⟨[],rfl,h,rfl,by simp,rfl⟩
  | succ n ih =>
    let i := ShrinkRAM.word w k
    have hi : i.val=k := Nat.mod_eq_of_lt (by have := reg.fits; omega)
    have hr : Written p old (store p m i) (k+1) := hi ▸ Written.step reg (hi ▸ (by omega)) (hi ▸ h)
    obtain ⟨rs, he, hw, hl, hc, hcost⟩ := ih hr (by omega)
    let rep : Report w := ⟨events p m i, some (i+1)⟩
    have hnext : i+1 = ShrinkRAM.word w (k+1) := by
      change (k : Word w) + 1 = ((k+1 : ℕ) : Word w)
      simp
    have hmem : after m (eventLog (rep :: rs)) = after (store p m i) (eventLog rs) := by
      change after m (events p m i ++ eventLog rs) = _
      rw [show after m (events p m i ++ eventLog rs) = after (after m (events p m i)) (eventLog rs) from List.foldl_append,
        visit_after]
    refine ⟨rep :: rs, ?_, ?_, by simp [hl], ?_, ?_⟩
    · change runSegment M.program 65 (some i) m (List.replicate (n+1) []) = _
      rw [List.replicate_succ, runSegment, visit_native p m i]
      simp only [M,rep,visit_after,hnext,he,Option.map_some]
    · rw [hmem]; simpa [Nat.add_assoc,Nat.add_comm 1 n] using hw
    · intro r hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact visit_work p m i
      · exact hc r hx
    · change 1+countProbes (events p m i)+RAMBuckets.cost Report.probes rs = _
      rw [(visit_work p m i).2,hcost]; omega

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem run_roles (T : IncidenceDirectory w) {p : Fin 11 → Word w} {shr : Fin 14 → Word w}
    {m : Memory w} {layout : Bool} {B : ℕ} (hp : BundleRAM.Params p a (Shrink.colors a) (Shrink.J a) g B)
    (h : Inputs p shr T) (inc : T.ActualColumns X m) (place : ShrinkRAM.PlacementColumns X.slots X.baseIndex shr layout m)
    (room : (p 10).val+4*absoluteCount X ≤ 2^w)
    (outside : ∀ (i : Word w) (c : Fin 6), i.val<oldCount X →
      inputAddr p m i c < (p 10).val ∨ (p 10).val+4*absoluteCount X ≤ inputAddr p m i c) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 65 (some 0) m (List.replicate (oldCount X) []) = some rs ∧
      RoleColumns X layout (p 10).val (after m (eventLog rs)) ∧
      (∀ x, x<(p 10).val ∨ (p 10).val+4*absoluteCount X ≤ x → after m (eventLog rs) x = m x) ∧
      rs.length = oldCount X ∧ (∀ r ∈ rs, r.events.length=64 ∧ countProbes r.events=10) ∧
      RAMBuckets.cost Report.probes rs = 11*oldCount X := by
  let E := BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
  let old (e : BundleKeys.OldArc X.Base a g) : Word w := ShrinkRAM.word w (E e).val
  let reg := regions X hp m room outside
  have hval (e : BundleKeys.OldArc X.Base a g) : (old e).val = (E e).val := Nat.mod_eq_of_lt ((E e).isLt.trans_le reg.fits)
  obtain ⟨rs,hr,hout,hl,hwork,hcost⟩ := scan_run (k := 0) (n := oldCount X) reg (Written.start p m) (by simp)
  let mem := after m (eventLog rs)
  have out (e : BundleKeys.OldArc X.Base a g) (t : Fin 4) :
      mem ((p 10).val+4*(absoluteIndex X e).val+t.val) = (roles p m (old e)).field t := by
    rw [← fieldAddr_exact X hp room e (hval e) t]
    apply hout.row
    rw [hval,Nat.zero_add]; exact (E e).isLt
  have sem (e : BundleKeys.OldArc X.Base a g) := roles_exact X T h inc place hp.degree reg.fits e (hval e)
  refine ⟨rs,hr,⟨?_,?_⟩,?_,hl,hwork,hcost⟩
  · intro e
    have hd := (sem e).1
    have ho := out e 3
    change mem ((p 10).val+4*(absoluteIndex X e).val+3) = (roles p m (old e)).cd at ho
    change (mem _).val = _
    rw [ho, hd]
    have h₀ : (absoluteIndex X e).val < absoluteCount X := (absoluteIndex X e).isLt
    have h1 : (1 : Word w).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega : 1 < 2^w)
    split <;> first | exact h1 | rfl
  · intro e r
    let v := X.packingData.survivingRole layout r e
    have hv : Shrink.packedNumber X.baseIndex v < 2^w := by
      have hsite := (Shrink.packedIndex X.baseIndex v).isLt
      rw [Shrink.packedIndex_val] at hsite
      have hcard : Fintype.card X.Base*(2^(Shrink.J a)*2^g) ≤ oldCount X := by
        rw [← pow_add]
        apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (show Shrink.J a+g ≤ packingLaneBits a g by unfold Shrink.J packingLaneBits; omega))).trans
        exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      exact hsite.trans_le (hcard.trans reg.fits)
    have hslot : (SlotSchedule.siteIndex X.baseIndex (bitWordFinEquiv (Shrink.J a)) (bitWordFinEquiv g) v).val =
      Shrink.packedNumber X.baseIndex v := Shrink.packedIndex_val X.baseIndex v
    rw [hslot]
    have H := (sem e.val).2 e.prop
    have hrole : mem ((p 10).val+4*(absoluteIndex X e.val).val+SlotOwners.roleOffset r) =
        (Shrink.packedNumber X.baseIndex v : Word w) := by
      cases r with
      | a => exact (out e.val 0).trans H.1
      | b => exact (out e.val 1).trans H.2.1
      | d => exact (out e.val 2).trans H.2.2
    change (mem _).val = _
    rw [hrole]; exact Nat.mod_eq_of_lt hv
  · intro x hx
    apply hout.frame
    intro i t hi
    let e := E.symm ⟨i.val,by simpa only [Nat.zero_add] using hi⟩
    have hidx : i.val=(E e).val := by simp [e]
    rw [fieldAddr_exact X hp room _ hidx]
    have h₀ : (absoluteIndex X e).val < absoluteCount X := (absoluteIndex X e).isLt
    have := t.isLt
    omega

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedScore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layout scores from the selected term records

For each motif the row stores its common repetition count and the payload
width of each of its eight supply coordinates. Adding selector bits recovers
the widths entering the two competing layout energies. Reindexing the sum by
the physical motif scan order proves that a strict comparison of the two
integer totals selects exactly the compressor's common layout.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedScore

open Compression ShrinkMotif ShrinkEnergy MotifConversion BurstRAM PairSimulation.LocalHistory
open scoped Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

theorem supplyCoordinate (l : Bool) (t : Fin 4) : supplyOrder.entries (coordinate l t) = (l,t) := by
  change (finTwoEquiv.prodCongr (Equiv.refl _)) (finProdFinEquiv.symm (finProdFinEquiv (finTwoEquiv.symm l,t))) = _
  simp

theorem widthAt_eq (s : Selection B X) (base : Fin (motifOrder X).length → Word w) (mem : Memory w)
    (h : Stored B X s base mem) (i : Fin (motifOrder X).length) (l : Bool) (t : Fin 4) :
    widthAt B X base mem i l t =
      X.packingData.termWidths B.shrink X.shrinkNumber X.packingWidth s ((motifOrder X).entries i) l t := by
  obtain ⟨_,hu,hv⟩ := h i
  rw [widthAt, hu, hv (coordinate l t)]
  rw [supplyCoordinate]
  rfl

theorem score_eq (s : Selection B X) (base : Fin (motifOrder X).length → Word w) (mem : Memory w)
    (h : Stored B X s base mem) (l : Bool) :
    score B X base mem l = layoutScore relativeMass
      (X.packingData.termWidths B.shrink X.shrinkNumber X.packingWidth s) l := by
  unfold score layoutScore MotifAdmission.energy
  rw [Finset.sum_comm]
  apply Fintype.sum_equiv (motifOrder X).entries
  intro i
  simp only [widthAt_eq B X s base mem h]

/-- The bit written on a strict improvement is the actual term-dependent shrinking layout. -/
theorem chosenLayout_eq (s : Selection B X) (base : Fin (motifOrder X).length → Word w) (mem : Memory w)
    (h : Stored B X s base mem) :
    decide (score B X base mem true < score B X base mem false) =
      X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth s := by
  rw [score_eq B X s base mem h, score_eq B X s base mem h]
  apply selectLayout_eq relativeMass relativeMass_pos
  unfold equalArcMass
  exact div_pos one_pos (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := Position X.Base (BitWord a) (BitWord (packingTagBits (2^a))) (BitWord g) (2*2^a+1))))
    (Nat.cast_pos.mpr (Nat.two_pow_pos a)))

end CompressorRecords.SelectedScore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedScoreRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Slots.incidentBaseEquiv_val _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native selection of the actual shrinking layout

The two accumulators and the level's chosen-layout cell lie in the allocated
workspace. Each of eight coordinate passes visits the selected term rows in
motif order and reads the payload and repetition words directly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedScore

open Compression BurstRAM PairSimulation.LocalHistory ShrinkMotif TermScores
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

theorem axes_side (j : Fin 2 × Fin 4) :
    (axes (w := w) (finProdFinEquiv j)).side = finTwoEquiv j.1 := by
  change ((finTwoEquiv.prodCongr (Equiv.refl _)) (finProdFinEquiv.symm (finProdFinEquiv j))).1 = _
  rw [Equiv.symm_apply_apply]; rfl

theorem total_score (L : Tables w) (m : Memory w)
    (hstride : 10 ≤ L.termStride.val)
    (hterm : L.termBase.val + (motifOrder X).length * L.termStride.val ≤ 2^w)
    (hc : 8 ≤ 2^w) (hw : ∀ t, MotifAdmission.weight relativeMass t < 2^w)
    (hs : L.selectorBits.val = B.shrink.selectorBits) (l : Bool) :
    total L m (motifOrder X).length (List.ofFn axes) l = score B X (headAt X L) m l := by
  rw [total_fin_axes L m _ axes axes_side]
  unfold score
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  let j := coordinate l t
  have hcoord : (axes (w := w) j).coordinate.val = j.val := Nat.mod_eq_of_lt (j.isLt.trans_le hc)
  have weight : (axes (w := w) j).weight.val = MotifAdmission.weight relativeMass t := by
    change (TermScores.word (w := w) (MotifAdmission.weight relativeMass (supplyOrder.entries j).2)).val = _
    rw [show supplyOrder.entries j = (l,t) from supplyCoordinate l t]
    exact Nat.mod_eq_of_lt (hw t)
  have room : L.termBase.val+i.val*L.termStride.val+2+j.val < 2^w := by
    have h := Nat.mul_le_mul_right L.termStride.val i.isLt
    rw [Nat.succ_mul] at h
    have := j.isLt
    omega
  have hr := repetitions_val L (i := i.val) (by omega)
  have hv := payload_val L (axes (w := w) j) (i := i.val) (hcoord ▸ room)
  have hb := rowBase_val L (i := i.val) (by omega)
  change (axes j).weight.val * supplyWidth L (axes j) m i.val ^ 2 = _
  rw [weight,supplyWidth,hr,hv,hcoord,hs]
  change _ = _ * ((m ((rowBase L (TermScores.word i.val)).val+2+j.val)).val +
    (m ((rowBase L (TermScores.word i.val)).val+1)).val * B.shrink.selectorBits)^2
  rw [hb]

/-- Run all eight native scans on the true selected term records. Read the chosen
layout in the resulting memory, with exact call/probe charges and the frame. -/
theorem run_selected (L : Tables w) (m : Memory w) (s : Selection B X)
    (stored : Stored B X s (headAt X L) m)
    (hstride : 10 ≤ L.termStride.val)
    (hterm : L.termBase.val + (motifOrder X).length * L.termStride.val ≤ 2^w)
    (hc : 8 ≤ 2^w) (hw : ∀ t, MotifAdmission.weight relativeMass t < 2^w)
    (hs : L.selectorBits.val = B.shrink.selectorBits)
    (layout : TermScores.Layout L (motifOrder X).length (List.ofFn axes))
    (fit : ∀ l, layoutScore relativeMass (X.packingData.termWidths B.shrink X.shrinkNumber X.packingWidth s) l < 2^w) :
    let n := (motifOrder X).length
    let chosen := X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth s
    ∃ rs, TermScores.run L n (List.ofFn axes) m = some rs ∧
      after m (eventLog rs) L.levelCell.val = (chosen.toNat : Word w) ∧
      endState (some 0) rs = some (chosen.toNat : Word w) ∧
      (∀ j, j ≠ L.levelCell.val → (∀ l, j ≠ (counter L l).val) → after m (eventLog rs) j = m j) ∧
      rs.length = 8*n+2 ∧ RAMBuckets.probeCount Report.probes rs = 32*n+5 := by
  let N := (motifOrder X).length
  let htot (l : Bool) := total_score B X L m hstride hterm hc hw hs l
  have valid (l : Bool) : total L m N (List.ofFn axes) l < 2^w := by
    rw [htot l, score_eq B X s _ _ stored]
    exact fit l
  obtain ⟨rs,hr,_,hcell,hframe,hstate,hcalls,hprobes⟩ := run_eight L N axes m layout valid
  have bit : (if total L m N (List.ofFn axes) true < total L m N (List.ofFn axes) false then
      (1 : Word w) else 0) =
      ((X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth s).toNat : Word w) := by
    rw [htot true,htot false, ← chosenLayout_eq B X s _ _ stored]
    by_cases hlt : score B X (headAt X L) m true < score B X (headAt X L) m false <;> simp [hlt]
  exact ⟨rs,hr,hcell.trans bit,hstate.trans (congrArg some bit),hframe,hcalls,hprobes⟩

end CompressorRecords.SelectedScore

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem score_layout (selectorBits : Word w) (hstride : 10 ≤ stride.val) (fit : Fits X termBase stride) :
    TermScores.Layout (scoreTables X termBase stride selectorBits) (motifs X) (List.ofFn SelectedScore.axes) := by
  let L := scoreTables X termBase stride selectorBits
  obtain ⟨h₁,h₂,h₃⟩ := order X termBase stride
  change endAddr X termBase stride < 2^w at fit
  have hs : L.scoreBase.val = origin X termBase stride := Nat.mod_eq_of_lt (by omega)
  have hl : L.levelCell.val = origin X termBase stride+2 := Nat.mod_eq_of_lt (by omega)
  apply TermScores.Layout.ofIntervals L
  · exact (by decide : 1 < 10).trans_le hstride
  · intro axis h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    have hcoord : (SelectedScore.axes (w := w) j).coordinate.val ≤ j.val := Nat.mod_le ..
    have := j.isLt
    change 2 + (SelectedScore.axes j).coordinate.val < stride.val
    omega
  · change origin X termBase stride ≤ 2^w; omega
  · omega
  · exact Or.inl hs.ge
  · exact Or.inr (by omega)

theorem score_frame (selectorBits : Word w) (fit : Fits X termBase stride) {m out : Memory w}
    (frame : ∀ j, j ≠ (scoreTables X termBase stride selectorBits).levelCell.val →
      (∀ l, j ≠ (TermScores.counter (scoreTables X termBase stride selectorBits) l).val) → out j=m j) :
    ∀ j, j < origin X termBase stride ∨ placementBase X termBase stride ≤ j → out j=m j := by
  let L := scoreTables X termBase stride selectorBits
  obtain ⟨h₁,h₂,h₃⟩ := order X termBase stride
  change endAddr X termBase stride < 2^w at fit
  have hs : L.scoreBase.val = origin X termBase stride := Nat.mod_eq_of_lt (by omega)
  have hl : L.levelCell.val = origin X termBase stride+2 := Nat.mod_eq_of_lt (by omega)
  intro j hj
  apply frame j (by change j ≠ L.levelCell.val; omega)
  intro l
  have hb := Bool.toNat_le l
  change j ≠ (TermScores.counter L l).val
  rw [TermScores.counter,Fin.val_add,TermScores.word,Fin.val_ofNat,Nat.add_mod_mod,hs,Nat.mod_eq_of_lt (by omega)]
  omega

theorem shrink_params (p₀ : Fin 14 → Word w) {b₀ b : Bool}
    (hp : ShrinkRAM.Params p₀ a (Shrink.colors a) (Shrink.J a) g b₀)
    (m : Memory w) (hc : m (origin X termBase stride+2) = (b.toNat : Word w)) :
    ShrinkRAM.Params (selectedWords X termBase stride p₀ m) a (Shrink.colors a) (Shrink.J a) g b :=
  ⟨hp.lane,hp.tag,hp.degree,hp.mask,hp.last,by cases b <;> exact hc,hp.low_fit,hp.color_fit,hp.two_fit⟩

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

theorem shrink_regions (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w) (layout : Word w) {l : Bool}
    (hp : ShrinkRAM.Params (shrinkWords X termBase stride p₀ layout) a (Shrink.colors a) (Shrink.J a) g l)
    (old : OldInputs X termBase stride p₀ T) (fit : Fits X termBase stride) :
    ShrinkRAM.Regions (shrinkWords X termBase stride p₀ layout) (positions X) := by
  let p := shrinkWords X termBase stride p₀ layout
  obtain ⟨h₁,h₂,h₃⟩ := order X termBase stride
  change endAddr X termBase stride < 2^w at fit
  apply ShrinkRAM.Regions.packed p (by omega) (output_column X termBase stride p₀ layout fit)
  intro c i hi
  left
  obtain ⟨hb,ha⟩ := decoded_offsets X p hp i hi
  have h (q o : Word w) (hn : ℕ) (hq : q.val+hn ≤ origin X termBase stride) (ho : o.val<hn) :
      (q+o).val < placementBase X termBase stride := (Nat.mod_le ..).trans_lt (by omega)
  fin_cases c
  · exact h _ _ _ old.color hb
  · exact h _ _ _ old.offset hb
  · exact h _ _ _ old.mate ha
  · exact h _ _ _ old.displacement ha

theorem shrink_frame (p₀ : Fin 14 → Word w) (layout : Word w) (fit : Fits X termBase stride)
    {m : Memory w} {rs : List (Report w)}
    (h : ShrinkRAM.ScanResult (shrinkWords X termBase stride p₀ layout) (positions X) 0 (positions X) m rs) :
    ∀ addr, addr < placementBase X termBase stride ∨ roleBase X termBase stride ≤ addr →
      after m (eventLog rs) addr = m addr := by
  obtain ⟨_,h₂,h₃⟩ := order X termBase stride
  change endAddr X termBase stride < 2^w at fit
  intro addr ha
  apply h.preserve
  intro t i _ hi
  have ht := Nat.mul_le_mul_right (positions X) t.isLt
  rw [Nat.succ_mul] at ht
  rw [Nat.zero_add] at hi
  rw [ShrinkRAM.outAddr,Fin.val_add,output_column X termBase stride p₀ layout fit,
    Nat.mod_eq_of_lt (by omega)]
  omega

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

/-- Run the native role pass with no abstract read-address separation premise.
The earlier score, placement, incidence and term cells all lie in the preserved prefix. -/
theorem run_roles (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w) (layoutWord : Word w)
    (mem : Memory w) (layout : Bool) {l₀ : Bool}
    (hp : ShrinkRAM.Params p₀ a (Shrink.colors a) (Shrink.J a) g l₀) (inc : T.ActualColumns X mem)
    (place : ShrinkRAM.PlacementColumns X.slots X.baseIndex (shrinkWords X termBase stride p₀ layoutWord) layout mem)
    (old : OldInputs X termBase stride p₀ T) (fit : Fits X termBase stride) :
    let p := demandWords X termBase stride p₀ T
    let M := (PrimedStackRAM.template DemandRAM.visit 0).instantiate w p
    ∃ rs, runSegment M.program 65 (some 0) mem (List.replicate (DemandRAM.oldCount X) []) = some rs ∧
      DemandRAM.RoleColumns X layout (roleBase X termBase stride) (after mem (eventLog rs)) ∧
      (∀ x, x < roleBase X termBase stride ∨ endAddr X termBase stride ≤ x → after mem (eventLog rs) x = mem x) ∧
      rs.length = DemandRAM.oldCount X ∧ (∀ r ∈ rs, r.events.length=64 ∧ countProbes r.events=10) ∧
      RAMBuckets.cost Report.probes rs = 11*DemandRAM.oldCount X := by
  have rb := role_base_val X termBase stride p₀ T fit
  have room : (demandWords X termBase stride p₀ T 10).val + 4*DemandRAM.absoluteCount X ≤ 2^w := rb.symm ▸ fit.le
  have r := DemandRAM.run_roles X T (demand_params X termBase stride p₀ T hp) (inputs X termBase stride p₀ T layoutWord)
    inc place room (fun i c hi => Or.inl (rb.symm ▸ demand_outside X termBase stride p₀ T layoutWord mem layout hp.degree inc place old fit i c hi))
  simpa only [rb,endAddr] using r

end CompressorRecords.SelectedArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePreparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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
-- module Solutions.OAIQ684.VPVNP_CompressorSlotPhaseCosts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Costs of the physical slot and slice passes of Appendix E

A pass is charged for every worker call and external probe, including visits to
empty records. The site count multiplies constants determined by the degree and
the subdivision template. Field widths affect the values stored in words, while
the directory allocations count fields and candidate intersections.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseCosts

open BurstRAM Compression

variable {w : ℕ}

/-- The native schedule consumes one branch record per executed worker. -/
theorem run_length {C : Type*} {P : BurstRAM.Program w C} {fuel st mem bs rs}
    (hr : runSegment P fuel st mem bs = some rs) : rs.length = bs.length := by
  have h := ((runSegment_iff ..).mp hr).2.2
  simpa [branchPaths] using congrArg List.length h

/-- From the actual chosen placement, allocate exactly one bounded row per packed site and
run the native preimage scan. There are `2^c*d` entries in every row, for either layout. -/
theorem placementPreimages {V H Tag L : Type} {d c A B : ℕ}
    [AddCommGroup Tag] [AddCommGroup L] [Finite V] [Finite H] [Finite Tag] [Finite L]
    (P : PackingData V H Tag L d c)
    (layout : Bool) (hc : 0 < c) (old : Position V H Tag L c ≃ Fin A) (new : Site V Tag L ≃ Fin B)
    (p : Fin 6 → Word w) (regions : RowRegions p) (hA : (p 0).val = A) (hB : (p 2).val = B)
    (cap : (p 4).val = 2 ^ c * d) (mem : Memory w)
    (owners : ∀ i : Word w, i < p 0 → ownerAt p mem i = encodedPlacement old new
      (P.placement layout) i)
    (zero : ∀ i : Word w, i < p 2 → mem (countAt p i).val = 0) :
    let place := encodedPlacement old new (P.placement layout) (w := w)
    let M := (PrimedStackRAM.template collectPreimage 3).instantiate w p
    ∃ rs, runSegment M.program 23 (some 0) mem (List.replicate A []) = some rs ∧
      PreimagesAt p place (after mem (eventLog rs)) A ∧
      rs.length = B * (2^c*d) ∧ RAMBuckets.cost Report.probes rs = B * (5*(2^c*d)) ∧
      (∀ r ∈ rs, r.events.length + 1 = 23) ∧
      (p 0).val + (p 2).val + (p 2).val * (p 4).val = B * (1+2*(2^c*d)) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite H
  let := Fintype.ofFinite Tag
  let := Fintype.ofFinite L
  intro place M
  have ha : A ≤ 2^w := hA ▸ (p 0).isLt.le
  have hb : B ≤ 2^w := hB ▸ (p 2).isLt.le
  have hsize : A = B*(2^c*d) := by
    have oldCard := Fintype.card_congr old
    have newCard := Fintype.card_congr new
    rw [Fintype.card_fin] at oldCard newCard
    rw [← oldCard, Fintype.card_congr (Equiv.sigmaFiberEquiv (P.placement layout)).symm,
      Fintype.card_sigma]
    simp only [P.card_placement hc layout, Finset.sum_const, Finset.card_univ, newCard,
      Nat.nsmul_eq_mul]
  have legal (i : Word w) (hi : i < p 0) : place i < p 2 := by
    let j : Fin A := ⟨i.val, hA ▸ hi⟩
    have e : Fin.ofNat (2^w) j.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    change (encodedPlacement _ _ _ i).val < (p 2).val
    rw [← e, encodedPlacement_eq old new _ ha hb j, hB]
    exact (new _).isLt
  have capacity (u : Word w) (hu : u < p 2) : (preimagePrefix place u (p 0).val).length ≤
    (p 4).val := by
    let j : Fin B := ⟨u.val, hB ▸ hu⟩
    obtain ⟨s, hs⟩ := new.surjective j
    have e : Fin.ofNat (2^w) (new s).val = u := hs ▸ Fin.ext (Nat.mod_eq_of_lt u.isLt)
    rw [hA, ← e, encodedPlacement_rowLength old new _ ha hb s, P.card_placement hc layout, cap]
  have start : PreimagesAt p place mem 0 :=
    ⟨owners, fun u hu ↦ by
      simp [preimagePrefix, rowRepresents, zero u hu]
      exact fun i => Fin.elim0 i⟩
  obtain ⟨rs, hr, done, hlen, hwork⟩ := collectPreimages_run regions legal capacity start A
    (by simp [hA])
  refine ⟨rs, hr, (by simpa using done), hlen.trans hsize, ?_, fun r h ↦ by rw [(hwork r h).1], ?_⟩
  · change RAMBuckets.cost (fun r : Report w ↦ countProbes r.events) rs = _
    rw [preimagePass_cost (fun r h ↦ (hwork r h).2), hlen, hsize]
    ring
  · rw [hA, hB, cap, hsize]
    ring

end CompressorRecords.PhaseCosts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the preimage directory of the chosen shrinking layout

Appendix E's third scan uses the owner column of the selected placement. The count
array starts with a native clear. The subsequent calls append each old position once,
leaving every packed site's immediate children in increasing old-site order. An
ordinal read uses the count address and the rectangular row address in the resulting
memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkPreimages

open BurstRAM Compression PrimedStackRAM
open PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

variable {X} {shrink : Fin 14 → Word w} {counts rows : Word w}

/-- The stored owner read at a numeric cursor agrees with the typed packing placement. -/
theorem owner_at (areas : Areas X shrink counts rows) {layout : Bool} {m : Memory w}
    (column : ShrinkRAM.PlacementColumns X.slots X.baseIndex shrink layout m)
    (i : Word w) (hi : i.val < oldCount X) :
    ownerAt (params X shrink counts rows) m i = place X layout i := by
  let j : Fin (oldCount X) := ⟨i.val, hi⟩
  let x := (Shrink.oldIndex X.baseIndex).symm j
  have hnum : Shrink.oldNumber X.baseIndex x = i.val := by
    rw [← Shrink.oldIndex_val, show Shrink.oldIndex X.baseIndex x = j from Equiv.apply_symm_apply _ _]
  have hword : ShrinkRAM.word w (Shrink.oldNumber X.baseIndex x) = i := by
    rw [hnum]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have read := congrArg Prod.fst (column.atSite x)
  change (m (shrink 10+ShrinkRAM.word w (Shrink.oldNumber X.baseIndex x)).val).val =
    Shrink.packedNumber X.baseIndex (X.packingData.placement layout x) at read
  rw [hword] at read
  have hv : Fin.ofNat (2^w) j.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  apply Fin.ext
  change (m (shrink 10+i).val).val = (encodedPlacement _ _ _ i).val
  rw [read, ← hv, encodedPlacement_eq _ _ _ areas.sizes.1.le areas.sizes.2.1.le, Shrink.packedIndex_val]

variable (X)

open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

theorem directory_of_collected (areas : Areas X shrink counts rows) (layout : Bool) (m : Memory w)
    (collected : PreimagesAt (params X shrink counts rows) (place X layout) m (oldCount X)) :
    Directory X layout counts rows m := by
  let p := params X shrink counts rows
  let o := oldOrder X
  let e := newOrder X
  obtain ⟨hA, hB, hC⟩ := areas.dimensions
  have ownerVal (v) : (siteWord w e v).val = (Shrink.packedIndex X.baseIndex v).val :=
    Nat.mod_eq_of_lt ((Shrink.packedIndex X.baseIndex v).isLt.trans areas.sizes.2.1)
  have valid (v) : siteWord w e v < p 2 := by
    change (siteWord w e v).val < (p 2).val
    rw [ownerVal, hB]; exact (Shrink.packedIndex X.baseIndex v).isLt
  have realize : RepresentsPlacement o e (X.packingData.placement layout) (place X layout (w := w)) :=
    encodedPlacement_represents o e _ areas.sizes.1.le areas.sizes.2.1.le
  constructor
  · intro v
    have h := (collected.rows (siteWord w e v) (valid v)).1
    rw [countAt_val areas.regions (valid v), ownerVal] at h
    refine h.trans ?_
    rw [show siteWord w e v = Fin.ofNat (2^w) (Shrink.packedIndex X.baseIndex v).val from rfl]
    rw [place, encodedPlacement_rowLength _ _ _ areas.sizes.1.le areas.sizes.2.1.le,
      X.packingData.card_placement (by omega)]
  · intro v j
    have h := collected.rows (siteWord w e v) (valid v)
    have ids := preimagePrefix_eq_orderedIds o e (X.packingData.placement layout) (place X layout)
      realize areas.sizes.1.le areas.sizes.2.1.le v
    change rowRepresents m (countAt p (siteWord w e v)) (rowAt p (siteWord w e v))
      (preimagePrefix (place X layout) (siteWord w e v) o.length) at h
    rw [ids] at h
    have k := h.2 ⟨j.val, by simpa only [orderedIds, List.length_ofFn] using j.isLt⟩
    rw [rowAt_val areas.regions (valid v), ownerVal, hC] at k
    simp only [orderedIds, List.getElem_ofFn] at k
    exact (congrArg Fin.val k).trans (Nat.mod_eq_of_lt
      ((Shrink.oldIndex X.baseIndex ((children X layout v).entries j).val).isLt.trans areas.sizes.1))

private theorem clear_cost (cs : List (Report w)) (h : ∀ r ∈ cs, r.probes = 1) :
    RAMBuckets.cost Report.probes cs = 2*cs.length := by
  induction cs with
  | nil => rfl
  | cons r cs ih =>
    rw [RAMBuckets.cost, h r (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      List.length_cons, Nat.mul_succ]
    omega

/-- The count clear and the append pass execute from arbitrary initial scratch contents.
One clear costs two calls-plus-probes per packed position. Appending costs five per
old position. Every address outside the count and row arrays retains its initial word. -/
theorem build (areas : Areas X shrink counts rows) (layout : Bool) (mem : Memory w)
    (column : ShrinkRAM.PlacementColumns X.slots X.baseIndex shrink layout mem) :
    let p := params X shrink counts rows
    let zero := (template SliceRAM.clearOps 0).instantiate w (fun _ => counts)
    let collect := (template collectPreimage 3).instantiate w p
    ∃ cs rs, let m₁ := after mem (eventLog cs)
      let m₂ := after m₁ (eventLog rs)
      runSegment zero.program 8 (some 0) mem (List.replicate (newCount X) []) = some cs ∧
      runSegment collect.program 23 (some 0) m₁ (List.replicate (oldCount X) []) = some rs ∧
      PreimagesAt p (place X layout) m₂ (oldCount X) ∧ Directory X layout counts rows m₂ ∧
      (∀ j, OutsidePreimageWrites p j → m₂ j = mem j) ∧
      endState (some 0) cs = some (Fin.ofNat _ (newCount X)) ∧
      endState (some 0) rs = some (Fin.ofNat _ (oldCount X)) ∧
      cs.length = newCount X ∧ rs.length = oldCount X ∧
      RAMBuckets.cost Report.probes (cs++rs) = 2*newCount X + 5*oldCount X := by
  intro p zero collect
  obtain ⟨hA, hB, hC⟩ := areas.dimensions
  obtain ⟨cs, hc, z, frame, cend, clen, ccost⟩ :=
    SliceRAM.clearPass_run counts (newCount X) (areas.countEnd.trans rows.isLt.le) areas.sizes.2.1 mem
  let m₁ := after mem (eventLog cs)
  have own (i : Word w) (hi : i < p 0) : ownerAt p m₁ i = place X layout i := by
    have hi' : i.val < oldCount X := hA ▸ hi
    have ha : (shrink 10+i).val = (shrink 10).val+i.val := by
      rw [Fin.val_add, Nat.mod_eq_of_lt (by have := areas.ownerEnd; have := counts.isLt; omega)]
    change m₁ (shrink 10+i).val = _
    rw [show m₁ (shrink 10+i).val = mem (shrink 10+i).val from frame _ (.inl (by rw [ha]; have := areas.ownerEnd; omega))]
    exact owner_at areas column i hi'
  have cz (v : Word w) (hv : v < p 2) : m₁ (countAt p v).val = 0 := by
    rw [countAt_val areas.regions hv]
    have hv' : v.val < newCount X := hB ▸ hv
    exact z _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hv' _)
  obtain ⟨rs, hr, done, _, cost, _, _⟩ := PhaseCosts.placementPreimages X.packingData layout
    (by omega) (Shrink.oldIndex X.baseIndex) (Shrink.packedIndex X.baseIndex)
    p areas.regions hA hB hC m₁ own cz
  obtain ⟨rend, rf⟩ := collectPreimages_cursor_frame (k := 0) areas.regions hr
  refine ⟨cs, rs, hc, hr, done, directory_of_collected X areas layout _ done, ?_, cend, by simpa using rend,
    clen, ?_, ?_⟩
  · intro j hj
    have hb : (p 2).val = newCount X := hB
    have hx : j < counts.val ∨ counts.val+(p 2).val ≤ j := hj.1
    exact (rf j hj).trans (frame j (hb ▸ hx))
  · simpa using PhaseCosts.run_length hr
  · rw [RAMBuckets.cost_append, clear_cost cs (fun r h => (ccost r h).1), clen, cost, oldCount_eq]
    ring

end CompressorRecords.ShrinkPreimages

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two-pass native preimage directory following the selected role rows -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedFinish

open Compression BurstRAM PrimedStackRAM SelectedArena
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (term stride : Word w)

/-- Both loops start from the live memory left by the selected placement and
role scans. The count clear makes arbitrary old scratch contents harmless. -/
theorem collect (p₀ : Fin 14 → Word w) (bit : Word w) (layout : Bool) (m : Memory w)
    (room : stop X term stride ≤ 2^w)
    (place : ShrinkRAM.PlacementColumns X.slots X.baseIndex (shrinkWords X term stride p₀ bit) layout m) :
    ∃ p, Collected X term stride (shrinkWords X term stride p₀ bit) layout m p := by
  let shr := shrinkWords X term stride p₀ bit
  have hA := areas X term stride p₀ bit room
  obtain ⟨cs,rs,hc,hr,hpre,dir,frame,hce,hre,hcn,hrn,cost⟩ := ShrinkPreimages.build X hA layout m place
  refine ⟨⟨cs,rs⟩,⟨hc,hr,hpre,dir,?_,hce,hre,hcn,hrn,cost⟩⟩
  intro j hj
  apply frame j
  obtain ⟨_,hc',hr'⟩ := room_vals X term stride room
  obtain ⟨_,hN,hC⟩ := hA.dimensions
  let q := params X term stride shr
  change (j < (counts X term stride).val ∨ (counts X term stride).val+(q 2).val ≤ j) ∧
    (j < (rows X term stride).val ∨ (rows X term stride).val+(q 2).val*(q 4).val ≤ j)
  change (q 2).val = ShrinkPreimages.newCount X at hN
  change (q 4).val = ShrinkPreimages.capacity a at hC
  rw [hc',hr',hN,hC,← ShrinkPreimages.oldCount_eq X]
  change j < countStart X term stride ∨ countStart X term stride+ShrinkPreimages.newCount X+ShrinkPreimages.oldCount X ≤ j at hj
  unfold rowStart
  omega

end CompressorRecords.SelectedFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological layout, position and demand-record passes

After the selected motif records have been written, compare their two layout
scores. Use the resulting memory word as the placement scan's operand, then use
the newly written positions and the original incidence table to materialize the
absolute A/B/D/CD directory. The three groups of calls occupy consecutive,
disjoint workspace intervals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedStage

open Compression BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkMotif
open SelectedArena
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (term stride selectors : Word w) (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w)

private theorem address_lt (base : Word w) {endAt n j : ℕ} (h : base.val+n ≤ endAt) (hj : j<n) :
    (base+ShrinkRAM.word w j).val < endAt := by
  rw [Fin.val_add]
  apply (Nat.mod_le ..).trans_lt
  have hmod : (ShrinkRAM.word w j).val ≤ j := Nat.mod_le ..
  omega

private theorem port_lt (v : X.Base) (i : Fin (2^a)) :
    Shrink.join a (X.baseIndex v).val i.val < Fintype.card X.Base*2^a := by
  have bound := Nat.mul_le_mul_right (2^a) (X.baseIndex v).isLt
  rw [Nat.succ_mul] at bound
  unfold Shrink.join
  have := i.isLt
  omega

private theorem carry_directory (b : Word w) {m m' : Memory w}
    (old : OldInputs X term stride p₀ T) (same : ∀ j, j<origin X term stride → m' j=m j)
    (dir : Shrink.Directory X.slots X.baseIndex (ShrinkRAM.column p₀ m 6) (ShrinkRAM.column p₀ m 7)
      (ShrinkRAM.column p₀ m 8) (ShrinkRAM.column p₀ m 9)) :
    let p := shrinkWords X term stride p₀ b
    Shrink.Directory X.slots X.baseIndex (ShrinkRAM.column p m' 6) (ShrinkRAM.column p m' 7)
      (ShrinkRAM.column p m' 8) (ShrinkRAM.column p m' 9) := by
  constructor
  · intro v
    change (m' (p₀ 6+ShrinkRAM.word w (X.baseIndex v).val).val).val = _
    rw [same _ (address_lt _ old.color (X.baseIndex v).isLt)]
    exact dir.color_at v
  · intro v
    change (m' (p₀ 7+ShrinkRAM.word w (X.baseIndex v).val).val).val = _
    rw [same _ (address_lt _ old.offset (X.baseIndex v).isLt)]
    exact dir.offset_at v
  · intro v i
    change (m' (p₀ 8+ShrinkRAM.word w (Shrink.join a (X.baseIndex v).val i.val)).val).val = _
    rw [same _ (address_lt _ old.mate (port_lt X v i))]
    exact dir.mate_at v i
  · intro v i
    change (m' (p₀ 9+ShrinkRAM.word w (Shrink.join a (X.baseIndex v).val i.val)).val).val = _
    rw [same _ (address_lt _ old.displacement (port_lt X v i))]
    exact dir.shift_at v i

private theorem carry_actual {m m' : Memory w} {bound : ℕ}
    (hO : T.actualOut.val+DemandRAM.oldCount X ≤ bound) (hI : T.actualIn.val+DemandRAM.oldCount X ≤ bound)
    (hW : T.width.val+DemandRAM.oldCount X ≤ bound)
    (same : ∀ j, j<bound → m' j=m j) (inc : T.ActualColumns X m) : T.ActualColumns X m' := by
  have addr (b : Word w) (hb : b.val+DemandRAM.oldCount X ≤ bound) (e) :
      (b+IncidenceDirectory.actualPort X e).val < bound := by
    rw [IncidenceDirectory.actualPort_number]
    exact address_lt b hb (IncidenceDirectory.actualOrder X e).isLt
  exact ⟨fun e => (same _ (addr _ hO e)).trans (inc.actualOut e),
    fun e => (same _ (addr _ hI e)).trans (inc.actualIn e),
    fun e => (same _ (addr _ hW e)).trans (inc.width e)⟩

theorem run (s : SelectedScore.Selection B X) (m : Memory w)
    (terms : SelectedScore.Stored B X s (SelectedScore.headAt X (scoreTables X term stride selectors)) m)
    (dir : Shrink.Directory X.slots X.baseIndex (ShrinkRAM.column p₀ m 6) (ShrinkRAM.column p₀ m 7)
      (ShrinkRAM.column p₀ m 8) (ShrinkRAM.column p₀ m 9))
    (inc : T.ActualColumns X m) (old : OldInputs X term stride p₀ T)
    (hI : T.actualIn.val+DemandRAM.oldCount X ≤ origin X term stride)
    (hW : T.width.val+DemandRAM.oldCount X ≤ origin X term stride)
    {first : Bool} (hp : ShrinkRAM.Params p₀ a (Shrink.colors a) (Shrink.J a) g first)
    (wide : 10 ≤ stride.val) (fit : Fits X term stride)
    (hw : ∀ t, MotifAdmission.weight relativeMass t < 2^w) (hs : selectors.val=B.shrink.selectorBits)
    (scoreFit : ∀ l, layoutScore relativeMass (X.packingData.termWidths B.shrink X.shrinkNumber X.packingWidth s) l < 2^w) :
    ∃ p : Passes w, Execution X term stride selectors p₀ T m p ∧ Stored B X term stride p₀ s m p ∧
      p.scores.length = 8*motifs X+2 ∧ RAMBuckets.probeCount Report.probes p.scores = 32*motifs X+5 ∧
      RAMBuckets.cost Report.probes p.positions = 9*positions X ∧
      RAMBuckets.cost Report.probes p.roles = 11*DemandRAM.oldCount X := by
  let L := scoreTables X term stride selectors
  let b := X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth s
  have h₀ : origin X term stride+2 < placementBase X term stride := by unfold placementBase; omega
  have h₁ : placementBase X term stride ≤ roleBase X term stride := Nat.le_add_right ..
  have h₂ : roleBase X term stride ≤ endAddr X term stride := Nat.le_add_right ..
  have hend : endAddr X term stride < 2^w := fit
  have hword : 8 ≤ 2^w := by have := stride.isLt; omega
  obtain ⟨sr,hsrun,hcell,_,hsframe,sc,sp⟩ := SelectedScore.run_selected B X L m s terms wide
    (show origin X term stride ≤ 2^w by omega) hword hw hs (score_layout X term stride selectors wide fit) scoreFit
  let m₁ := after m (eventLog sr)
  have scFrame := score_frame X term stride selectors fit hsframe
  have cell : m₁ (origin X term stride+2) = (b.toNat : Word w) := by
    have hv : L.levelCell.val = origin X term stride+2 := Nat.mod_eq_of_lt (by omega)
    exact hv ▸ hcell
  let p := selectedWords X term stride p₀ m₁
  let bit := m₁ (origin X term stride+2)
  have hp' : ShrinkRAM.Params p a (Shrink.colors a) (Shrink.J a) g b :=
    shrink_params X term stride p₀ hp m₁ cell
  have d' := carry_directory X term stride p₀ T bit old (fun j hj => scFrame j (.inl hj)) dir
  have reg := shrink_regions X term stride p₀ T bit hp' old fit
  have ho : DemandRAM.oldCount X ≤ 2^w := by
    rw [DemandRAM.count_eq X]
    change roleBase X term stride + 4*DemandRAM.absoluteCount X < 2^w at hend
    omega
  have hslot : Fintype.card X.Base*(2^(Shrink.J a)*2^g)*2^a ≤ 2^w := by
    apply le_trans _ ho
    apply Nat.mul_le_mul_right
    rw [← pow_add]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by decide)
    unfold packingLaneBits Shrink.J
    omega
  obtain ⟨pr,hprun,hpscan,hplace⟩ := ShrinkRAM.placement_run X.slots X.baseIndex p b m₁ hp' d' reg hslot
  let m₂ := after m₁ (eventLog pr)
  have posFrame := shrink_frame X term stride p₀ bit fit hpscan
  have inc' := carry_actual X T old.actualOut hI hW
    (m' := m₂) (fun j hj => (posFrame j (.inl (by omega))).trans (scFrame j (.inl hj))) inc
  obtain ⟨rr,hrrun,hrole,roFrame,_,_,rc⟩ :=
    SelectedArena.run_roles X term stride p₀ T bit m₂ b hp inc' hplace old fit
  let passes : Passes w := ⟨sr,pr,rr⟩
  refine ⟨passes,⟨hsrun,hprun,hrrun,inc'⟩,⟨?_,?_,hplace,hrole,?_⟩,sc,sp,hpscan.cost,rc⟩
  · exact (roFrame _ (.inl (by omega))).trans ((posFrame _ (.inl h₀)).trans cell)
  · constructor
    intro x
    let i := ShrinkRAM.word w (Shrink.oldNumber X.baseIndex x)
    have iv : i.val < positions X := by
      have le : i.val ≤ Shrink.oldNumber X.baseIndex x := Nat.mod_le ..
      rw [← Shrink.oldIndex_val] at le
      exact le.trans_lt (Shrink.oldIndex X.baseIndex x).isLt
    have f (t : Fin 4) : passes.final m (ShrinkRAM.outAddr p t i) = m₂ (ShrinkRAM.outAddr p t i) := by
      apply roFrame _ ∘ Or.inl
      have hc := output_column X term stride p₀ bit fit t
      have ht := Nat.mul_le_mul_right (positions X) t.isLt
      rw [Nat.succ_mul] at ht
      change ((p (t.natAdd 10)).val+i.val) % (2^w) < roleBase X term stride
      change (p (t.natAdd 10)).val = _ at hc
      unfold roleBase
      rw [hc]
      exact (Nat.mod_le ..).trans_lt (by omega)
    change ((passes.final m (ShrinkRAM.outAddr p 0 i)).val,(passes.final m (ShrinkRAM.outAddr p 1 i)).val,
      (passes.final m (ShrinkRAM.outAddr p 2 i)).val,(passes.final m (ShrinkRAM.outAddr p 3 i)).val) = _
    rw [f 0,f 1,f 2,f 3]; exact hplace.atSite x
  · intro j hj
    rcases hj with h | h
    · exact (roFrame j (.inl (by omega))).trans ((posFrame j (.inl (by omega))).trans (scFrame j (.inl h)))
    · exact (roFrame j (.inr h)).trans ((posFrame j (.inr (by omega))).trans (scFrame j (.inr (by omega))))

end CompressorRecords.SelectedStage

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedFinish
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the selected term and its complete preimage directory

The new arrays are allocated after the old-arc role table. Clearing the
counts and appending children therefore preserves the chosen term, layout,
placement and role records at their original addresses.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedFinish

open Compression BurstRAM ShrinkMotif SelectedArena
open PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (term stride selectors : Word w) (p₀ : Fin 14 → Word w) (s : SelectedScore.Selection B X)
variable (mem : Memory w) (p : SelectedStage.Passes w)

private theorem preserve_terms (room : stop X term stride ≤ 2^w) (wide : 10 ≤ stride.val)
    (h : SelectedScore.Stored B X s (SelectedScore.headAt X (scoreTables X term stride selectors)) mem)
    (post : Memory w) (fr : ∀ j, j < origin X term stride → post j = mem j) :
    SelectedScore.Stored B X s (SelectedScore.headAt X (scoreTables X term stride selectors)) post := by
  let L := scoreTables X term stride selectors
  intro i
  have hi := Nat.mul_le_mul_right stride.val i.isLt
  rw [Nat.succ_mul] at hi
  have hfit : origin X term stride ≤ 2^w := by
    dsimp only [stop,rowStart,countStart,endAddr,roleBase,placementBase] at room
    omega
  change i.val*stride.val+stride.val ≤ motifs X*stride.val at hi
  have hbase : (SelectedScore.headAt X L i).val = term.val+i.val*stride.val := by
    apply TermScores.rowBase_val
    change term.val+i.val*stride.val < 2^w
    unfold origin at hfit; omega
  have small (j : ℕ) (hj : j<10) : (SelectedScore.headAt X L i).val+j < origin X term stride := by
    unfold origin; rw [hbase]; omega
  obtain ⟨d,r,fields⟩ := h i
  refine ⟨?_,?_,?_⟩
  · have hz := small 0 (by decide)
    rw [Nat.add_zero] at hz
    rwa [fr _ hz]
  · rwa [fr _ (small 1 (by decide))]
  · intro j
    have hf : 2+j.val < 10 := by have hj : j.val < 8 := j.isLt; omega
    have hs := small _ hf
    rw [← Nat.add_assoc] at hs
    rw [fr _ hs]
    exact fields j

/-- Execute the preimage build from the actual final memory of the score,
placement, and role passes, including nonzero prior workspace contents. -/
theorem build (stored : SelectedStage.Stored B X term stride p₀ s mem p)
    (terms : SelectedScore.Stored B X s (SelectedScore.headAt X (scoreTables X term stride selectors)) mem)
    (wide : 10 ≤ stride.val) (room : stop X term stride ≤ 2^w) :
    ∃ q, Built B X term stride selectors p₀ s mem p q := by
  let bit := (p.afterScores mem) (origin X term stride+2)
  obtain ⟨q,raw⟩ := collect X term stride p₀ bit (chosen B X s) (p.final mem) room stored.placement
  have stopEq : stop X term stride = endAddr X term stride + ShrinkPreimages.newCount X + ShrinkPreimages.oldCount X := rfl
  have pos : 0 < ShrinkPreimages.oldCount X := Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _)
  have fit : Fits X term stride := by change endAddr X term stride < _; omega
  have before (j : ℕ) (hj : j < endAddr X term stride) : q.final (p.final mem) j = p.final mem j :=
    raw.frame j (Or.inl hj)
  have all (j : ℕ) (hj : j < origin X term stride ∨ stop X term stride ≤ j) : q.final (p.final mem) j = mem j := by
    rcases hj with lo|hi
    · have endGt : origin X term stride < endAddr X term stride := by unfold endAddr roleBase placementBase; omega
      exact (before j (lo.trans endGt)).trans (stored.frame j (Or.inl lo))
    · exact (raw.frame j (Or.inr hi)).trans (stored.frame j (Or.inr (by omega)))
  refine ⟨q,⟨raw,?_,?_,?_,preserve_terms B X term stride selectors s mem room wide terms _ (fun j hj => all j (.inl hj)),all⟩⟩
  · exact (before _ (by unfold endAddr roleBase placementBase; omega)).trans stored.chosen
  · constructor
    intro x
    let i := ShrinkRAM.word w (Shrink.oldNumber X.baseIndex x)
    have hsmall : i.val < positions X := (Nat.mod_le ..).trans_lt
      ((Shrink.oldIndex_val X.baseIndex x) ▸ (Shrink.oldIndex X.baseIndex x).isLt)
    have keep (t : Fin 4) : q.final (p.final mem) (ShrinkRAM.outAddr (shr X term stride p₀ mem p) t i) =
        p.final mem (ShrinkRAM.outAddr (shr X term stride p₀ mem p) t i) := by
      apply before
      have ht := Nat.mul_le_mul_right (positions X) t.isLt
      rw [Nat.succ_mul] at ht
      change (((shrinkWords X term stride p₀ bit) (t.natAdd 10)).val + i.val) % (2^w) < _
      apply (Nat.mod_le ..).trans_lt
      rw [output_column X term stride p₀ bit fit]
      unfold endAddr roleBase; omega
    change ((q.final (p.final mem) (ShrinkRAM.outAddr _ 0 i)).val, (q.final (p.final mem) (ShrinkRAM.outAddr _ 1 i)).val,
      (q.final (p.final mem) (ShrinkRAM.outAddr _ 2 i)).val, (q.final (p.final mem) (ShrinkRAM.outAddr _ 3 i)).val) = _
    rw [keep 0,keep 1,keep 2,keep 3]
    exact stored.placement.atSite x
  · constructor
    · intro e
      rw [before]
      · exact stored.roles.cd e
      · have hi : (DemandRAM.absoluteIndex X e).val < DemandRAM.absoluteCount X := (DemandRAM.absoluteIndex X e).isLt
        unfold endAddr; omega
    · intro e r
      rw [before]
      · exact stored.roles.packed e r
      · have hi : (DemandRAM.absoluteIndex X e.val).val < DemandRAM.absoluteCount X := (DemandRAM.absoluteIndex X e.val).isLt
        have hr : SlotOwners.roleOffset r < 3 := by cases r <;> decide
        unfold endAddr; omega

end CompressorRecords.SelectedFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsTermLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing the common layout after the native term scan

The width cells read by the score passes are the cells written by the fused term
worker on the very same admitted motif choices. A legal term stream therefore
determines one global layout, and the scratch for its score does not overwrite
any earlier term words.
-/

namespace OAI
namespace Computability
namespace VPVNP

set_option maxHeartbeats 1800000

namespace CompressorRecords.SelectedScore

open Compression BurstRAM PairSimulation.LocalHistory ShrinkMotif TermScores
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

private theorem motifNumber (i : Fin (Fintype.card X.packingData.Motif)) :
    (ShrinkMotifOrder.stateNumber X ((ShrinkMotifOrder.entries X) i)).val = i.val := by
  change ((ShrinkMotifOrder.entries X).symm ((ShrinkMotifOrder.entries X) i)).val = i.val
  exact congrArg (fun j : Fin (Fintype.card X.packingData.Motif) => j.val)
    ((ShrinkMotifOrder.entries X).symm_apply_apply i)

/-- All eight exact inputs to the score scan are physically present immediately after
the actual fused term execution. -/
theorem stored_of_term_run (L : Tables w) (dense : Word w) (cap : ℕ) (s : Selection B X)
    (before : Memory w) (reports : List (Report w))
    (term : ShrinkTermSelection.Written B.shrink X dense L.termBase L.termStride.val cap s before reports) :
    Stored B X s (headAt X L) (after before (eventLog reports)) := by
  intro i
  let m := (motifOrder X).entries i
  have he := term.fields m
  have hb : ShrinkTermSelection.rowBase X L.termBase L.termStride.val m = headAt X L i := by
    dsimp only [ShrinkTermSelection.rowBase,headAt,TermScores.rowBase,m]
    rw [show (ShrinkMotifOrder.stateNumber X ((motifOrder X).entries i)).val = i.val from motifNumber X i]
    change ((L.termBase.val + i.val * L.termStride.val : ℕ) : Word w) = L.termBase + (i.val : Word w)*L.termStride
    have ht : (L.termBase.val : Word w) = L.termBase := Fin.ext (Nat.mod_eq_of_lt L.termBase.isLt)
    have hs : (L.termStride.val : Word w) = L.termStride := Fin.ext (Nat.mod_eq_of_lt L.termStride.isLt)
    simp [ht,hs]
  rw [hb] at he
  exact he

end CompressorRecords.SelectedScore

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsChosenGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shrinking geometry after an admitted native term stream

The term pass writes each CD motif's grid row, repetition count and eight payload
widths. Its post-memory goes directly into the comparison, chosen placement,
absolute role scan, and bounded preimage builder. All previously written term rows
remain accessible at their original motif ordinals throughout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ChosenGeometry

open Compression BurstRAM ShrinkMotif SelectedArena
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (dense term stride selectors : Word w) (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w)
variable (cap : ℕ) (s : SelectedScore.Selection B X) (before : Memory w) (terms : List (Report w))

theorem build_oai {first : Bool} (hp : ShrinkRAM.Params p₀ a (Shrink.colors a) (Shrink.J a) g first)
    (written : ShrinkTermSelection.Written B.shrink X dense term stride.val cap s before terms)
    (dir : let m := after before (eventLog terms)
      Shrink.Directory X.slots X.baseIndex (ShrinkRAM.column p₀ m 6) (ShrinkRAM.column p₀ m 7)
        (ShrinkRAM.column p₀ m 8) (ShrinkRAM.column p₀ m 9))
    (inc : T.ActualColumns X (after before (eventLog terms))) (old : OldInputs X term stride p₀ T)
    (hI : T.actualIn.val+DemandRAM.oldCount X ≤ origin X term stride)
    (hW : T.width.val+DemandRAM.oldCount X ≤ origin X term stride)
    (wide : 10 ≤ stride.val) (room : SelectedFinish.stop X term stride ≤ 2^w)
    (hw : ∀ t, MotifAdmission.weight relativeMass t < 2^w) (hs : selectors.val=B.shrink.selectorBits)
    (scoreFit : ∀ l, layoutScore relativeMass (X.packingData.termWidths B.shrink X.shrinkNumber X.packingWidth s) l < 2^w) :
    ∃ r : Construction w, Run B X term stride selectors p₀ T s before terms r := by
  let L := scoreTables X term stride selectors
  let m := after before (eventLog terms)
  have hterms : SelectedScore.Stored B X s (SelectedScore.headAt X L) m :=
    SelectedScore.stored_of_term_run B X L dense cap s before terms written
  have hpos : 0 < ShrinkPreimages.oldCount X := Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _)
  have fit : Fits X term stride := by
    change endAddr X term stride + ShrinkPreimages.newCount X + ShrinkPreimages.oldCount X ≤ 2^w at room
    change endAddr X term stride < 2^w
    omega
  obtain ⟨p,hep,hgp,hsc,hsp,hposc,hrole⟩ := SelectedStage.run B X term stride selectors p₀ T s m
    hterms dir inc old hI hW hp wide fit hw hs scoreFit
  obtain ⟨q,hq⟩ := SelectedFinish.build B X term stride selectors p₀ s m p hgp hterms wide room
  exact ⟨⟨p,q⟩,⟨hep,hgp,hq,hsc,hsp,hposc,hrole⟩⟩

end CompressorRecords.ChosenGeometry

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ChosenGeometry.build_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ChosenGeometry.build_oai.{u_1}
