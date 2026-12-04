-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.writeMates
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:28:23.690965+00:00
-- url     : https://prove2.me/submissions/6f06d977-a073-4dfe-be73-78274b330efc

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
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
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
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
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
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
import Mathlib.RingTheory.Localization.FractionRing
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_12.hex_2a.Def_OAIQ684E011

section
-- module Solutions.OAIQ684.VPVNP_BitSlotXor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.assigned_atBundle _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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
-- module Solutions.OAIQ684.VPVNP_CompressorSlotScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverting a rectangular endpoint table in external RAM

The input is indexed by ordered incidence and gives the absolute endpoint field of
that incidence. One burst call reads this field and stores the incidence index at
that field in the inverse table. An injective input can leave holes in the inverse
table. The pass preserves every hole as well as all memory outside the table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotScatter

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w n capacity : ℕ}

theorem visit_native (pub : Fin 2 → Word w) (mem : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w pub
    execute M.program 10 (M.program.start i) mem [] =
      some ⟨events pub i (mem (pub 0 + i).val), some (i + 1)⟩ := by
  change execute ((template visit 0).instantiate w pub).program (1 + visit.length)
    ⟨_, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace]
  rfl

private theorem address_val (base : Word w) {limit : ℕ} (fit : base.val + limit ≤ 2^w)
    (i : Fin limit) : (base + Fin.ofNat (2^w) i.val).val = base.val + i.val := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (show i.val < 2^w by omega), Nat.mod_eq_of_lt (by omega)]

private theorem word_succ (k : ℕ) : Fin.ofNat (2^w) k + 1 = Fin.ofNat (2^w) (k+1) := by
  apply Fin.ext
  simp [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem prefix_step {pub : Fin 2 → Word w} (regions : Regions pub n capacity)
    (field : Fin n ↪ Fin capacity) {initial mem : Memory w} (i : Fin n)
    (stored : ∀ j : Fin n, initial ((pub 0).val + j.val) = Fin.ofNat _ (field j).val)
    (prior : Prefix (pub 1).val field initial mem i.val) :
    let idx := Fin.ofNat (2^w) i.val
    let v := Fin.ofNat (2^w) (field i).val
    mem (pub 0 + idx).val = v ∧
      Prefix (pub 1).val field initial (after mem (events pub idx v)) (i.val+1) := by
  intro idx v
  have ha := address_val (pub 0) regions.fieldsFit i
  have hd : (pub 1 + v).val = (pub 1).val + (field i).val :=
    address_val (pub 1) regions.inverseFit (field i)
  have hm : after mem (events pub idx v) = writeMemory mem (pub 1 + v) idx := rfl
  refine ⟨?_, ?_⟩
  · rw [ha, prior.frame, stored]
    intro j _
    have hi := i.isLt
    have hj := (field j).isLt
    rcases regions.disjoint with h | h <;> omega
  · rw [hm]
    constructor
    · intro j hj
      by_cases he : j = i
      · subst j; rw [writeMemory, hd, ite_eq_left rfl]
      · have hne : (field j).val ≠ (field i).val := fun h => he (field.injective (Fin.ext h))
        have hv : j.val ≠ i.val := fun h => he (Fin.ext h)
        simpa only [writeMemory, hd, Nat.add_left_cancel_iff, ite_eq_right hne] using prior.inverse j (by omega)
    · intro addr h
      have hhead := h i (Nat.lt_succ_self _)
      simpa only [writeMemory, hd, ite_eq_right hhead] using prior.frame addr (fun j hj => h j (by omega))

private theorem run_from {pub : Fin 2 → Word w} (regions : Regions pub n capacity)
    (field : Fin n ↪ Fin capacity) {initial : Memory w}
    (stored : ∀ i : Fin n, initial ((pub 0).val + i.val) = Fin.ofNat _ (field i).val)
    (k steps : ℕ) (mem : Memory w) (prior : Prefix (pub 1).val field initial mem k)
    (bound : k + steps ≤ n) :
    let M := (template visit 0).instantiate w pub
    let state := some (Fin.ofNat (2^w) k)
    ∃ rs, runSegment M.program 10 state mem (List.replicate steps []) = some rs ∧
      endState state rs = some (Fin.ofNat _ (k+steps)) ∧
      Prefix (pub 1).val field initial (after mem (eventLog rs)) (k+steps) ∧
      rs.length = steps ∧ (∀ r ∈ rs, r.events.length = 9 ∧ r.probes = 2) ∧
      RAMBuckets.cost Report.probes rs = 3 * steps := by
  induction steps generalizing k mem with
  | zero => exact ⟨[], rfl, rfl, prior, rfl, by simp, rfl⟩
  | succ steps ih =>
    let i : Fin n := ⟨k, by omega⟩
    let idx := Fin.ofNat (2^w) k
    let v := Fin.ofNat (2^w) (field i).val
    let es := events pub idx v
    let r : Report w := ⟨es, some (idx+1)⟩
    obtain ⟨hread, hnext⟩ := prefix_step regions field i stored prior
    obtain ⟨rs, hrun, hstate, hmem, hlen, hwork, hcost⟩ :=
      ih (k+1) (after mem es) hnext (by omega)
    have hstart : idx + 1 = Fin.ofNat _ (k+1) := word_succ k
    have harr : k + 1 + steps = k + (steps + 1) := by omega
    refine ⟨r :: rs, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
    · rw [List.replicate_succ, runSegment, visit_native, hread]
      simpa only [hstart, Option.map_some, idx, v, r, es] using
        congrArg (Option.map (r :: ·)) hrun
    · change endState (some (idx+1)) rs = _
      rwa [hstart, ← harr]
    · change Prefix _ field initial ((es ++ eventLog rs).foldl update mem) _
      rw [List.foldl_append, ← harr]
      exact hmem
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact ⟨rfl, rfl⟩
      · exact hwork t h
    · rw [RAMBuckets.cost, show r.probes = 2 from rfl, hcost, Nat.mul_succ]
      omega

/-- The complete scatter pass constructs the inverse at every occupied endpoint
field, returns the end cursor, and preserves all other cells. It spends exactly
three calls-plus-probes units per incidence, with ten instructions of fuel per call. -/
theorem run {pub : Fin 2 → Word w} (regions : Regions pub n capacity)
    (field : Fin n ↪ Fin capacity) (mem : Memory w)
    (stored : ∀ i : Fin n, mem ((pub 0).val + i.val) = Fin.ofNat _ (field i).val) :
    let M := (template visit 0).instantiate w pub
    ∃ rs, runSegment M.program 10 (some 0) mem (List.replicate n []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat (2^w) n) ∧
      (∀ i : Fin n, after mem (eventLog rs) ((pub 1).val + (field i).val) = Fin.ofNat _ i.val) ∧
      (∀ addr, (∀ i : Fin n, addr ≠ (pub 1).val + (field i).val) →
        after mem (eventLog rs) addr = mem addr) ∧
      rs.length = n ∧ (∀ r ∈ rs, r.events.length = 9 ∧ r.probes = 2) ∧
      RAMBuckets.cost Report.probes rs = 3 * n := by
  have h0 : Prefix (pub 1).val field mem mem 0 := ⟨by simp, fun _ _ => rfl⟩
  obtain ⟨rs, hrun, hstate, hmem, hlen, hwork, hcost⟩ := run_from regions field stored 0 n mem h0 (by simp)
  rw [Nat.zero_add] at hstate hmem
  exact ⟨rs, hrun, hstate, fun i => hmem.inverse i i.isLt,
    fun addr h => hmem.frame addr (fun i _ => h i), hlen, hwork, hcost⟩

end CompressorRecords.SlotScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Passing the sorted shrinking graph to the next compressor state

The graph used by `State.shrinkNext` uses the same current base index, binary
tag index, subdivisions and common layout as the native slot builder. Its
base-arc numbers are exactly the ordinary port numbers in the shared
incidence directory. A scatter of the forward base table constructs the
inverse at the same numerical indices.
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

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.instDecidableEqBase_p0
/-- Inverting the canonical base-mate permutation needs one two-probe
scatter per base port. Forward and shift columns survive in separate arrays. -/
theorem scatterBaseIn {a l : ℕ} (Y : State a l) (m : Memory w) (p : Fin 2 → Word w) (shift : ℕ)
    (regions : SlotScatter.Regions p (Fintype.card Y.Base * 2^a) (Fintype.card Y.Base * 2^a))
    (forward : BaseForward Y (p 0).val shift m)
    (hshift : shift+(Fintype.card Y.Base * 2^a) ≤ (p 1).val ∨ (p 1).val+(Fintype.card Y.Base * 2^a) ≤ shift) :
    let n := Fintype.card Y.Base * 2^a
    let worker := ((template SlotScatter.visit 0).instantiate w p).program
    ∃ rs, runSegment worker 10 (some 0) m (List.replicate n []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat _ n) ∧
      BaseForward Y (p 0).val shift (after m (eventLog rs)) ∧
      (∀ e, after m (eventLog rs) ((p 1).val+(IncidenceDirectory.baseOrder Y e).val) =
        Fin.ofNat _ (IncidenceDirectory.baseOrder Y (Y.slots.base.target.symm e)).val) ∧
      (∀ addr, addr < (p 1).val ∨ (p 1).val+n ≤ addr → after m (eventLog rs) addr = m addr) ∧
      RAMBuckets.cost Report.probes rs = 3*n := by
  intro n worker
  let o := IncidenceDirectory.baseOrder Y
  let t := o.symm.trans (Y.slots.base.target.trans o)
  have stored (i : Fin n) : m ((p 0).val+i.val) = Fin.ofNat _ (t i).val := by
    have h := forward.mate (o.symm i)
    change m ((p 0).val+(o (o.symm i)).val) = _ at h
    rwa [o.apply_symm_apply] at h
  obtain ⟨rs,hr,hc,hvals,hframe,_,_,hcost⟩ := SlotScatter.run regions t.toEmbedding m stored
  refine ⟨rs,hr,hc,⟨?_,?_⟩,?_,?_,hcost⟩
  · intro e
    rw [hframe,forward.mate]
    intro i; have he := (o e).isLt; have ht := (t i).isLt; have := regions.disjoint; change _+ (o e).val ≠ _+(t i).val; omega
  · intro e
    rw [hframe,forward.displacement]
    intro i; have he := (o e).isLt; have ht := (t i).isLt; change _+(o e).val ≠ _+(t i).val; omega
  · intro e
    have hx : t (o (Y.slots.base.target.symm e)) = o e := by simp [t]
    simpa only [Equiv.coe_toEmbedding,hx] using hvals (o (Y.slots.base.target.symm e))
  · intro addr ha
    exact hframe addr (fun i ↦ by have hi := (t i).isLt; change addr ≠ _+(t i).val; omega)

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding base incidence into the actual slot columns

The forward scan reads the base mate and the source arc's displacement. The
reverse scan first recovers the source from the inverse base permutation and
then reads that source's displacement. In both directions the lane changes by
one native XOR, since binary-vector translations are their own inverses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotIncidencePass

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression IncidenceDirectory SourceTransport

variable {w a l : ℕ}

variable (p : Fin 5 → Word w)

theorem events_work (rev : Bool) (m : Memory w) (i : Word w) :
    (events p rev m i).length = 27 ∧ countProbes (events p rev m i) = 3 := ⟨rfl,rfl⟩

private theorem events_after (rev : Bool) (m : Memory w) (i : Word w) :
    after m (events p rev m i) = writeMemory m (p 4+i) (dest p rev m i) := rfl

set_option maxRecDepth 4096 in
private theorem visit_trace (rev : Bool) (m : Memory w) (i : Word w) (rs : Regs w 9) :
    ∃ out, trace p i (visit rev) rs m =
        some (events p rev m i, out, after m (events p rev m i)) ∧ out 0 = i+1 := by
  rw [events_after]
  cases rev <;> simp (config := {decide := true}) [visit, events, dest, shiftAddr, mate, base, lane,
    trace, Op.effect, BinaryOp.eval, divW, modW, Function.update] <;> rfl

theorem native (rev : Bool) (m : Memory w) (i : Word w) :
    let M := (template (visit rev) 0).instantiate w p
    execute M.program 28 (M.program.start i) m [] = some ⟨events p rev m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hv⟩ := visit_trace p rev m i (fun _ => 0)
  let M := (template (visit rev) 0).instantiate w p
  change execute M.program (1+(visit rev).length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hv]

private theorem unpack {x d : Word w} {hi lo : ℕ} (h : x.val = hi*d.val+lo) (hl : lo < d.val) :
    (divW x d).val = hi ∧ (modW x d).val = lo := by
  have hd := Nat.zero_lt_of_lt hl
  constructor
  · change (x.val/d.val) % _ = hi
    rw [Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt),h,Nat.mul_comm hi,
      Nat.mul_add_div hd,Nat.div_eq_of_lt hl,Nat.add_zero]
  · change (x.val%d.val) % _ = lo
    rw [Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt),h,Nat.mul_add_mod_of_lt hl]

private theorem unpack_port (Y : State a l) (hd : (p 0).val = 2^a) (hl : (p 1).val = 2^l)
    (room : Fintype.card Y.Base * 2^a ≤ 2^w) (e : (Y.Base × BitWord l) × Fin (2^a))
    (i : Word w) (hi : i.val = (actualOrder Y e).val) :
    (base p i).val = (baseOrder Y (e.1.1,e.2)).val ∧
      (lane p i).val = (bitWordFinEquiv l e.1.2).val := by
  have digits : i.val =
      ((Y.baseIndex e.1.1).val * (p 1).val + (bitWordFinEquiv l e.1.2).val) * (p 0).val + e.2.val := by
    rw [hi,actualOrder_val,hl,hd]
  have hq := unpack digits (by rw [hd]; exact e.2.isLt)
  have hv := unpack hq.1 (by rw [hl]; exact (bitWordFinEquiv l e.1.2).isLt)
  refine ⟨?_,hv.2⟩
  rw [base,Fin.val_add,Fin.val_mul,hv.1,hq.2,hd,Nat.mod_add_mod,← baseOrder_val Y (e.1.1,e.2)]
  exact Nat.mod_eq_of_lt ((baseOrder Y _).isLt.trans_le room)

private theorem read_row (rev : Bool) (Y : State a l) (m : Memory w)
    (hd : (p 0).val = 2^a) (hl : (p 1).val = 2^l)
    (ht : (p 2).val + Fintype.card Y.Base*2^a ≤ (p 4).val)
    (hs : (p 3).val + Fintype.card Y.Base*2^a ≤ (p 4).val)
    (fit : (p 4).val + Fintype.card Y.Base*2^l*2^a ≤ 2^w)
    (hm : ∀ e, m ((p 2).val+(baseOrder Y e).val) =
      Fin.ofNat _ (baseOrder Y ((if rev then Y.slots.base.target.symm else Y.slots.base.target) e)).val)
    (hsh : ∀ e, m ((p 3).val+(baseOrder Y e).val) =
      Fin.ofNat _ (bitWordFinEquiv l (Y.slots.displacement e)).val)
    (e : (Y.Base × BitWord l) × Fin (2^a)) :
    dest p rev m (Fin.ofNat _ (actualOrder Y e).val) =
      Fin.ofNat _ (actualOrder Y ((if rev then Y.slots.actualGraph.target.symm else Y.slots.actualGraph.target) e)).val := by
  rcases e with ⟨⟨v,g⟩,j⟩
  let e := (v,j)
  let t := (if rev then Y.slots.base.target.symm else Y.slots.base.target) e
  let s := Y.slots.displacement (if rev then t else e)
  let i := Fin.ofNat (2^w) (actualOrder Y ((v,g),j)).val
  have hbase (f : Y.Base × Fin (2^a)) : (baseOrder Y f).val < 2^w := by
    have := (baseOrder Y f).isLt
    have := (p 4).isLt
    omega
  have hi : i.val = (actualOrder Y ((v,g),j)).val :=
    Nat.mod_eq_of_lt (by have := (actualOrder Y ((v,g),j)).isLt; omega)
  obtain ⟨hb,hlane⟩ := unpack_port p Y hd hl (by have := (p 4).isLt; omega) ((v,g),j) i hi
  have hmate : mate p m i = Fin.ofNat _ (baseOrder Y t).val := by
    rw [mate,Fin.val_add,hb,Nat.mod_eq_of_lt (by have := (baseOrder Y e).isLt; have := (p 4).isLt; omega)]
    exact hm e
  have htval : (mate p m i).val = (baseOrder Y t).val := by
    rw [hmate,Fin.val_ofNat,Nat.mod_eq_of_lt (hbase t)]
  have hsource : (if rev then mate p m i else base p i).val =
      (baseOrder Y (if rev then t else e)).val := by cases rev <;> first | exact hb | exact htval
  have hread : (m (shiftAddr p rev m i).val).val = (bitWordFinEquiv l s).val := by
    rw [shiftAddr,Fin.val_add,hsource,Nat.mod_eq_of_lt (by
      have := (baseOrder Y (if rev then t else e)).isLt; have := (p 4).isLt; omega),hsh,Fin.val_ofNat]
    exact Nat.mod_eq_of_lt ((bitWordFinEquiv l s).isLt.trans (hl ▸ (p 1).isLt))
  have hu := unpack (x := mate p m i) (d := p 0) (hi := (Y.baseIndex t.1).val) (lo := t.2.val)
    (by rw [htval,baseOrder_val,hd]) (by rw [hd]; exact t.2.isLt)
  have hnum : (actualOrder Y ((if rev then Y.slots.actualGraph.target.symm else Y.slots.actualGraph.target) ((v,g),j))).val =
      ((Y.baseIndex t.1).val*2^l + (bitWordFinEquiv l (g+s)).val)*2^a + t.2.val := by
    have neg (x : BitWord l) : -x = x := funext fun u ↦ CharTwo.neg_eq (x u)
    cases rev <;> simp [e,t,s,LiftedSlots.actualGraph_target,LiftedSlots.actualGraph_target_symm,
      actualOrder_val,sub_eq_add_neg,neg]
  apply Fin.ext
  change (dest p rev m i).val = _ % _
  rw [hnum,dest,Fin.val_add,Fin.val_mul,Fin.val_add,Fin.val_mul,hu.1,hu.2,hl,hd,bitWordFinEquiv_add_val]
  change (((_ % _ + (((lane p i).val ^^^ _) % _)) % _ * _ % _ + _) % _) = _
  rw [hlane,hread]
  simp only [Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]

/-- Construct either actual incidence column over all positions, lanes and
slots. Every call uses two reads and one write, and preserves the input arrays. -/
theorem run (reverse : Bool) (Y : State a l) (p : Fin 5 → Word w) (m : Memory w)
    (hd : (p 0).val = 2^a) (hl : (p 1).val = 2^l)
    (ht : (p 2).val + Fintype.card Y.Base*2^a ≤ (p 4).val)
    (hs : (p 3).val + Fintype.card Y.Base*2^a ≤ (p 4).val)
    (fit : (p 4).val + Fintype.card Y.Base*2^l*2^a ≤ 2^w)
    (hm : ∀ e, m ((p 2).val+(baseOrder Y e).val) =
      Fin.ofNat _ (baseOrder Y ((if reverse then Y.slots.base.target.symm else Y.slots.base.target) e)).val)
    (hsh : ∀ e, m ((p 3).val+(baseOrder Y e).val) =
      Fin.ofNat _ (bitWordFinEquiv l (Y.slots.displacement e)).val) :
    let n := Fintype.card Y.Base*2^l*2^a
    let M := (template (visit reverse) 0).instantiate w p
    ∃ rs, runSegment M.program 28 (some 0) m (List.replicate n []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat _ n) ∧
      (∀ e, after m (eventLog rs) ((p 4).val+(actualOrder Y e).val) =
        Fin.ofNat _ (actualOrder Y ((if reverse then Y.slots.actualGraph.target.symm else Y.slots.actualGraph.target) e)).val) ∧
      (∀ addr, addr < (p 4).val ∨ (p 4).val+n ≤ addr → after m (eventLog rs) addr = m addr) ∧
      RAMBuckets.cost Report.probes rs = 4*n := by
  intro n M
  let order := actualOrder Y
  let f := if reverse then Y.slots.actualGraph.target.symm else Y.slots.actualGraph.target
  let value := fun j : ℕ ↦ Fin.ofNat (2^w) (order (f (order.symm (Fin.ofNat n j)))).val
  obtain ⟨rs, hr, hc, hvals, hframe, _, _, hcost⟩ := SlotOwnerPass.run M.program 28 3 27 (p 4).val 0 n value m
    (by simpa using fit) (by
      intro j _ hj mem frame
      have hjn : j < n := by simpa using hj
      let u : Fin n := ⟨j,hjn⟩
      let e := order.symm u
      have he : (actualOrder Y e).val = j := congrArg Fin.val (order.apply_symm_apply u)
      have hu : Fin.ofNat n j = u := Fin.ext (Nat.mod_eq_of_lt hjn)
      have hv := read_row p reverse Y mem hd hl ht hs fit (fun z ↦ by
        have := (baseOrder Y z).isLt; rw [frame _ (.inl (by omega))]; exact hm z) (fun z ↦ by
        have := (baseOrder Y z).isLt; rw [frame _ (.inl (by omega))]; exact hsh z) e
      rw [he] at hv
      have hval : dest p reverse mem (Fin.ofNat _ j) = value j := by simpa only [value,hu] using hv
      have hnext : Fin.ofNat (2^w) j + 1 = Fin.ofNat _ (j+1) := by
        apply Fin.ext; simp [Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]
      have haddr : p 4 + Fin.ofNat _ j = Fin.ofNat _ ((p 4).val+j) := by
        apply Fin.ext; simp [Fin.val_add,Nat.add_mod_mod]
      exact ⟨events p reverse mem _,by rw [native,hnext],by rw [events_after,haddr,hval],
        (events_work ..).2,(events_work ..).1⟩)
  refine ⟨rs,hr,by simpa using hc,?_,fun addr ha ↦ hframe addr (by omega),by simpa using hcost⟩
  intro e
  have he := (order e).isLt
  have hu : Fin.ofNat n (order e).val = order e := Fin.ext (Nat.mod_eq_of_lt he)
  simpa only [value,hu,Equiv.symm_apply_apply] using hvals (order e).val (Nat.zero_le _) (by simpa only [Nat.zero_add] using he)

end CompressorRecords.SlotIncidencePass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotMateColumns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The three remaining incidence permutations

After the base-target scan, invert its permutation and expand both directions
to all binary lanes. Each pass starts with the previous pass's physical memory.
The base mate, inverse, displacement and two actual mate columns coexist in
the final memory; older tables and the reserved width region are preserved.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open SlotLevel BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression IncidenceDirectory

variable {a l w : ℕ} (Y : State a l) (s : Shape) (h : Heads)

set_option maxHeartbeats 800000 in
/-- The three passes share and preserve the prior target and displacement
columns. Their total cost is linear in the numbers of base and actual ports. -/
theorem writeMates_oai (m : Memory w) (base : BaseForward Y (targetsHead s h) (shiftsHead s h) m)
    (hB : Fintype.card Y.Base*2^a=baseArcs s) (hA : Fintype.card Y.Base*2^l*2^a=actualCount s)
    (hd : s.newDegree=2^a) (hl : s.lanes=2^l) (hdw : 2^a<2^w) (hlw : 2^l<2^w)
    (hfit : finish s h < 2^w) :
    ∃ r : MateReports w, r.Native s h m ∧ r.Cursors s ∧ Mates Y s h (r.final m) ∧
      (∀ addr, addr < inverseBaseHead s h ∨ widthHead s h ≤ addr → r.final m addr=m addr) ∧
      RAMBuckets.cost Report.probes r.all = 3*baseArcs s+8*actualCount s := by
  let p := inverseBank s h w
  let q := actualBank s h false w
  let t := actualBank s h true w
  have h₀ : targetsHead s h+baseArcs s=shiftsHead s h := rfl
  have h₁ : shiftsHead s h+baseArcs s=inverseBaseHead s h := rfl
  have h₂ : inverseBaseHead s h+baseArcs s=outHead s h := rfl
  have h₃ : outHead s h+actualCount s=inHead s h := rfl
  have h₄ : inHead s h+actualCount s=widthHead s h := rfl
  have h₅ : widthHead s h+actualCount s=finish s h := rfl
  have p0 : (p 0).val=targetsHead s h := Nat.mod_eq_of_lt (by omega : targetsHead s h < 2^w)
  have p1 : (p 1).val=inverseBaseHead s h := Nat.mod_eq_of_lt (by omega : inverseBaseHead s h < 2^w)
  have q0 : (q 0).val=2^a := (Nat.mod_eq_of_lt (hd ▸ hdw)).trans hd
  have q1 : (q 1).val=2^l := (Nat.mod_eq_of_lt (hl ▸ hlw)).trans hl
  have q2 : (q 2).val=targetsHead s h := p0
  have q3 : (q 3).val=shiftsHead s h := Nat.mod_eq_of_lt (by omega : shiftsHead s h < 2^w)
  have q4 : (q 4).val=outHead s h := Nat.mod_eq_of_lt (by omega : outHead s h < 2^w)
  have t2 : (t 2).val=inverseBaseHead s h := p1
  have t4 : (t 4).val=inHead s h := Nat.mod_eq_of_lt (by omega : inHead s h < 2^w)
  have regions : SlotScatter.Regions p (Fintype.card Y.Base*2^a) (Fintype.card Y.Base*2^a) :=
    ⟨by rw [p0,hB]; omega,by rw [p1,hB]; omega,Or.inl (by rw [p0,p1,hB]; omega)⟩
  obtain ⟨bs,hbr,cb,base₁,bi,fb,costB⟩ := scatterBaseIn Y m p (shiftsHead s h) regions (p0 ▸ base)
    (Or.inl (by rw [p1,hB]; omega))
  let m₁ := after m (eventLog bs)
  have base₁' : BaseForward Y (targetsHead s h) (shiftsHead s h) m₁ := p0 ▸ base₁
  obtain ⟨os,hor,co,hout,fo,costO⟩ := SlotIncidencePass.run false Y q m₁ q0 q1
    (by rw [q2,q4,hB]; omega) (by rw [q3,q4,hB]; omega) (by rw [q4,hA]; omega)
    (fun e ↦ by rw [q2]; exact base₁'.mate e) (fun e ↦ by rw [q3]; exact base₁'.displacement e)
  let m₂ := after m₁ (eventLog os)
  have bv e : m₂ ((t 2).val+(baseOrder Y e).val) = Fin.ofNat _ (baseOrder Y (Y.slots.base.target.symm e)).val := by
    have hi : (baseOrder Y e).val < baseArcs s := (baseOrder Y e).isLt.trans_le hB.le
    rw [t2]
    exact (fo (inverseBaseHead s h+(baseOrder Y e).val) (Or.inl (by rw [q4]; omega))).trans (p1 ▸ bi e)
  have sv e : m₂ ((t 3).val+(baseOrder Y e).val) = Fin.ofNat _ (bitWordFinEquiv l (Y.slots.displacement e)).val := by
    have hi : (baseOrder Y e).val < baseArcs s := (baseOrder Y e).isLt.trans_le hB.le
    change m₂ ((q 3).val+_) = _
    rw [q3]
    exact (fo (shiftsHead s h+(baseOrder Y e).val) (Or.inl (by rw [q4]; omega))).trans (base₁'.displacement e)
  obtain ⟨is',hir,ci,hinc,fi,costI⟩ := SlotIncidencePass.run true Y t m₂ q0 q1
    (by rw [t2,t4,hB]; omega) (by change (q 3).val+_ ≤ _; rw [q3,t4,hB]; omega) (by rw [t4,hA]; omega) bv sv
  let r : MateReports w := ⟨bs,os,is'⟩
  have prev (addr : ℕ) (ha : addr < outHead s h ∨ widthHead s h ≤ addr) : r.final m addr=m₁ addr :=
    (fi addr (by rw [t4,hA]; omega)).trans (fo addr (by rw [q4,hA]; omega))
  have hfinal : BaseForward Y (targetsHead s h) (shiftsHead s h) (r.final m) := by
    constructor
    · intro e; have he := (baseOrder Y e).isLt
      exact (prev _ (.inl (by omega))).trans (base₁'.mate e)
    · intro e; have he := (baseOrder Y e).isLt
      exact (prev _ (.inl (by omega))).trans (base₁'.displacement e)
  refine ⟨r, ⟨hB ▸ hbr,hA ▸ hor,hA ▸ hir⟩, ⟨hB ▸ cb,hA ▸ co,hA ▸ ci⟩, ⟨hfinal,?_,?_,?_⟩, ?_, ?_⟩
  · intro e; have he := (baseOrder Y e).isLt
    exact (prev _ (.inl (by omega))).trans (p1 ▸ bi e)
  · intro e; have he := (actualOrder Y e).isLt
    exact (fi _ (.inl (by rw [t4]; omega))).trans (q4 ▸ hout e)
  · intro e; exact t4 ▸ hinc e
  · intro addr ha
    exact (prev addr (by omega)).trans (fb addr (by rw [p1,hB]; omega))
  · change RAMBuckets.cost Report.probes ((bs++os)++is') = _
    rw [RAMBuckets.cost_append,RAMBuckets.cost_append,costB,costO,costI,hA,hB]; ring

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.writeMates_oai := @OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.writeMates_oai
