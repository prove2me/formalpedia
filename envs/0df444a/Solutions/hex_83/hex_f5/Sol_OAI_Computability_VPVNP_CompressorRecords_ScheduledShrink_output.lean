-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.output
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:53:02.237232+00:00
-- url     : https://prove2.me/submissions/0bbe64a4-5d03-45be-9bda-693673a55b1a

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
import Theorems.hex_f2.hex_a1.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockSlices_ab_run
import Theorems.hex_38.hex_1d.Thm_OAI_Computability_VPVNP_CompressorRecords_ScheduledRates_scheduledABCounts
import Theorems.hex_7c.hex_ff.Thm_OAI_Computability_VPVNP_CompressorRecords_ScheduledShrink_residents
import Theorems.hex_23.hex_bc.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkABSliceRecipe_guarded_walk
import Theorems.hex_0c.hex_5c.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkABSliceRecipe_walk_unique
import Theorems.hex_1d.hex_5a.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkOutput_scheduled_readbacks
import Theorems.hex_9f.hex_a9.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkOutput_withAB_physical
import Theorems.hex_fc.hex_5f.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkSlotCalendar_physical_group
import Theorems.hex_00.hex_11.Thm_OAI_Computability_VPVNP_CompressorRecords_SourceOnline_Group_append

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

theorem eval_table (e : Entry L first pub state m) (step : ℕ) (j : Fin L.shape.tables)
    (room : (tableHead L) (first + step) j < 2 ^ w) :
    (table L.shape step j).eval pub state m = m ((tableHead L) (first+step) j) := by
  simpa only [table,tableHead,Nat.add_assoc] using eval_scalar e step (L.shape.scalarFields+6+j.val)
    (by simpa only [tableHead,Nat.add_assoc] using room)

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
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

theorem visits_length (a : ℕ) : (visits I a).length = 14 := by simp [visits]

end CompressorRecords.SelectedPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBlockInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Connecting the shrinking passes to the fixed block

A single persistent arena starts with the two greedy directories. The
ranked AB and CD inputs determine the fused motif worker's term addresses.
The stored terms determine the score, selected placement, arc roles and
child directory. All later slot visitors read the same common layout bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBlockInputs

open BurstRAM PhaseRecipe BlockPlanner Compression Compression.ShrinkMotif

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  (F : DescriptorSpace.Shape) (i : Fin S.steps)

theorem beforeSlices_length (origin : Expr) : (beforeSlices B F i origin).length = 36 := by
  simp only [beforeSlices, List.length_append, BlockHeaderPlan.substep_length,
    GreedyLevelPlan.visits_length,
    ShrinkBundlePlan.visits_length,termVisits_length,SelectedPlan.visits_length]

end CompressorRecords.ShrinkBlockInputs

end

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

end CompressorRecords.ScatterCall

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingNative
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Evaluate the four fixed visits against the allocation's actual heads.
Only the phase stop depends on the number of dense motifs. -/
theorem visit_fields {n A : ℕ} (T : Allocation w n A) (H : Heads) (t : Fin 4)
    (pub : Fin 5 → Word w) (st abs layout : Word w) (m : Memory w)
    (hm : H.motifs.eval pub st m = (n : Word w)) (ht : H.terms.eval pub st m = (T.termBase : Word w))
    (hs : H.termStride.eval pub st m = (T.termStride : Word w)) (ha : H.absolute.eval pub st m = abs)
    (hl : H.layout.eval pub st m = layout) (hsel : H.selectors.eval pub st m = T.selectors)
    (hw : H.widthBase.eval pub st m = (T.widthBase : Word w))
    (hb : H.intervalBase.eval pub st m = (T.widthEnd : Word w)) :
    let v := visits T.subdiv H t
    v.initial.eval pub st m = 0 ∧ v.stop.eval pub st m = ((n*T.subdiv t : ℕ) : Word w) ∧
      (fun i => (v.params i).eval pub st m) = params T t abs layout := by
  refine ⟨rfl,?_,?_⟩
  · change H.motifs.eval pub st m * (T.subdiv t : Word w) = _
    rw [hm,Nat.cast_mul]
  · funext i
    change Fin 11 at i
    fin_cases i <;> first | exact ht | exact hs | exact ha | exact hl | exact hsel | exact hw | exact hb | rfl

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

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
local notation "p" => ShrinkInput.piecesBank X T start
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)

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

end CompressorRecords.BlockSlices

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockABSliceFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical footprint of the AB interval calendar inside a block

The fixed graph input begins at its own scratch-table head. The four read
columns lie between that head and the slice table, and the latter has one
bank for each bundle. Thus the typed chronological walk supplies the progress
and external address evidence of all AB stages inside the allocated interval.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockSlices

open BurstRAM Compression Compression.PackingData PhaseRecipe ShrinkBlockInputs ShrinkSliceArrays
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

private theorem before_width : start ≤ ShrinkInput.widthBase X start := by
  let V := Fintype.card X.Base
  let d := 2^(a i)
  have greedy : ShrinkInput.placementBase X start =
      start+V*(6+3*d+4*Greedy.WalkLayout.tagCount d)+1 := GreedyArena.greedyStop_eq ..
  change start ≤ (((((ShrinkInput.placementBase X start+_)+_)+_)+_)+_)+_
  omega

private theorem columns_after {stride : ℕ} (room : ShrinkInput.termEnd X start stride < 2^w) :
    start ≤ (t 2).val ∧ start ≤ (t 3).val ∧ start ≤ (p 3).val ∧ start ≤ (p 4).val := by
  let W := ShrinkInput.widthBase X start
  let q := ShrinkRankSpace.Shape.collectBank Z w
  let B := (Z).B
  let Q := (Z).Q
  have lower : start ≤ W := before_width i X start
  have cap : W+6*(B*Q)+2*B < 2^w := by
    change (W+6*(B*Q)+2*B)+_+_ < _ at room; omega
  have rankFit : (Z).stop < 2^w := by change W < _; omega
  have hv : (q 4).val = Q := ((Z).values T (ShrinkInput.placementBank X T start) Fintype.card_pos rankFit).stride
  have hW : W < 2^w := rankFit
  have tc : (t 2).val = W := by change ((W%(2^w))%(2^w))=W; rw [Nat.mod_mod,Nat.mod_eq_of_lt hW]
  have ts : (t 3).val = W+2*(B*Q) := by
    change (W+2*(B*(q 4).val))%(2^w) = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  have pc : (p 3).val = W+2*(B*Q)+2*(B*Q)+2*B := by
    change ((W+2*(B*(q 4).val))+2*(B*(q 4).val)+2*B)%(2^w) = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  have ps : (p 4).val = W+2*(B*Q)+2*(B*Q)+2*B+B*Q := by
    change ((W+2*(B*(q 4).val))+2*(B*(q 4).val)+2*B+B*Q)%(2^w) = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  rw [tc,ts,pc,ps]; omega

/-- Exact external interval enclosing all reads, including the old widths
and both sets of field starts. -/
theorem ab_region {first stride : ℕ} (termRoom : ShrinkInput.termEnd X start stride < 2^w)
    (fresh : ShrinkInput.stop X start ≤ first)
    (room : first+(Z).B*IndexedStarts.capacity ns nt < 2^w) :
    ShrinkABSliceRecipe.ReadRegion t p (Z).B ns nt first
      (fun x => start ≤ x ∧ x < first+(Z).B*IndexedStarts.capacity ns nt) := by
  let L := ab_layout i X T start termRoom fresh room
  have lo := columns_after i X T start termRoom
  have low : start ≤ first := by
    have h := before_width i X start
    change ShrinkInput.widthBase X start+_+_ ≤ first at fresh
    omega
  constructor
  · intro j c v hv
    obtain ⟨a,b,f,g'⟩ := ShrinkABSliceTable.columns_val L j
    have pre := (ShrinkABSliceTable.space L j).reads c
    have hb := ShrinkABSliceTable.bank_val L j
    have top := Nat.mul_le_mul_right (IndexedStarts.capacity ns nt) j.isLt.le
    have lower : start ≤ ((ShrinkABSliceTable.columns t p j.val) c).val := by
      fin_cases c
      · change start ≤ ((ShrinkABSliceTable.columns t p j.val) 0).val
        rw [a]; exact lo.2.1.trans (Nat.le_add_right ..)
      · change start ≤ ((ShrinkABSliceTable.columns t p j.val) 1).val
        rw [b]; exact lo.1.trans (Nat.le_add_right ..)
      · change start ≤ ((ShrinkABSliceTable.columns t p j.val) 2).val
        rw [f]; exact lo.2.2.2.trans (Nat.le_add_right ..)
      · change start ≤ ((ShrinkABSliceTable.columns t p j.val) 3).val
        rw [g']; exact lo.2.2.1.trans (Nat.le_add_right ..)
    exact ⟨lower.trans (Nat.le_add_right ..),by omega⟩
  · intro x hx high; exact ⟨low.trans hx,high⟩

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceTable (inputs)

variable {F : DescriptorSpace.Shape} {origin abArena : Expr} {pub : Fin 5 → Word w}
variable {state : Word w} {ref : Memory w}

set_option maxHeartbeats 1200000 in
/-- Preserve the real stage inputs and report lists and attach the exact
cursor guards, reads and writes to every stage of the admitted block. -/
theorem ab_guarded [Nontrivial (Word w)] {first stride : ℕ} (initial : Memory w)
    (stored : DemandWidths.Stored X.packingData sites X.packingWidth X.shrinkOrder X.shrinkNumber t u p initial)
    (level : ShrinkBundlePlan.Reads X F i.val origin pub state ref start T)
    (arena : abArena.eval pub state ref = (first : Word w))
    (termRoom : ShrinkInput.termEnd X start stride < 2^w) (fresh : ShrinkInput.stop X start ≤ first)
    (room : first+(Z).B*IndexedStarts.capacity ns nt < 2^w) (widthRoom : nt*X.maxWireWidth < 2^w)
    (cap : ℕ) (hcap : 95 ≤ cap) {rs : List (Report w)}
    (walk : SourceWalk (ShrinkABSliceRecipe.Source (abInputs i origin abArena) pub state ref (Z).B cap)
      (ShrinkABSliceRecipe.phases ns nt) initial rs) :
    SourceWalk (ShrinkABSliceRecipe.Guarded (abInputs i origin abArena) pub state ref (Z).B cap
      (fun x => start ≤ x ∧ x < first+(Z).B*IndexedStarts.capacity ns nt)) (ShrinkABSliceRecipe.phases ns nt) initial rs := by
  let L := ab_layout i X T start termRoom fresh room
  have rankFit : (Z).stop < 2^w := by
    change ShrinkInput.widthBase X start < _
    change ShrinkInput.widthBase X start+_+_+_+_ < _ at termRoom
    omega
  let heads := ab_describes i X T start level rankFit arena
  let old := fun j => thickWidths X.packingData X.shrinkOrder X.packingWidth ((BundleLists.portIndex sites).symm j)
  let new := fun j => abWidths X.packingData X.shrinkNumber X.packingWidth ((BundleLists.portIndex sites).symm j)
  have hc := State.two_le_packingColors (a i)
  have hd := Nat.two_pow_pos (a i)
  have fit := ab_widthFit i X widthRoom
  have hs j : (old j).sum < 2^w := (thickWidths_sum X.packingData X.shrinkOrder X.packingWidth _).symm ▸ fit _
  have ht j : (new j).sum < 2^w := by
    dsimp only [new]
    rw [abWidths,orderedWidths,List.sum_ofFn,
      (X.shrinkNumber _).symm.sum_comp (fun z : X.packingData.MotifFiber _ => X.packingData.abWidth X.shrinkNumber X.packingWidth z.1),
      X.packingData.sum_abWidth hc hd X.shrinkNumber X.packingWidth _]
    exact fit _
  have hpow : 4 ≤ 2^(Shrink.colors (a i)) := Nat.pow_le_pow_right Nat.zero_lt_two hc
  have hprod := hpow.trans (Nat.le_mul_of_pos_right (2^(Shrink.colors (a i))) hd)
  have qpos : 0 < nt := by change 0 < 3*(2^(Shrink.colors (a i))*2^(a i))/4; omega
  have cnt : (Z).B < 2^w := (Nat.le_mul_of_pos_right _ (show 0 < IndexedStarts.capacity ns nt by unfold IndexedStarts.capacity; omega)).trans_lt (by omega)
  exact ShrinkABSliceRecipe.guarded_walk (abInputs i origin abArena) pub state ref L heads
    (ab_region i X T start termRoom fresh room) cnt old new (fun _ => List.length_ofFn) (fun _ => List.length_ofFn)
    hs ht initial (inputs X.packingData sites X.packingWidth X.shrinkOrder X.shrinkNumber t u p initial stored L)
    cap hcap walk

end CompressorRecords.BlockSlices

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentsPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native planner rows for the six-party resident directories

Build hidden and map owner columns, clear their counters, append the dense
ordinals, and publish the six absolute heads in level header cells 30–35.
The chosen layout is read from the score comparison's actual output cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentsPlan

open BurstRAM BlockPlanner PhaseRecipe PrimedStackRAM ShrinkResidentLayout
open scoped Fin.CommRing

variable (I : SelectedPlan.Inputs) (first : Expr)

theorem visits_length (oldLevel absoluteCD : Expr) (a : ℕ) :
    (visits I first oldLevel absoluteCD a).length = 12 := by simp [visits,phases,publications]

end CompressorRecords.ShrinkResidentsPlan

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
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledSliceRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Traffic of the flattened slice workers

All AB operands are affine functions of the global bundle ordinal. The
flattening prologue uses registers for these operands. Each surviving-role
worker reads the selected term and writes the thirteen cells of a piece.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkABSliceRecipe SliceRAM
open ShrinkSliceSweep

variable {w : ℕ}

open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (wordStores)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (reads)

private theorem useFixedFuel {C : Type*} (P : BurstRAM.Program w C) {fixed cap n : ℕ}
    (total : ∀ m s, ∃ r, execute P fixed (P.start s) m [] = some r)
    {s : Option (Word w)} {m : Memory w} {rs : List (Report w)}
    (run : runSegment P cap s m (List.replicate n []) = some rs) :
    runSegment P fixed s m (List.replicate n []) = some rs := by
  induction n generalizing s m rs with
  | zero => exact run
  | succ n ih =>
    cases s with
    | none => simp [List.replicate_succ,runSegment] at run
    | some st =>
      rw [List.replicate_succ,runSegment] at run ⊢
      cases hc : execute P cap (P.start st) m [] with
      | none => simp [hc] at run
      | some r =>
        rw [hc] at run
        obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp run
        obtain ⟨s,hs⟩ := total m st
        have eqn : s = r := (execute_prefix_unique hs (suffix := []) hc).2
        rw [hs,eqn]
        change (runSegment P fixed r.result (after m r.events) (List.replicate n [])).map
          (r :: ·) = _
        rw [ih ht]; rfl

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory reads of the fixed AB launch recipes

The row-indexed workers derive their public words from four level scalars,
the first scratch-table head and the AB-bank head. Each prologue parameter
is an affine base, a stride, or the zero bias.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM PhaseRecipe BlockPlanner
variable {w : ℕ} (D : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (mem : Memory w)
local notation "reads" => Expr.ReadsFrom D pub s mem

variable {I : Inputs} (h : Supported D pub s mem I)

private theorem arguments_supported {k : ℕ} {par : Fin k → Affine}
    (supported : ∀ j, reads (par j).1 ∧ reads (par j).2) (cursor : ℕ) (j : Fin (FlatRows.Params k)) :
    reads (arguments par cursor j) := by
  let a := finProdFinEquiv.symm j
  have all (i : Fin (k+1)) :
      let e := Fin.snoc (α := fun _ => Affine) par (constant cursor) i
      reads e.1 ∧ reads e.2 := by
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact ⟨trivial,trivial⟩
    | cast j => simpa only [Fin.snoc_castSucc] using supported j
  let e := Fin.snoc (α := fun _ => Affine) par (constant cursor) a.1
  change reads (![e.1,e.2,.lit 0] a.2)
  have p := all a.1
  generalize a.2 = c
  fin_cases c <;> first | exact p.1 | exact p.2 | trivial

include h in
theorem stage_supported {m n : ℕ} (j : Stage m n) :
    HeaderOperands.Supported D pub s mem (stage I j) := by
  have bank (off : ℕ) : reads (bankField I m n off).1 ∧ reads (bankField I m n off).2 :=
    ⟨⟨h.firstBank,trivial⟩,trivial⟩
  cases j with
  | clear k => exact ⟨trivial,h.rows,arguments_supported D pub s mem (fun _ => bank 0) k.val⟩
  | pair k =>
    refine ⟨trivial,h.rows,arguments_supported D pub s mem (par := pairParams I m n) ?_ k.val⟩
    intro u; fin_cases u
    exacts [⟨trivial,trivial⟩,⟨h.oldStarts,h.oldStride⟩,⟨h.oldWidths,h.oldStride⟩,
      ⟨h.newStarts,h.newStride⟩,⟨h.newWidths,h.newStride⟩,bank (m+n)]
  | refs k =>
    refine ⟨trivial,h.rows,arguments_supported D pub s mem (par := refParams I m n) ?_ k.val⟩
    intro u; fin_cases u
    exacts [⟨trivial,trivial⟩,⟨trivial,trivial⟩,bank (m+n),bank 0,bank (m+n+3*(m*n)),bank m,bank (m+n+4*(m*n))]

end CompressorRecords.ShrinkABSliceRecipe

open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceWindow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native AB visits in the fixed shrinking script

The AB section starts after the thirty-six demand and selection visits and
the twelve resident-list visits. Its scalar expressions read the current
level header before the scratch region. Every source stage therefore uses
the operands evaluated from its own chronological input memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockSlices

open BurstRAM PhaseRecipe BlockPlanner Compression ShrinkBlockInputs DescriptorSpace SourceTransport
open ShrinkABSliceRecipe
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

theorem preceding_length : (preceding B i).length = 48 := by
  rw [preceding,List.length_append,beforeSlices_length,ShrinkResidentsPlan.visits_length]

theorem abWindow_offset : (abWindow B i).before.length = (BlockIndex.earlier B i).length+48 := by
  rw [abWindow,BlockGroups.shrink_offset,← preceding_length B i]
  congr 2

variable {w : ℕ} {pub : Fin 5 → Word w} {state : Word w} {ref : Memory w}

private theorem expr_agree (e : Expr) (D : ℕ → Prop) (start : ℕ) (mem : Memory w)
    (ok : e.ReadsFrom (fun x => D x ∧ x < start) pub state ref) (same : Agree (· < start) ref mem) :
    e.eval pub state ref = e.eval pub state mem ∧ e.ReadsFrom D pub state mem := by
  induction e with
  | lit | publicWord | state => exact ⟨rfl,trivial⟩
  | binary op x y ix iy =>
    obtain ⟨hx,rx⟩ := ix ok.1
    obtain ⟨hy,ry⟩ := iy ok.2
    exact ⟨congrArg₂ op.eval hx hy,rx,ry⟩
  | load x ih =>
    obtain ⟨hx,rx⟩ := ih ok.1
    exact ⟨(same _ ok.2.2).trans (congrArg (fun j : Word w => mem j.val) hx),rx,hx ▸ ok.2.1⟩

/-- A guarded whole-level run produces the precise operand and execution
contract of every member of the script window. -/
theorem ab_header_walk {m n rows first : ℕ} (I : Inputs) (L : DescriptorSpace.Layout)
    (D : ℕ → Prop) (start high : ℕ) (t p : Fin 5 → Word w)
    (heads : Describes I pub state ref t p rows first) (low : levelStart L 0 ≤ start)
    (ok : Supported (fun x => D x ∧ x < start) pub state ref I)
    (js : List (Stage m n)) (mem : Memory w) (rs : List (Report w))
    (walk : SourceWalk (Guarded I pub state ref rows 95 (fun x => start≤x ∧ x<high)) js mem rs)
    (same : Agree (· < start) ref mem) :
    SourceWalk (fun v cur logs => HeaderPacket.Run L pub state v cur logs 95 (List.replicate rows []) ∧
      HeaderOperands.Supported D pub state cur v) (js.map (stage I)) mem rs := by
  induction walk with
  | done => exact .done _
  | @next j js cur xs ys head tail ih =>
    obtain ⟨run,progress,rd,wr⟩ := head
    let v := stage I j
    have ops := stage_supported (fun x => D x ∧ x < start) pub state ref ok j
    have first := expr_agree v.initial D start cur ops.initial same
    have last := expr_agree v.stop D start cur ops.stop same
    have args (k) := expr_agree (v.params k) D start cur (ops.params k) same
    have init : v.initial.eval pub state cur = 0 := by cases j <;> rfl
    have stop : v.stop.eval pub state cur = (rows : Word w) := last.1.symm.trans (by cases j <;> exact heads.rowsAt)
    have he : (fun k => (v.params k).eval pub state ref) = (fun k => (v.params k).eval pub state cur) :=
      funext fun k => (args k).1
    have next : Agree (· < start) ref (after cur (eventLog xs)) :=
      fun x hx => (same x hx).trans (after_outside cur wr (fun h => (Nat.not_le_of_lt hx) h.1)).symm
    refine .next ⟨⟨by decide,?_,?_,fun x a h => low.trans (rd x a h).1,fun x a h => low.trans (wr x a h).1⟩,
      ⟨first.2,last.2,fun k => (args k).2⟩⟩ (ih next)
    · change runSegment (v.worker.table.instantiate w (fun k => (v.params k).eval pub state cur)).program
        95 (some (v.initial.eval pub state cur)) cur (List.replicate rows []) = some xs
      rw [init,← he]; exact run
    · change SourceOnline.Progress (v.stop.eval pub state cur) (v.initial.eval pub state cur) xs
      rw [init,stop]; exact progress

end CompressorRecords.BlockSlices

end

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSlicePackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Checked and prepared AB packets at their actual block ordinals

At each repeated block, the AB window starts after the selected term and
resident directory visits. Its public words read the pitch and six header
cells of the current shrinking level. The online script therefore launches
the actual fixed workers in every live memory that agrees on the persistent
data, with the exact bounds and native reports of the shrinking construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockSlices

open BurstRAM PhaseRecipe BlockPlanner Compression ShrinkBlockInputs DescriptorSpace SourceTransport
open ShrinkABSliceRecipe Schedule
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w : ℕ} (base : Word w) (pos blocks round : ℕ)
local notation "scr" => BlockProgram.script B
local notation "O" => BlockProgram.arena B i.val 0
local notation "AB" => BlockProgram.arena B i.val 1
local notation "I" => abInputs i O AB
local notation "L" => BlockProgram.layout B base.val pos blocks
local notation "pt" => Workspace.ports (arity (Script.catalog (BlockProgram.script B))) base
local notation "pub" => Ports.data pt
local notation "blockStart" => (S.steps+1)*round
local notation "cur" => blockStart+i.val
local notation "s" => ((levelStart L blockStart : ℕ) : Word w)
local notation "origin" => tableBase L cur (0 : Fin 6)
local notation "first" => tableBase L cur (1 : Fin 6)
local notation "H" => levelStart L 0
local notation "D" => Window.operandRegion scr L base
local notation "W" => abWindow B i

private theorem weaken_walk {J : Type*} {src dest : J → Memory w → List (Report w) → Prop}
    (f : ∀ j mem rs, src j mem rs → dest j mem rs) {js : List J} {mem : Memory w} {rs : List (Report w)}
    (walk : SourceWalk src js mem rs) : SourceWalk dest js mem rs := by
  induction walk with
  | done => exact .done _
  | next head _ ih => exact .next (f _ _ _ head) ih

private theorem header_support (m : Memory w) (entry : LevelFields.Entry L blockStart pub s m)
    (active : cur < (L).levels) (fit : endAddress L < 2^w) :
    Supported (fun x => D x ∧ x < origin) pub s m I := by
  have hg : arity (scr).catalog = (L).shape.arity := rfl
  have hb : base.val = (L).base := rfl
  have hH := (levelStart_mono L (Nat.zero_le (L).levels)).trans_lt fit
  have gap := (Window.lowCells (A := scr) L base hg hb hH).2
  have low := levelStart_mono L (Nat.zero_le cur)
  have earlier : incidenceStart L cur ≤ origin := by
    change incidenceStart L cur ≤ incidenceStart L cur+_+_
    omega
  have after : incidenceStart L cur ≤ levelStart L (cur+1) :=
    (earlier.trans (Nat.le_add_right origin (tableWords L))).trans (tableEnd_le_nextLevel L cur (0 : Fin 6))
  have bound := (after.trans (levelStart_mono L active)).trans_lt fit
  have pitch : D (pub 1-1).val ∧ (pub 1-1).val < origin := ⟨Or.inr (Or.inl rfl),
    gap.trans_le (low.trans ((Nat.le_add_right (levelStart L cur) (levelHeaderWords L)).trans earlier))⟩
  have scalar (off : ℕ) (small : off < 62) :
      (LevelFields.scalar i.val off).ReadsFrom (fun x => D x ∧ x < origin) pub s m := by
    have inside : levelStart L cur+off < incidenceStart L cur := by
      change levelStart L cur+off < levelStart L cur+66
      omega
    exact GreedyVisit.scalar_support _ L blockStart i.val off entry pitch
      ⟨Or.inr (Or.inr (low.trans (Nat.le_add_right ..))),inside.trans_le earlier⟩ (inside.trans bound)
  exact ab_supported i _ pub s m O AB (fun j => scalar j.val (by have := j.isLt; omega))
    (scalar 60 (by decide)) (scalar 61 (by decide))

private theorem clocks (cap : ℕ) (hc : SourceOnline.scanCap scr 95 ≤ cap) (j : Fin (scr).size) :
    ((scr).plan.recipes j).2.code.length+1+2*Online.N (scr).size (scr).size+5 ≤ cap ∧
      95+3+4*(((scr).catalog j).params+1)+2*Online.N (scr).size (scr).size+5 ≤ cap := by
  have rc := Finset.le_sup (f := fun j : Fin (scr).size => ((scr).plan.recipes j).2.code.length+1+2*Online.N (scr).size (scr).size+5)
    (Finset.mem_univ j)
  have ar := params_le_arity (scr).catalog j
  unfold SourceOnline.scanCap at hc
  exact ⟨rc.trans ((le_max_left ..).trans hc),(by omega)⟩

set_option maxHeartbeats 900000 in
/-- At the physical AB stage of the live compiled script the stored guard
and interval trace give complete source packets and their actual launches. -/
theorem ab_packets (rows high : ℕ) (t p : Fin 5 → Word w) (m : Memory w) (rs : List (Report w))
    (hblock : round < blocks) (active : cur < (L).levels) (fit : endAddress L < 2^w)
    (total : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (heads : Describes I pub s m t p rows first)
    (walk : SourceWalk (Guarded I pub s m rows 95 (fun x => origin ≤ x ∧ x < high))
      (phases (ShrinkBundlePlan.thickCount (a i)) (ShrinkBundlePlan.cap (a i))) m rs)
    (cap : ℕ) (capFit : SourceOnline.scanCap scr 95 ≤ cap) :
    ∃ ps : List (SourceOnline.Packet scr w),
      SourceOnline.Group scr L base cap ((scr).initial.length+round*(scr).block.length+(W).before.length)
        (directoryRows L) m ps ∧ ps.map (fun p => p.stage.phase)=(W).indices ∧
      ps.flatMap SourceWalk.Packet.reports=rs := by
  have entry : LevelFields.Entry L blockStart pub s m := ⟨rfl,pitch⟩
  have low : H ≤ origin := (levelStart_mono L (Nat.zero_le cur)).trans (by
    change levelStart L cur ≤ levelStart L cur+_+_+_; omega)
  have supported := header_support B i base pos blocks round m entry active fit
  have native := ab_header_walk I L D origin high t p heads low supported _ m rs walk (fun _ _ => rfl)
  have raw : SourceWalk (Window.Raw (A := scr) L base round 95) (intersections i O AB) m rs := by
    change SourceWalk _ (List.map (stage I) _) _ _
    exact weaken_walk (fun _ _ _ head => ⟨95,_,le_rfl,head.1,head.2⟩) native
  have live (j : Fin (intersections i O AB).length) :
      Window.ordinal (A:=scr) round ((W).index j) < directoryRows L := by
    rw [Window.ordinal_index,BlockProgram.directory_rows,(scr).calendar_total]
    have step := Nat.mul_le_mul_right (scr).block.length hblock
    rw [Nat.succ_mul] at step
    have loc := ((W).position j).isLt
    omega
  exact (W).group L base round rfl rfl ((levelStart_mono L (Nat.zero_le (L).levels)).trans_lt fit) cap 95 m rs raw
    total pitch live (fun j _ => (clocks B cap capFit j).1) (fun j _ => (clocks B cap capFit j).2)

end CompressorRecords.BlockSlices

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete AB packet group of the selected shrinking branch

The first scratch table holds the physical sorted widths and their starts.
The second table holds every AB interval record. The allocated block's end
bound suffices for both. The group uses the real shrinking numberings and
retains its exact external frame and resource bounds at its packet endpoint.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockSlices

open BurstRAM PhaseRecipe BlockPlanner Compression ShrinkBlockInputs DescriptorSpace
open ShrinkSliceArrays Schedule
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (base : Word w) (pos blocks round : ℕ)
local notation "scr" => BlockProgram.script B
local notation "F" => BlockProgram.geometry B
local notation "O" => BlockProgram.arena B i.val 0
local notation "AB" => BlockProgram.arena B i.val 1
local notation "L" => BlockProgram.layout B base.val pos blocks
local notation "pt" => Workspace.ports (arity (Script.catalog (BlockProgram.script B))) base
local notation "pub" => Ports.data pt
local notation "blockStart" => (S.steps+1)*round
local notation "cur" => blockStart+i.val
local notation "s" => ((levelStart L blockStart : ℕ) : Word w)
local notation "origin" => tableBase L cur (0 : Fin 6)
local notation "first" => tableBase L cur (1 : Fin 6)
local notation "W" => abWindow B i
local notation "Z" => ShrinkInput.plan X origin
local notation "T" => packedIncidence L w cur (DemandRAM.oldCount X)
local notation "t" => ShrinkInput.thickBank X T origin
local notation "u" => ShrinkInput.cdBank X T origin
local notation "p" => ShrinkInput.piecesBank X T origin
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)
local notation "sites" => Shrink.packedIndex (a := a i) (g := g) X.baseIndex

set_option maxHeartbeats 1200000 in
/-- The source data come from the chosen geometry's current memory. Table
sizes, bundle indices and worker clocks are those of the compiled script. -/
private theorem build_packets_trace (m : Memory w) (hblock : round < blocks) (sitesFit : X.positions ≤ pos)
    (fit : endAddress L < 2^w) (widthFit : nt*X.maxWireWidth < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (level : ShrinkBundlePlan.Reads X F i.val O pub s m origin T)
    (abHead : m (tableHead L cur (1 : Fin 6)) = (first : Word w))
    (stored : DemandWidths.Stored X.packingData sites X.packingWidth X.shrinkOrder X.shrinkNumber t u p m)
    (cap : ℕ) (clock : SourceOnline.scanCap scr 95 ≤ cap) :
    ∃ ps : List (SourceOnline.Packet scr w),
      ShrinkABSliceRecipe.Describes (abInputs i O AB) pub s m t p (Z).B first ∧
      SourceWalk (ShrinkABSliceRecipe.Source (abInputs i O AB) pub s m (Z).B 95) (ShrinkABSliceRecipe.phases ns nt)
        m (ps.flatMap SourceWalk.Packet.reports) ∧
      SourceOnline.Group scr L base cap ((scr).initial.length+round*(scr).block.length+(W).before.length)
        (directoryRows L) m ps ∧ ps.map (fun v => v.stage.phase)=(W).indices ∧
      (∀ b, IndexedStarts.Stored (ShrinkABSliceTable.bank first ns nt (BundleLists.portIndex sites b).val)
        (thickWidths X.packingData X.shrinkOrder X.packingWidth b) (abWidths X.packingData X.shrinkNumber X.packingWidth b)
        (SourceOnline.post m ps)) ∧
      (∀ x, x < first ∨ first+(Z).B*IndexedStarts.capacity ns nt ≤ x → SourceOnline.post m ps x = m x) ∧
      (ps.flatMap SourceWalk.Packet.reports).length = (Z).B*(ns+nt+2*(ns*nt)) ∧
      RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) ≤ (Z).B*(2*(ns+nt)+16*(ns*nt)) := by
  have active : cur < (L).levels := by
    change (S.steps+1)*round+i.val < 1+(S.steps+1)*blocks
    have bound := Nat.mul_le_mul_left (S.steps+1) hblock
    rw [Nat.mul_succ] at bound
    have hi := i.isLt
    omega
  let lev : Fin (L).levels := ⟨cur,active⟩
  have rate := (BlockProgram.field_rates B base.val pos blocks).1
  have amount : X.positions*ShrinkLevelSpace.tableFactor S ≤ tableWords L := by
    change _ ≤ pos*(L).shape.slots*(L).shape.fields
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul sitesFit rate
  have bounds := ShrinkLevelSpace.packed_ends S i X origin first 0 0 w
  have room := tableStop_lt L lev (0 : Fin 6) amount fit
  have termRoom : ShrinkInput.termEnd X origin 10 < 2^w := bounds.2.1.trans_lt room
  have fresh : ShrinkInput.stop X origin ≤ first := bounds.1.trans
    ((Nat.add_le_add_left amount origin).trans (tableEnd_le_tableBase L cur (a := (0 : Fin 6)) (b := (1 : Fin 6)) (show (0 : Fin 6) < 1 from by decide)))
  have abRoom : first+(Z).B*IndexedStarts.capacity ns nt < 2^w :=
    bounds.2.2.2.2.1.trans_lt (tableStop_lt L lev (1 : Fin 6) amount fit)
  have headRoom : tableHead L cur (1 : Fin 6) < 2^w := by
    have le : tableHead L cur (1 : Fin 6) < first := by
      change levelStart L cur+54+6+1 < (levelStart L cur+66)+_+_; omega
    exact le.trans (Nat.lt_of_le_of_lt (Nat.le_add_right ..) abRoom)
  let : Nontrivial (Word w) := Fin.nontrivial_iff_two_le.mpr (by
    change levelStart L cur+54+6+1 < 2^w at headRoom; omega)
  have entry : LevelFields.Entry L blockStart pub s m := ⟨rfl,pitch⟩
  have arena : (AB).eval pub s m = (first : Word w) :=
    (LevelFields.eval_table entry i.val (1 : Fin 6) headRoom).trans abHead
  have rankFit : (Z).stop < 2^w := by
    change ShrinkInput.widthBase X origin < _
    change ShrinkInput.widthBase X origin+_+_+_+_ < _ at termRoom; omega
  have hd := ab_describes i X T origin level rankFit arena
  obtain ⟨rs,walk,ready,outside⟩ := ab_run i X T origin m stored level arena termRoom fresh abRoom widthFit 95 le_rfl
  have guarded := ab_guarded i X T origin m stored level arena termRoom fresh abRoom widthFit 95 le_rfl walk
  have counts := ScheduledRates.scheduledABCounts (abInputs i O AB) pub s m walk
  obtain ⟨ps,group,phase,reports⟩ := ab_packets B i base pos blocks round (Z).B _ t p m rs hblock active fit
    rows pitch hd guarded cap clock
  refine ⟨ps,hd,reports ▸ walk,group,phase,?_,?_,?_,?_⟩
  · simpa only [SourceOnline.post,reports] using ready
  · simpa only [SourceOnline.post,reports] using outside
  · rw [reports]; exact counts.1
  · rw [reports]; exact counts.2.1

/-- Attach the AB report list already present in an ordered shrinking
construction. Its source clock and saved planner header may differ from
the online clock and header; their eight physical operands coincide. -/
theorem build_packets_of_run (m : Memory w) (hblock : round < blocks) (sitesFit : X.positions ≤ pos)
    (fit : endAddress L < 2^w) (widthFit : nt*X.maxWireWidth < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (level : ShrinkBundlePlan.Reads X F i.val O pub s m origin T)
    (abHead : m (tableHead L cur (1 : Fin 6)) = (first : Word w))
    (stored : DemandWidths.Stored X.packingData sites X.packingWidth X.shrinkOrder X.shrinkNumber t u p m)
    (ref : Memory w) (nativeCap : ℕ) (rs : List (Report w))
    (heads : ShrinkABSliceRecipe.Describes (abInputs i O AB) pub s ref t p (Z).B first)
    (trace : SourceWalk (ShrinkABSliceRecipe.Source (abInputs i O AB) pub s ref (Z).B nativeCap)
      (ShrinkABSliceRecipe.phases ns nt) m rs)
    (cap : ℕ) (clock : SourceOnline.scanCap scr 95 ≤ cap) :
    ∃ ps : List (SourceOnline.Packet scr w),
      ps.flatMap SourceWalk.Packet.reports = rs ∧
      SourceOnline.Group scr L base cap ((scr).initial.length+round*(scr).block.length+(W).before.length)
        (directoryRows L) m ps ∧ ps.map (fun v => v.stage.phase)=(W).indices ∧
      (∀ b, IndexedStarts.Stored (ShrinkABSliceTable.bank first ns nt (BundleLists.portIndex sites b).val)
        (thickWidths X.packingData X.shrinkOrder X.packingWidth b) (abWidths X.packingData X.shrinkNumber X.packingWidth b)
        (SourceOnline.post m ps)) ∧
      (∀ x, x < first ∨ first+(Z).B*IndexedStarts.capacity ns nt ≤ x → SourceOnline.post m ps x = m x) ∧
      (ps.flatMap SourceWalk.Packet.reports).length = (Z).B*(ns+nt+2*(ns*nt)) ∧
      RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) ≤ (Z).B*(2*(ns+nt)+16*(ns*nt)) := by

  obtain ⟨ps,localHeads,localWalk,result⟩ := build_packets_trace B i X base pos blocks round m hblock sitesFit fit widthFit rows pitch level abHead stored cap clock
  exact ⟨ps,(ShrinkABSliceRecipe.walk_unique (abInputs i O AB) heads localHeads trace localWalk).symm,result⟩

end CompressorRecords.BlockSlices

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkPreparationAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Guarded source traces for the six bundle preparation visits

Every report returns the next ordinal. Reads stay within the original
level's data and the allocated arena. Writes begin at the shrinking arena.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput.Run

open BurstRAM PrimedStackRAM Compression SourceTransport ShrinkRankSpace
open scoped Fin.CommRing

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : Run X T start m)

private theorem scanned {C : Type*} {P : BurstRAM.Program w C} {fuel : ℕ}
    (step : ∀ m i rep, execute P fuel (P.start i) m [] = some rep → rep.result = some (i+1))
    (m : Memory w) (first count : ℕ) (rs : List (Report w))
    (run : runSegment P fuel (some (first : Word w)) m (List.replicate count []) = some rs) :
    StageFrame.Scanned first (first+count) rs := by
  induction count generalizing first rs m with
  | zero => change some [] = some rs at run; cases Option.some.inj run; exact .done _
  | succ n ih =>
    rw [List.replicate_succ,runSegment] at run
    cases hx : execute P fuel (P.start (first : Word w)) m [] with
    | none => rw [hx] at run; contradiction
    | some rep =>
      have inc := step m (first : Word w) rep hx
      rw [show (first : Word w)+1 = ((first+1 : ℕ) : Word w) by simp] at inc
      simp only [hx,inc,Option.map_eq_some_iff] at run
      obtain ⟨tail,rt,rfl⟩ := run
      exact .next (by omega) inc ((show first+1+n = first+(n+1) by omega) ▸ ih _ _ tail rt)

end CompressorRecords.ShrinkInput.Run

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
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- A segment's read and write regions are the union of the regions used by
its individual calls. -/
theorem Segment.footprint {P : Program w C} {fuel N site m rs} (h : Segment P fuel N site m rs)
    {readable writable : ℕ → Prop}
    (region : ∀ r, site r → SourceTransport.Reads readable r.events ∧ SourceTransport.Writes writable r.events) :
    SourceTransport.Reads readable (eventLog rs) ∧ SourceTransport.Writes writable (eventLog rs) := by
  constructor <;> intro a v hv <;> obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp hv
  · exact (region r (h.sites r hr)).1 a v he
  · exact (region r (h.sites r hr)).2 a v he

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

end CompressorRecords.ShrinkSliceSweep.SurvivingPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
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

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPacketSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical address and calendar bounds for shrinking slot packets

At each repetition, the selected score and old role rows lie in table zero
and the complete slot construction fits in table three. Its exclusive end
precedes the next level header, whose incidence block receives the six copied
columns. The directory has room for every visit of the repeated block.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule ShrinkSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
variable (base : Word w) (positions blocks t : ℕ)

local notation "prog" => BlockProgram.script B
local notation "arenaL" => BlockProgram.layout B base.val positions blocks

/-- The geometry of the actual compiled allocation proves every boundary
required to preserve the planner's roots throughout a slot window. -/
theorem physical_boundary (live : t < blocks) (sites : X.positions ≤ positions)
    (room : endAddress arenaL < 2^w) :
    let old := (prog).levelsPerBlock*t+i.val
    let next := (prog).levelsPerBlock*t+(i.val+1)
    let start := tableBase arenaL old (0 : Fin 6)
    let term := ShrinkInput.termHead (w := w) X start
    let stride := (10 : Word w)
    let role := SelectedArena.roleBase X term stride
    let score := SelectedArena.origin X term stride+2
    let s := levelShape (b := S.degreeExponent i.succ) X
    let slotStart := tableBase arenaL old (3 : Fin 6)
    let slotEnd := finish s (ShrinkOutput.heads s role slotStart)
    Boundary prog arenaL base t i.val role slotStart slotEnd (incidenceStart arenaL next) score := by
  intro old next start term stride role score s slotStart slotEnd
  have nextEq : old+1 = next := by dsimp only [old,next]; omega
  have nextLive : next < (arenaL).levels := by
    have h := Nat.mul_le_mul_left (S.steps+1) live
    rw [Nat.mul_succ] at h
    have hi := i.isLt
    change (S.steps+1)*t+(i.val+1) < 1+(S.steps+1)*blocks
    omega
  have arityEq : arity (prog).catalog = (arenaL).shape.arity := rfl
  have levelFit : levelStart arenaL 0 < 2^w :=
    (levelStart_mono arenaL (Nat.zero_le (arenaL).levels)).trans_lt room
  obtain ⟨rows,pitch⟩ := Window.lowCells (A := prog) arenaL base arityEq rfl levelFit
  have rowRoom : (prog).initial.length+(t+1)*(prog).block.length ≤ directoryRows arenaL := by
    rw [BlockProgram.directory_rows,(prog).calendar_total]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ live) _
  have slotPos : 0 < slotDegree S := (Nat.two_pow_pos _).trans_le (show 2^S.degreeExponent i.castSucc ≤ slotDegree S from
    (Finset.le_sup (f := fun j : Fin (S.steps+1) ↦ 2^S.degreeExponent j) (Finset.mem_univ i.castSucc)).trans
      (le_max_right ..))
  have fieldBound : ShrinkLevelSpace.tableFactor S ≤ BlockProgram.fieldCount B := by
    unfold BlockProgram.fieldCount; omega
  have size : X.positions*ShrinkLevelSpace.tableFactor S ≤ tableWords arenaL := by
    change _ ≤ positions*slotDegree S*BlockProgram.fieldCount B
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul sites (fieldBound.trans (Nat.le_mul_of_pos_left _ slotPos))
  have ends := ShrinkLevelSpace.packed_ends S i X start start start slotStart w
  have termBound : ShrinkInput.termEnd X start 10 ≤ start+X.positions*ShrinkLevelSpace.tableFactor S := ends.2.1
  have retainedBound : SelectedFinish.stop X term stride ≤ start+X.positions*ShrinkLevelSpace.tableFactor S := ends.2.2.1
  have slotBound : slotEnd ≤ slotStart+X.positions*ShrinkLevelSpace.tableFactor S := ends.2.2.2.2.2.2
  have slotBefore : slotEnd ≤ levelStart arenaL next :=
    slotBound.trans ((Nat.add_le_add_left size _).trans (nextEq ▸ tableEnd_le_nextLevel arenaL old (3 : Fin 6)))
  have header (n : ℕ) : incidenceStart arenaL n = levelStart arenaL n+66 := rfl
  have headerBeforeTable (n : ℕ) (u : Fin 6) : incidenceStart arenaL n ≤ tableBase arenaL n u :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have nextRoom : incidenceStart arenaL next < 2^w :=
    (headerBeforeTable next 0).trans_lt (((Nat.le_add_right _ _).trans
      ((tableEnd_le_nextLevel arenaL next (0 : Fin 6)).trans (levelStart_mono arenaL nextLive))).trans_lt room)
  have oldRoom : incidenceStart arenaL old < 2^w := by
    rw [header]
    have nextFits : levelStart arenaL next+66 < 2^w := (header next) ▸ nextRoom
    have h := levelStart_mono arenaL (show old ≤ next by omega)
    omega
  have startToSlot : start+tableWords arenaL ≤ slotStart :=
    tableEnd_le_tableBase arenaL old (show (0 : Fin 6) < 3 by decide)
  have slotStartFit : slotStart < 2^w := ((Nat.le_add_right _ _).trans
    ((tableEnd_le_nextLevel arenaL old (3 : Fin 6)).trans (levelStart_mono arenaL (by omega : old+1 ≤ (arenaL).levels)))).trans_lt room
  have tr : ShrinkInput.termEnd X start 10 < 2^w :=
    termBound.trans_lt (((Nat.add_le_add_left size start).trans startToSlot).trans_lt slotStartFit)
  let N := ShrinkTermSelection.bundles X*ShrinkTermSelection.ranks (S.degreeExponent i.castSucc)
  change ShrinkInput.stop X start+2*N+N*10 < 2^w at tr
  have termAt : term.val = ShrinkInput.stop X start+2*N := Nat.mod_eq_of_lt (by omega)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ShrinkInput.range_bounds X start
  have headLow : levelStart arenaL 0 ≤ start := (levelStart_mono arenaL (Nat.zero_le old)).trans
    ((Nat.le_add_right _ _).trans (headerBeforeTable old 0))
  have scoreLow : levelStart arenaL 0 ≤ score := by
    dsimp only [score,SelectedArena.origin]
    omega
  have scoreRole : score < role := by
    dsimp only [score,role,SelectedArena.roleBase,SelectedArena.placementBase]; omega
  have roleEnd : role ≤ SelectedFinish.stop X term stride := by
    unfold SelectedFinish.stop SelectedFinish.rowStart SelectedFinish.countStart SelectedArena.endAddr; omega
  have roleBefore : role ≤ slotStart :=
    roleEnd.trans (retainedBound.trans ((Nat.add_le_add_left size start).trans startToSlot))
  exact ⟨arityEq,rfl,levelFit,rowRoom,rows,pitch,scoreLow.trans scoreRole.le,roleBefore,
    (header old) ▸ headerBeforeTable old 3,slotBefore,(header next).ge,scoreLow,scoreRole.trans_le roleBefore,
    (header old) ▸ oldRoom.le,(header next) ▸ nextRoom.le⟩

end CompressorRecords.ShrinkSlotCalendar

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSurvivingOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Operands of the four surviving-role visits

The planner computes the address of the chosen layout from the old level
header. The native worker loads the layout at this address on each call.
All reads made while preparing the packet lie below table zero, including
the pointer to the width rectangle in table two.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSurvivingOperands

open BurstRAM Compression BlockPlanner PhaseRecipe DescriptorSpace ShrinkBlockInputs ShrinkSliceSweep
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (inc : IncidenceDirectory w) (start : ℕ)
variable (sel : SelectedScore.Selection B X) (width : ℕ)
variable (pub : Fin 5 → Word w) (st : Word w) (m : Memory w)
local notation "F" => BlockProgram.geometry B
local notation "origin" => BlockProgram.arena B i.val 0
local notation "widthArena" => BlockProgram.arena B i.val 2
local notation "chosen" => selectedInputs B F i origin
local notation "heads" => BlockSlices.survivingHeads B F i origin widthArena
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "step" => (10 : Word w)
local notation "score" => (SelectedArena.origin X term step + 2 : ℕ)
local notation "bank" => ShrinkOutput.splitBank (b := b i) X B.shrink sel term
  (Fin.val step) (SelectedArena.roleBase X term step) width
local notation "abs" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X start) w

/-- The published scalar and table cells supply the exact stop and all eleven
native operands for each role. The support bound allows reuse after the AB
and surviving scans write in later tables. -/
theorem fields {L : Layout} {first : ℕ}
    (header : ShrinkHeaderReads.Header i X inc start L first m)
    (entry : LevelFields.Entry L first pub st m) (termRoom : ShrinkInput.termEnd X start 10 < 2 ^ w)
    (widthAfter : SelectedFinish.stop X term step ≤ width)
    (widthCell : m (levelStart L (first + i.val) + 62) = (width : Word w))
    (headerBelow : levelStart L (first + i.val) + 62 < start)
    (pitchLo : (pub 1 - 1).val < start) (D : ℕ → Prop) (pitchD : D (pub 1 - 1).val)
    (dataD : ∀ x, levelStart L 0 ≤ x → D x) (role : Fin 4) :
    let v := SurvivingNative.visits (slotTemplate i).subdivisions heads role
    (v.initial.eval pub st m = 0 ∧
      v.stop.eval pub st m = ((ShrinkOutput.motifCount X * (bank).subdiv role : ℕ) : Word w) ∧
      (fun j => (v.params j).eval pub st m) = SurvivingNative.params bank role abs (score : Word w)) ∧
      HeaderOperands.Supported (fun x => D x ∧ x < start) pub st m v := by
  intro v
  let R := fun x => D x ∧ x < start
  have firstLo := levelStart_mono L (Nat.zero_le (first+i.val))
  have startFit := (ScorePackets.start_le_term i X start termRoom).trans_lt (term).isLt
  have cell (n : ℕ) (hn : n ≤ 62) : R (levelStart L (first+i.val)+n) :=
    ⟨dataD _ (firstLo.trans (Nat.le_add_right ..)),by omega⟩
  have pitch : R (pub 1 - 1).val := ⟨pitchD,pitchLo⟩
  have ten : 10 < 2 ^ w := by have := header.room; omega
  obtain ⟨read,support⟩ := SelectedTailPackets.header_values B i X inc start pub st m header entry
    termRoom ten R pitch (fun n hn => cell n (by omega))
  have absolute := (ShrinkBundlePlan.head_values X (header.reads B entry)).absoluteCD
  have widthEq := ShrinkOutput.width_at_eq i X term step width widthAfter
  have widthValue : (widthArena).eval pub st m = (width : Word w) :=
    (LevelFields.eval_scalar entry i.val 62 (by omega)).trans widthCell
  have motifEq : ShrinkOutput.motifCount X = SelectedArena.motifs X := ShrinkTermRecipe.count_card X
  have scoreValue : (SelectedPlan.layoutCell chosen).eval pub st m = (score : Word w) := by
    change (SelectedPlan.scoreBase chosen).eval pub st m + 2 = _
    rw [SelectedPlan.score_head chosen X _ inc term pub st m read,Nat.cast_add,Nat.cast_ofNat]
    rfl
  have intervalValue : (heads).intervalBase.eval pub st m = ((bank).widthEnd : Word w) := by
    change (widthArena).eval pub st m +
      (4*(chosen).oldSlots.eval pub st m)*(BlockSlices.subdivisionSum i : Word w) =
      ((ShrinkOutput.widthBase X (term).val (step).val (SelectedArena.roleBase X term step) width +
        (DemandRAM.absoluteCount X*4)*BlockSlices.subdivisionSum i : ℕ) : Word w)
    rw [widthValue,widthEq,read.slots,DemandRAM.count_eq X]
    push_cast
    ring
  constructor
  · apply SurvivingNative.visit_fields bank heads role pub st abs (score : Word w) m
    · exact read.motifs.trans (congrArg (fun n : ℕ => (n : Word w)) motifEq.symm)
    · exact read.term.trans (Fin.cast_val_eq_self _).symm
    · exact (Fin.cast_val_eq_self _).symm
    · exact absolute
    · exact scoreValue
    · rfl
    · exact widthValue.trans (congrArg (fun n : ℕ => (n : Word w)) widthEq.symm)
    · exact intervalValue
  · let safe := Expr.ReadsFrom R pub st m
    have widthRead : safe widthArena :=
      GreedyVisit.scalar_support R L first i.val 62 entry pitch (cell 62 le_rfl) (by omega)
    have absStage := ShrinkBundlePackets.expr_reads B i header entry R pitch
      (fun n hn => cell n (by omega)) .absolute
    have cdStage := ShrinkBundlePackets.expr_reads B i header entry R pitch
      (fun n hn => cell n (by omega)) .motifPrefix
    have absRead : safe (heads).absolute := ⟨absStage.params (4 : Fin 7),cdStage.stop⟩
    have layoutRead : safe (heads).layout := ⟨⟨support.term,support.motifs,trivial⟩,trivial⟩
    have intervalRead : safe (heads).intervalBase := ⟨widthRead,⟨trivial,support.slots⟩,trivial⟩
    refine ⟨trivial,⟨support.motifs,trivial⟩,?_⟩
    intro j
    change Fin 11 at j
    fin_cases j
    exacts [True.intro,True.intro,support.term,True.intro,absRead,layoutRead,True.intro,widthRead,
      True.intro,intervalRead,True.intro]

end CompressorRecords.ShrinkSurvivingOperands

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSurvivingPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four surviving-width packets in a shrinking block

Each role's native worker reads the chosen bit at the common score address,
the absolute arc ID and the two term words. It writes the balanced subdivision
width and its interval references in table two. The four chronological packets
retain the original reports and start in the memory produced by the AB scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SurvivingPackets

open BurstRAM Compression PhaseRecipe BlockPlanner DescriptorSpace Schedule SourceTransport
open ShrinkSliceSweep ShrinkBlockInputs SurvivingNative
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run (scanned)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ScheduledRates (useFixedFuel)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockSlices (expr_agree)

variable {w n A : ℕ} {L : Layout} {D : ℕ → Prop} {pub : Fin 5 → Word w} {st : Word w}

/-- The finite native traces feed the actual header-driven visits. Shortening
the per-call clock to the worker's instruction count preserves every report. -/
theorem raw_walk (heads : Heads) (T : Allocation w n A) (abs layout : Word w) (cut : ℕ) (ref : Memory w)
    (fit : T.Fits) (low : levelStart L 0 ≤ cut) (writesAbove : cut ≤ T.widthBase)
    (readsAbove : ∀ x, readRegion T abs layout x → levelStart L 0 ≤ x)
    (values : Evaluated heads T abs layout cut ref D pub st)
    {f : ℕ} {width : Allocation.Id n → ℕ} {js : List (Fin 4)} {mem out : Memory w} {batches : List (List (Report w))}
    (raw : SurvivingPass.Roles T width (fun t ↦ program T t abs layout) (fun _ ↦ f)
      (fun t ↦ Site T t abs layout) js mem out batches) (same : Agree (· < cut) ref mem) :
    SourceWalk (fun v cur rs ↦ ∃ bits,
      HeaderPacket.Run L pub st v cur rs workerFuel bits ∧ HeaderOperands.Supported D pub st cur v)
      (js.map (SurvivingNative.visits T.subdiv heads)) mem batches.flatten := by
  induction raw with
  | nil => exact .done _
  | @cons t ts mem out rs batches run _ ih =>
    let v := SurvivingNative.visits T.subdiv heads t
    let data := params T t abs layout
    let M := program T t abs layout
    let N := n*T.subdiv t
    have actual : runSegment M workerFuel (some 0) mem (List.replicate N []) = some rs :=
      useFixedFuel M (fun m i ↦ ⟨_,(SurvivingNative.native data i m).1⟩) run.executed
    have inc (m : Memory w) (i : Word w) (r : Report w)
        (he : execute M workerFuel (M.start i) m [] = some r) : r.result = some (i+1) :=
      (congrArg Report.result (Option.some.inj (he.symm.trans (SurvivingNative.native data i m).1))).trans
        (SurvivingNative.native data i m).2.1
    have scan : StageFrame.Scanned 0 N rs := by simpa only [Nat.zero_add] using scanned inc mem 0 N rs actual
    obtain ⟨eval,supported⟩ := values t
    have start := expr_agree v.initial D cut mem supported.initial same
    have stop := expr_agree v.stop D cut mem supported.stop same
    have args (j) := expr_agree (v.params j) D cut mem (supported.params j) same
    have eqStart := start.1.symm.trans eval.1
    have eqStop := stop.1.symm.trans eval.2.1
    have eqArgs : (fun j ↦ (v.params j).eval pub st mem) = data :=
      (funext fun j ↦ (args j).1.symm).trans eval.2.2
    obtain ⟨rd,wr⟩ := run.toSegment.footprint (fun r (h : Site T t abs layout r) ↦ ⟨h.reads,h.writes⟩)
    have later (x : ℕ) (hx : writeRegion T t x) : cut ≤ x := by
      obtain ⟨i,inside⟩ := hx
      exact le_of_not_gt (fun h ↦ inside (T.rowOutside fit (i,t) x (.inl (h.trans_le writesAbove))))
    have agree : Agree (· < cut) ref (after mem (eventLog rs)) := fun x hx ↦
      (same x hx).trans (after_outside mem wr (fun h ↦ (later x h).not_gt hx)).symm
    refine .next ⟨List.replicate N [],⟨Nat.zero_lt_succ _,?_,?_,fun a b ha ↦ readsAbove _ (rd a b ha),
      fun a b ha ↦ low.trans (later _ (wr a b ha))⟩,⟨start.2,stop.2,fun j ↦ (args j).2⟩⟩ (ih agree)
    · change runSegment (v.worker.table.instantiate w (fun j ↦ (v.params j).eval pub st mem)).program
        workerFuel (some (v.initial.eval pub st mem)) mem (List.replicate N []) = _
      rw [eqStart,eqArgs]
      exact actual
    · change SourceOnline.Progress (v.stop.eval pub st mem) (v.initial.eval pub st mem) rs
      rw [eqStop,eqStart]; exact scan.toProgress (count_fit T fit t)

section Physical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (inc : IncidenceDirectory w)
variable (base : Word w) (positions blocks round : ℕ)

local notation "scr" => BlockProgram.script B
local notation "geom" => BlockProgram.geometry B
local notation "lay" => BlockProgram.layout B base.val positions blocks
local notation "ports" => Workspace.ports (Schedule.arity (Script.catalog (BlockProgram.script B))) base
local notation "public" => Schedule.Ports.data ports
local notation "blockStart" => (S.steps+1)*round
local notation "cur" => blockStart+i.val
local notation "state" => (levelStart lay blockStart : Word w)
local notation "cut" => tableBase lay cur (0 : Fin 6)
local notation "ab" => tableBase lay cur (1 : Fin 6)
local notation "width" => tableBase lay cur (2 : Fin 6)
local notation "slots" => tableBase lay cur (3 : Fin 6)
local notation "term" => ShrinkInput.termHead (w := w) X cut
local notation "stride" => (10 : Word w)
local notation "oldRole" => SelectedArena.roleBase X term stride
local notation "layoutAddr" => ShrinkOutput.layoutWord X term stride
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X cut) w
local notation "heads" => BlockSlices.survivingHeads B geom i (BlockProgram.arena B i.val 0) (BlockProgram.arena B i.val 2)
local notation "high" => levelStart lay 0
local notation "data" => Window.operandRegion scr lay base
local notation "V" => BlockSlices.surviving B geom i (BlockProgram.arena B i.val 0) (BlockProgram.arena B i.val 2)

private theorem absolute_low (start : ℕ) (room : ShrinkInput.termEnd X start 10 < 2^w) :
    start ≤ (ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X start) w).val := by
  let z := ShrinkInput.plan X start
  obtain ⟨hg,hp,_,hw⟩ := ShrinkInput.range_bounds X start
  have rect : z.rectangleSize = 2*(z.B*z.Q) := Nat.mul_assoc ..
  have startRank : start ≤ z.origin := hg.trans hp
  have lo : z.origin ≤ z.gathered := by unfold ShrinkRankSpace.Shape.gathered ShrinkRankSpace.Shape.ids ShrinkRankSpace.Shape.counts; omega
  have stop : z.stop ≤ ShrinkInput.stop X start := hw
  change z.gathered+z.rectangleSize+z.A ≤ _ at stop
  rw [rect] at stop
  unfold ShrinkInput.termEnd at room
  change start ≤ (z.gathered+z.B*z.Q)%(2^w)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

variable (sel : SelectedScore.Selection B X) {δ : ℝ} (ready : ShrinkMotif.Ready (2^(a i)) (Shrink.colors (a i)) (2^(b i)) δ)

local notation "alloc" => ShrinkOutput.splitBank (b := b i) X B.shrink sel term (Fin.val stride) oldRole width
local notation "win" => window B i

set_option maxHeartbeats 1200000 in
/-- Package the four actual surviving segments of the chosen `withAB` run.
Their source memory starts after its AB reports and ends at the exact width
memory consumed by the following ordered-slot construction. -/
theorem group (ref mem : Memory w) (srcFuel onlineCap : ℕ) (r : ShrinkOutput.TablesRun w)
    (complete : ShrinkOutput.CompleteTables B i X ready sel term stride ids cut
      (BlockSlices.abInputs i (BlockProgram.arena B i.val 0) (BlockProgram.arena B i.val 1)) public state ref
      ab width slots srcFuel mem r)
    (live : round < blocks) (capacity : X.positions ≤ positions) (room : endAddress lay < 2^w)
    (header : ShrinkHeaderReads.Header i X inc cut lay blockStart mem)
    (widthHead : mem (levelStart lay cur+62) = (width : Word w))
    (total : mem (ports).rows.val = (directoryRows lay : Word w))
    (pitch : mem ((ports).directory-1).val = (levelWords lay : Word w))
    (clock : SourceOnline.scanCap scr workerFuel ≤ onlineCap) :
    ∃ ps : List (SourceOnline.Packet scr w), SourceOnline.Group scr lay base onlineCap
      ((scr).initial.length+round*(scr).block.length+(win).before.length) (directoryRows lay) (r.postAB mem) ps ∧
      ps.map (fun p ↦ p.stage.phase) = (win).indices ∧ ps.flatMap SourceWalk.Packet.reports = r.remainder.widthRows.flatten ∧
      SourceOnline.post (r.postAB mem) ps = r.remainder.postWidths := by
  have boundary := ShrinkSlotCalendar.physical_boundary B i X base positions blocks round live capacity room
  have size : X.positions*ShrinkLevelSpace.tableFactor S ≤ tableWords lay := by
    have degree : 2^(a i) ≤ slotDegree S :=
      (Finset.le_sup (f := fun j : Fin (S.steps+1) ↦ 2^S.degreeExponent j) (Finset.mem_univ i.castSucc)).trans
        (le_max_right ..)
    have hc : ShrinkLevelSpace.tableFactor S ≤ BlockProgram.fieldCount B :=
      (le_max_left ..).trans (Nat.le_add_right ..)
    change _ ≤ positions*slotDegree S*BlockProgram.fieldCount B
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul capacity (hc.trans (Nat.le_mul_of_pos_left _ ((Nat.two_pow_pos _).trans_le degree)))
  have ends := ShrinkLevelSpace.packed_ends S i X cut ab width slots w
  have cutToWidth := tableEnd_le_tableBase lay cur (show (0 : Fin 6) < 2 by decide)
  have widthToSlots := tableEnd_le_tableBase lay cur (show (2 : Fin 6) < 3 by decide)
  have startToAB := tableEnd_le_tableBase lay cur (show (0 : Fin 6) < 1 by decide)
  have headBefore : levelStart lay cur+62 < cut := by
    change _ < levelStart lay cur+66+6*slotCapacity lay+0*tableWords lay
    omega
  have hcut : high ≤ cut := (levelStart_mono lay (Nat.zero_le cur)).trans (by omega)
  have slotRoom : slots < 2^w := by
    have nxt : levelStart lay (cur+1)+66 ≤ 2^w := by
      rw [Nat.add_assoc]; exact boundary.nextFits
    have e := tableEnd_le_nextLevel lay cur (3 : Fin 6)
    omega
  have termFit : ShrinkInput.termEnd X cut 10 < 2^w := ends.2.1.trans_lt (by omega)
  have early : SelectedFinish.stop X term stride ≤ width := ends.2.2.1.trans
    ((Nat.add_le_add_left size cut).trans cutToWidth)
  have baseEq : (alloc).widthBase = width := ShrinkOutput.width_at_eq i X term stride width early
  have last : (alloc).last ≤ slots := by
    change ShrinkOutput.slotsBase X (alloc).widthBase (ShrinkSlots.levelShape (b := b i) X) ≤ _
    rw [baseEq]
    exact ends.2.2.2.2.2.1.trans ((Nat.add_le_add_left size width).trans widthToSlots)
  have ten : (10 : ℕ) < 2^w := by have hh := header.room; omega
  have allocationFits : (alloc).Fits := ⟨(Nat.mod_eq_of_lt ten).ge, le_max_left .., ready.count_pos,
    last.trans_lt slotRoom,by omega⟩
  have entry : LevelFields.Entry lay blockStart public state mem := ⟨rfl,pitch⟩
  have supported : Evaluated heads alloc ids layoutAddr cut mem data public state := fun t ↦
    ShrinkSurvivingOperands.fields B i X inc cut sel width public state mem header entry termFit early widthHead
      headBefore (boundary.pitchBefore.trans_le hcut) data (.inr (.inl rfl)) (fun _ h ↦ .inr (.inr h)) t
  have highRead (x : ℕ) (hx : readRegion alloc ids layoutAddr x) : high ≤ x := by
    rcases hx with rfl | ⟨lo,_⟩ | ⟨j,lo,_⟩
    · have hv := Nat.mod_eq_of_lt (boundary.scoreBefore.trans slotRoom)
      exact (show (layoutAddr).val = _ from hv) ▸ boundary.scoreHigh
    · exact hcut.trans ((absolute_low i X cut termFit).trans lo)
    · exact hcut.trans ((ScorePackets.start_le_term i X cut termFit).trans ((Nat.le_add_right ..).trans lo))
  have agree : Agree (· < cut) mem (r.postAB mem) := fun x hx ↦ (complete.abFrame x (.inl (by omega))).symm
  have ww := raw_walk heads alloc ids layoutAddr cut mem allocationFits hcut (by rw [baseEq]; omega)
    highRead supported complete.remainder.sweep agree
  have raw : SourceWalk (Window.Raw (A := scr) lay base round workerFuel) V (r.postAB mem) r.remainder.widthRows.flatten := by
    have lift {js : List BlockPlanner.Visit} {mm : Memory w} {xs : List (Report w)}
        (walk : SourceWalk (fun v m rs ↦ ∃ bits, HeaderPacket.Run lay public state v m rs workerFuel bits ∧
          HeaderOperands.Supported data public state m v) js mm xs) :
        SourceWalk (Window.Raw (A := scr) lay base round workerFuel) js mm xs := by
      induction walk with
      | done => exact .done _
      | next hd _ ih => obtain ⟨bs,rn,ok⟩ := hd; exact .next ⟨workerFuel,bs,le_rfl,rn,ok⟩ ih
    exact lift ww
  have rowEq := (agree _ (boundary.rowsBefore.trans_le hcut)).symm.trans total
  have pitchEq := (agree _ (boundary.pitchBefore.trans_le hcut)).symm.trans pitch
  have ord (j : Fin (V).length) : Window.ordinal (A := scr) round ((win).index j) < directoryRows lay := by
    rw [(win).ordinal_index]
    have hr := boundary.blockRoom
    rw [Nat.succ_mul] at hr
    have hi := ((win).position j).isLt
    omega
  have clocks (j : Fin (scr).size) :
      ((scr).plan.recipes j).2.code.length+1+2*Online.N (scr).size (scr).size+5 ≤ onlineCap ∧
      workerFuel+3+4*(((scr).catalog j).params+1)+2*Online.N (scr).size (scr).size+5 ≤ onlineCap := by
    have rc := Finset.le_sup (f := fun j : Fin (scr).size ↦ ((scr).plan.recipes j).2.code.length+1+
      2*Online.N (scr).size (scr).size+5) (Finset.mem_univ j)
    have ar := params_le_arity (scr).catalog j
    unfold SourceOnline.scanCap at clock
    exact ⟨rc.trans ((le_max_left ..).trans clock),by omega⟩
  obtain ⟨ps,hgroup,hids,hrs⟩ := (win).group lay base round rfl rfl boundary.fits onlineCap workerFuel
    (r.postAB mem) r.remainder.widthRows.flatten raw rowEq pitchEq ord (fun j _ ↦ (clocks j).1) (fun j _ ↦ (clocks j).2)
  refine ⟨ps,hgroup,hids,hrs,?_⟩
  rw [SourceOnline.post,hrs]
  exact complete.remainder.sweep.replay

end Physical
end CompressorRecords.SurvivingPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four post-selection groups of a physical shrinking substep

On each admitted branch the hidden/map directory visits precede the AB
intervals, the four surviving-role scans and the ordered-slot/copy visits.
The AB and surviving packets use the actual reports of the same three-table
construction. The final memory carries the new canonical incidence directory
and all old-level data read by the backward traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScheduledShrink

open BurstRAM Compression ShrinkBlockInputs DescriptorSpace SourceOnline BlockPlanner ShrinkOutput
open SlotLevel ShrinkSlots ShrinkSliceSweep
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks round : ℕ)
local notation "prog" => BlockProgram.script B
local notation "space" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (Schedule.arity (Script.catalog prog)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first₀" => Script.levelsPerBlock prog * round
local notation "old₀" => first₀+i.val
local notation "next₀" => old₀+1
local notation "tab" => (fun j : Fin 6 => tableBase space old₀ j)
local notation "st₀" => (levelStart space first₀ : Word w)
local notation "abs₀" => ShrinkResidentPackets.absoluteWord (w := w) X (tab 0)
local notation "T" => packedIncidence space w old₀ (DemandRAM.oldCount X)
local notation "sh" => levelShape (b := b i) X
local notation "headWords" => PortRefresh.TraversalHeaders.HeadBank space
local notation "I" => BlockSlices.abInputs i (BlockProgram.arena B i.val 0) (BlockProgram.arena B i.val 1)
local notation "part₆" => BlockSlices.abWindow B i
local notation "part₇" => SurvivingPackets.window B i
local notation "part₈" => BlockGroups.shrink B i 8

private theorem offset_succ {j : ℕ} (hj : j+1 < 12) :
    (BlockGroups.shrink B i ⟨j+1,hj⟩).before.length =
    (BlockGroups.shrink B i ⟨j,by omega⟩).before.length+
      ((BlockGroups.parts B i)[j]'(by change j < 12; omega)).length := by
  rw [BlockGroups.shrink_offset,BlockGroups.shrink_offset]
  simp only [List.take_succ_eq_append_getElem (show j < (BlockGroups.parts B i).length by change j < 12; omega),
    List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append,Nat.add_assoc]

set_option maxHeartbeats 2600000 in
theorem output_oai (fuel cap : ℕ) {initial : Memory w} (p : ShrinkBranch.Prefix X T (tab 0) fuel initial)
    (v : ShrinkBranch.Selected B X T (tab 0) 10 (B.shrink.selectorBits : Word w) fuel initial p sel)
    (hp : ShrinkBranch.PrefixFits B X T (tab 0) 10 fuel)
    (header : ShrinkHeaderReads.Header i X T (tab 0) space first₀ v.beforeOutput)
    (oldHeads : headWords old₀ (DemandRAM.oldCount X) v.beforeOutput)
    (nextHeads : headWords next₀ (actualCount sh) v.beforeOutput)
    (rows : v.beforeOutput (pt).rows.val = (directoryRows space : Word w))
    (pitch : v.beforeOutput ((pt).directory-1).val = (levelWords space : Word w))
    (live : round < blocks) (sites : X.positions ≤ positions) (room : endAddress space < 2^w)
    (arithmetic : TableArithmetic B i X w) (clock : scanCap prog 95 ≤ cap) :
    ∃ ps₅ ps₆ ps₇ ps₈ r, Output B i X sel base positions blocks round cap v.beforeOutput ps₅ ps₆ ps₇ ps₈ r := by
  have clockAt (n : ℕ) (hn : n ≤ 95) : scanCap prog n ≤ cap := by unfold scanCap at *; omega
  have sourceCap : 95 ≤ cap := by unfold scanCap at clock; omega
  obtain ⟨ps₅,res⟩ := residents B i X sel base positions blocks round fuel cap p v hp header oldHeads nextHeads
    rows pitch sites room live (clockAt 40 (by decide))
  let m := post v.beforeOutput ps₅
  obtain ⟨r,native,abArgs⟩ := withAB_physical B i X base positions blocks round T m (S.shrink i) sel
    live sites room arithmetic res.header res.pitch (res.oldHeads.tables (1 : Fin 6)) res.tables cap sourceCap
    (lt_of_lt_of_le (by decide : SurvivingNative.ops.length < 95) sourceCap)
  have entry : LevelFields.Entry space first₀ pub st₀ m := ⟨rfl,res.pitch⟩
  obtain ⟨ps₆,logs₆,g₆,ids₆,_⟩ := BlockSlices.build_packets_of_run B i X base positions blocks round
    m live sites room arithmetic.widthRoom res.rows res.pitch (res.header.reads B entry)
    (res.oldHeads.tables (1 : Fin 6)) res.tables.demand m cap r.intersections abArgs native.abRun cap clock
  have post₆ : post m ps₆ = r.postAB m := by rw [post,logs₆]; rfl
  obtain ⟨ps₇,g₇,ids₇,logs₇,post₇⟩ := SurvivingPackets.group B i X T base positions blocks round sel
    (S.shrink i) m m cap cap r native live sites room res.header (res.oldHeads.tables (2 : Fin 6))
    res.rows res.pitch (clockAt _ (by decide))
  obtain ⟨ps₈,g₈,ids₈,logs₈,incidence,_⟩ := ShrinkSlotCalendar.physical_group B i X base positions blocks round
    T sel abs₀ I m m cap r live sites room res.rows res.pitch res.header (DemandRAM.oldCount X)
    res.oldHeads res.nextHeads res.tables native cap (clockAt 49 (by decide))
  have abLength : ps₆.length = ((BlockGroups.parts B i)[6]'(by change 6 < 12; decide)).length := by
    change ps₆.length = (BlockSlices.intersections i (BlockProgram.arena B i.val 0) (BlockProgram.arena B i.val 1)).length
    simpa only [List.length_map,Window.indices,List.length_ofFn] using congrArg List.length ids₆
  have widthLength : ps₇.length = ((BlockGroups.parts B i)[7]'(by change 7 < 12; decide)).length := by
    change ps₇.length = (BlockSlices.surviving B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0) (BlockProgram.arena B i.val 2)).length
    simpa only [List.length_map,Window.indices,List.length_ofFn] using congrArg List.length ids₇
  have e₆ := BlockSlices.abWindow_offset B i
  have e₇ : (part₇).before.length = (part₆).before.length+ps₆.length := by rw [abLength]; exact offset_succ B i (j := 6) (by decide)
  have e₈ : (part₈).before.length = (part₇).before.length+ps₇.length := by rw [widthLength]; exact offset_succ B i (j := 7) (by decide)
  have g₅₆ := res.group.append (show Group prog space base cap
      ((prog).initial.length+round*(prog).block.length+(BlockIndex.earlier B i).length+36+ps₅.length)
      (directoryRows space) m ps₆ by convert g₆ using 1; rw [e₆,res.length]; omega)
  have after₆ : post v.beforeOutput (ps₅++ps₆) = r.postAB m := (post_append ..).trans post₆
  have g₅₆₇ := g₅₆.append (show Group prog space base cap
      ((prog).initial.length+round*(prog).block.length+(BlockIndex.earlier B i).length+36+(ps₅++ps₆).length)
      (directoryRows space) (post v.beforeOutput (ps₅++ps₆)) ps₇ by
    rw [after₆]; convert g₇ using 1
    rw [List.length_append,res.length,e₇,e₆]; omega)
  have after₇ : post v.beforeOutput ((ps₅++ps₆)++ps₇) = r.remainder.postWidths := by
    rw [post_append,after₆,post₇]
  have all := g₅₆₇.append (show Group prog space base cap
      ((prog).initial.length+round*(prog).block.length+(BlockIndex.earlier B i).length+36+((ps₅++ps₆)++ps₇).length)
      (directoryRows space) (post v.beforeOutput ((ps₅++ps₆)++ps₇)) ps₈ by
    rw [after₇]; convert g₈ using 1
    rw [List.length_append,List.length_append,res.length,e₈,e₇,e₆]; omega)
  refine ⟨ps₅,ps₆,ps₇,ps₈,r,res,native,logs₆,logs₇,logs₈,all,?_,after₇,?_⟩
  · simp only [List.map_append,res.indices,ids₆,ids₇,ids₈]
  · rw [post_append,after₇]
    exact scheduled_readbacks B i X sel base positions blocks round T I m m cap r ps₈ live sites room res.tables
      ⟨res.published,res.directories⟩ native logs₈ incidence

end CompressorRecords.ScheduledShrink

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.output_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.output_oai.{u_1}
