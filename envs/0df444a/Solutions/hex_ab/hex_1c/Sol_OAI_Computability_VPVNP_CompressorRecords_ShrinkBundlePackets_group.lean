-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.group
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:29:13.399675+00:00
-- url     : https://prove2.me/submissions/8202812d-c38d-4085-8269-c49b6c6eaabb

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
import Theorems.hex_b0.hex_65.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockProgram_directory_rows
import Theorems.hex_7e.hex_f0.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkBundlePlan_Scheduled_width_footprints
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004
import Definitions.hex_ec.hex_0f.Def_OAIQ684E005
import Definitions.hex_4d.hex_a3.Def_OAIQ684E006
import Definitions.hex_67.hex_ad.Def_OAIQ684E007
import Definitions.hex_78.hex_47.Def_OAIQ684E008
import Definitions.hex_bb.hex_ed.Def_OAIQ684E010
import Definitions.hex_12.hex_2a.Def_OAIQ684E011
import Definitions.hex_81.hex_88.Def_OAIQ684E012
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016
import Definitions.hex_91.hex_20.Def_OAIQ684E029
import Definitions.hex_12.hex_af.Def_OAIQ684E030
import Definitions.hex_65.hex_79.Def_OAIQ684E031
import Theorems.hex_1a.hex_59.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkInput_Run_preparation_footprints

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleKeyTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing keys for every thick-wire and motif bundle

The preimage table has two consecutive sets of bundle rows. Each set has
a fixed number of live entries per row. The key table uses the same stride
as the ID table, so the rank scan reads its row and offset directly.
Successive runs of the three-probe worker share their external memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleKeys

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression

variable {w : ℕ}

/-- In each bundle, the thick-wire row and the motif row account for every
color-mask and slot-label combination exactly once. -/
theorem bundle_row_lengths_add {d c : ℕ} (hc : 2 ≤ c) :
    2 ^ c * d / 4 + PackingData.pieceCount d c = 2 ^ c * d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h : 2 ^ (2 + k) * d = 4 * (2 ^ k * d) := by rw [pow_add]; ring
  simp only [PackingData.pieceCount, h]
  omega

/-- Both gather scans together read exactly the old physical arc count. -/
theorem bundle_rows_total (n a g : ℕ) :
    numBundles n a g * (2 ^ Shrink.colors a * 2 ^ a / 4) +
        numBundles n a g * PackingData.pieceCount (2 ^ a) (Shrink.colors a) =
      (n * 2 ^ (packingLaneBits a g)) * 2 ^ a := by
  have hc : 2 ≤ Shrink.colors a := by
    have hp := Nat.two_pow_pos a
    unfold Shrink.colors
    omega
  rw [← Nat.mul_add, bundle_row_lengths_add hc]
  simp only [numBundles, packingLaneBits, Shrink.J, Shrink.colors, pow_add]
  ring

end CompressorRecords.BundleKeys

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

namespace SourceWalk

theorem packets {w : ℕ} {J : Type*} {source : J → Memory w → List (Report w) → Prop}
    {js : List J} {m : Memory w} {rs : List (Report w)} (h : SourceWalk source js m rs) :
    ∃ ps : List (Packet J w), ps.map Packet.stage = js ∧ ps.flatMap Packet.reports = rs ∧ Chronological source m ps := by
  induction h with
  | done => exact ⟨[],rfl,rfl,trivial⟩
  | @next j js m xs ys hx _ ih =>
    obtain ⟨ps,hjs,hrs,hchron⟩ := ih
    refine ⟨⟨j,m,xs⟩::ps,?_,?_,rfl,hx,hchron⟩
    · simp only [List.map_cons,hjs]
    · simp only [List.flatMap_cons,hrs]

end SourceWalk
end CompressorRecords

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

theorem SourceWalk.mapAt {J K : Type*} {w : ℕ} {source : J → Memory w → List (Report w) → Prop}
    {dest : K → Memory w → List (Report w) → Prop} {js : List J} {m : Memory w} {rs : List (Report w)}
    (h : SourceWalk source js m rs) (labels : Fin js.length → K)
    (convert : ∀ i mem log, source js[i.val] mem log → dest (labels i) mem log) :
    SourceWalk dest (List.ofFn labels) m rs := by
  induction h with
  | done => simp only [List.length_nil,List.ofFn_zero]; exact .done _
  | @next j js m rs ts hhead _ ih =>
    rw [@List.ofFn_succ K js.length labels]
    exact .next (convert 0 m rs hhead) (ih _ (fun i mem log hs ↦ convert i.succ mem log hs))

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
local notation "S" => (Fintype.card X.Base * 2^(packingLaneBits a g) : ℕ)
local notation "Z" => ShrinkInput.plan X start
local notation "q" => ShrinkRankSpace.Shape.collectBank (ShrinkInput.plan X start) w
local notation "sh" => ShrinkInput.placementBank X T start
local notation "rankWord" => (Fin.ofNat (2^w) (ShrinkRankSpace.Shape.ranks (ShrinkInput.plan X start)))
local notation "W" => ShrinkInput.widthBase X start
local notation "scatter" => ShrinkWidthArena.scatterBank T q rankWord W
local notation "prefix" => ShrinkWidthArena.prefixBase X q W

variable (h : Reads X shape step origin pub state m start T)

include h in
theorem rank_banks (fit : (Z).stop < 2^w) :
    (fun i ↦ ev (classifyParams shape step a origin i)) = (Z).classifyBank T sh ∧
    (fun i ↦ ev (collectParams step a origin i)) = q ∧
    (fun i ↦ ev (gatherParams step a origin i)) = BundleGather.Fixed.parameters ((Z).gatheredTable w T) ∧
    (fun i ↦ ev (rankParams step a origin i)) =
      BundleGather.rankPublic q (Fin.ofNat _ (Z).key) (Fin.ofNat _ (Z).gathered) rankWord ∧
    (fun i ↦ ev (widthParams shape step a origin i)) = scatter := by
  have v := head_values X h
  have hz := (Z).values T sh Fintype.card_pos fit
  have stride : ev (.lit (cap a)) = Fin.ofNat (2^w) (q 4).val := by rw [hz.stride]; rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · funext i; fin_cases i
    · exact h.degree
    · exact h.residual
    · rfl
    · rfl
    · exact eval_bundles X h
    · exact h.incidence 3
    · exact v.placement 1
    · exact v.placement 0
    · exact v.placement 2
    · exact v.owner
    · exact v.key
  · funext i; fin_cases i
    · exact eval_slots X h
    · exact v.owner
    · exact v.bucketCount
    · exact v.counts
    · rfl
    · exact v.ids
  · funext i; fin_cases i
    · rfl
    · rfl
    · exact eval_bundles X h
    · exact stride
    · exact v.ids
    · exact v.key
    · exact v.gathered
  · funext i; fin_cases i
    · exact v.owner
    · exact v.key
    · exact v.gathered
    · rfl
    · exact v.counts
    · exact v.ranks
  · funext i; fin_cases i
    · exact v.owner
    · exact v.ranks
    · exact h.incidence 5
    · rfl
    · exact v.sorted

include h in
theorem absolute_bank : (fun i ↦ ev (absoluteParams step a origin i)) = absoluteBank Z w := by
  have v := head_values X h
  funext i; fin_cases i
  · exact v.owner
  · exact v.ranks
  · exact v.key
  · rfl
  · exact v.gathered
  · exact h.degree
  · exact h.residual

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

include h in
/-- Cursor bounds in native order. The first position scan includes every old
site. Each subsequent classification or scatter visits the old arcs, while
the two prefix scans visit the populated parts of the thick and CD rows. -/
theorem stop_counts :
    (visits shape step a origin).map (fun v ↦ ev v.stop) =
      List.map (fun j : ℕ ↦ (j : Word w)) [S,2*(Z).B,(Z).A,(Z).A,(Z).A,(Z).A,(Z).A,
        (Z).B*thickCount a,(Z).B*(Z).Q,(Z).B*(Z).Q,(Z).A] := by
  have v := head_values X h
  simp only [visits,List.map_cons,List.map_nil,ops,eval_sites X h,eval_slots X h,v.bucketCount,v.blockSize,
    eval_mul,eval_lit,eval_bundles X h,← Nat.cast_mul]

end Readback

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native sources for dense shrinking visits

Each stage indexes its worker in the block planner. The first ten stages
replay the placement, rank and width reports from the physical shrinking
run, starting in the memory left by the two greedy assignments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan.Scheduled

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr)

variable {a} {w g : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)

local notation "Z" => ShrinkInput.plan X start
local notation "q" => ShrinkRankSpace.Shape.collectBank (ShrinkInput.plan X start) w
local notation "rankWord" => (Fin.ofNat (2^w) (ShrinkRankSpace.Shape.ranks (ShrinkInput.plan X start)))
local notation "W" => ShrinkInput.widthBase X start

section Readback

variable {shape step origin start T} {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}
  (h : Reads X shape step origin pub state m start T)

include h in
theorem Stage.stop (j : Stage) :
    (j.visit shape step a origin).stop.eval pub state m = (j.limit X start : Word w) := by
  have e := congrArg (fun l : List (Word w) ↦ l[j.index.val]?) (stop_counts X h)
  cases j <;> exact Option.some.inj e

include h in
theorem Stage.operands (j : Stage) (fit : (Z).stop < 2^w) :
    (fun i ↦ ((j.visit shape step a origin).params i).eval pub state m) =
      j.bank X T start ∘ Fin.cast (j.params shape step a origin) := by
  obtain ⟨hc,hl,hg,hr,hw⟩ := rank_banks X h fit
  cases j with
  | positions => exact placement_bank X h
  | clear => funext i; exact (head_values X h).counts
  | classify => exact hc
  | collect => exact hl
  | gather => exact hg
  | rank => exact hr
  | scatter => exact hw
  | thickPrefix => exact prefix_bank X h false fit
  | motifPrefix => exact prefix_bank X h true fit
  | ab => exact ab_bank X h fit
  | absolute => exact absolute_bank X h

end Readback

variable {m : Memory w}

theorem preparation_post (r : ShrinkInput.Run X T start m) :
    after r.greedy.post (eventLog (preparationReports X T start r)) = r.post := by
  simp only [preparationReports,SourceWalk.after_append]
  rfl

/-- All ten deterministic report lists in their native chronological order. -/
theorem preparation_sources (r : ShrinkInput.Run X T start m) (fit : (Z).stop < 2^w) :
    SourceWalk (Source X T start shape step origin) preparationOrder r.greedy.post (preparationReports X T start r) := by
  classical
  have hQ := ((Z).scalarFits Fintype.card_pos fit).2.2.1
  have ht : thickCount a ≤ (Z).Q := by
    change 2^(Shrink.colors a)*2^a/4 ≤ 3*(2^(Shrink.colors a)*2^a)/4
    omega
  have thick := r.widths.prefixes.thick.executed
  have motif := r.widths.prefixes.motif.executed
  have thickSize : (ShrinkWidthArena.prefixBank X T q rankWord W false 0).val = thickCount a :=
    Nat.mod_eq_of_lt (ht.trans_lt hQ)
  have motifSize : (ShrinkWidthArena.prefixBank X T q rankWord W true 0).val = (Z).Q :=
    Nat.mod_eq_of_lt hQ
  rw [thickSize] at thick
  rw [motifSize] at motif
  have ranked := r.ranking.ranked.rank.executed
  rw [Nat.add_comm 1] at ranked
  simp only [preparationOrder,preparationReports,List.append_assoc]
  exact .next r.positions (.next r.ranking.clear (.next r.ranking.ranked.classify
    (.next r.ranking.ranked.append (.next r.ranking.ranked.gather (.next ranked
    (.next r.widths.scatter (.next thick (.next motif (.singleton r.widths.ab)))))))))

theorem source_paths {j : Stage} {rs : List (Report w)}
    (run : Source X T start shape step origin j m rs) :
    branchPaths rs = List.replicate (j.limit X start) [] :=
  ((runSegment_iff ..).mp run).2.2

theorem source_calls {j : Stage} {rs : List (Report w)}
    (run : Source X T start shape step origin j m rs) : rs.length = j.limit X start := by
  simpa [branchPaths] using congrArg List.length (source_paths shape step origin X T start run)

end CompressorRecords.ShrinkBundlePlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceWalkJoin
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Combining a native source walk with its per-stage certificates

When both walks contain a prescribed number of reports for each stage, their
boundaries coincide. Thus both properties hold at the same input memories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM

theorem StageFrame.Scanned.calls {w first stop : ℕ} {rs : List (Report w)}
    (h : StageFrame.Scanned first stop rs) : rs.length + first = stop := by
  induction h with
  | done => simp
  | next _ _ _ ih => rw [List.length_cons]; omega

namespace SourceWalk

variable {w : ℕ} {J : Type*} {src extra : J → Memory w → List (Report w) → Prop}

private theorem split_cons {i : J} {is : List J} {m : Memory w} {rs : List (Report w)}
    (walk : SourceWalk src (i::is) m rs) :
    ∃ xs ys, src i m xs ∧ SourceWalk src is (after m (eventLog xs)) ys ∧ rs = xs++ys := by
  cases walk with
  | next head tail => exact ⟨_,_,head,tail,rfl⟩

theorem and_of_counts (count : J → ℕ)
    (sourceCount : ∀ j m rs, src j m rs → rs.length = count j)
    (extraCount : ∀ j m rs, extra j m rs → rs.length = count j)
    {is : List J} {m : Memory w} {rs : List (Report w)}
    (source : SourceWalk src is m rs) (other : SourceWalk extra is m rs) :
    SourceWalk (fun j m rs ↦ src j m rs ∧ extra j m rs) is m rs := by
  induction source with
  | done => exact .done _
  | @next i is m xs ys h tail ih =>
    obtain ⟨xs',ys',h',rest,eqn⟩ := split_cons other
    obtain ⟨rfl,rfl⟩ := List.append_inj eqn ((sourceCount i m xs h).trans (extraCount i m xs' h').symm)
    exact .next ⟨h,h'⟩ (ih rest)

end SourceWalk
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleCertificates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native shrinking source packets with their cursor and data certificates -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan.Scheduled

open BurstRAM Compression PhaseRecipe ShrinkWidthFootprints

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : ShrinkInput.Run X T start m)

/-- The sources and their actual footprints have the same report boundaries
throughout the eleven workers, including both prefix scans. -/
theorem certified_sources (shape : DescriptorSpace.Shape) (step : ℕ) (origin : Expr) {abs : List (Report w)}
    (last : AbsoluteRun r abs) (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) (room : ShrinkInput.stop X start < 2^w) :
    SourceWalk (Certified X T start lo shape step origin) order r.greedy.post (preparationReports X T start r ++ abs) := by
  have fit := (ShrinkInput.range_bounds X start).2.2.2.trans_lt room
  have tail : SourceWalk (Source X T start shape step origin) [.absolute] r.post abs := .singleton last.native
  rw [← preparation_post X T start r] at tail
  have native := (preparation_sources shape step origin X T start r fit).append tail
  let cert (j : Stage) (_ : Memory w) (rs : List (Report w)) :=
    Checked (j.limit X start) (fun x ↦ lo ≤ x ∧ x < ShrinkInput.stop X start)
      (fun x ↦ start ≤ x ∧ x < ShrinkInput.stop X start) rs
  have hc : SourceWalk cert order r.greedy.post (preparationReports X T start r ++ abs) := by
    obtain ⟨sites,clear,cl,ap,ga,rk⟩ := r.preparation_footprints lo low room
    obtain ⟨sw,tp,cp,ab,ac⟩ := width_footprints r last lo (low 5) room
    simp only [preparationReports,order,preparationOrder,List.append_assoc,List.cons_append,List.nil_append]
    exact .next sites (.next clear (.next cl (.next ap (.next ga (.next rk (.next sw (.next tp
      (.next cp (.next ab (.singleton ac))))))))))
  apply SourceWalk.and_of_counts (Stage.limit X start) _ _ native hc
  · exact fun _ _ _ hs ↦ source_calls shape step origin X T start hs
  · exact fun _ _ _ hs ↦ hs.1.calls

end CompressorRecords.ShrinkBundlePlan.Scheduled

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

/-- Convert an actual stage's raw ordinal and address evidence to the packet
checked by the online source sequence. The controller prefix is below the
level base, so the read and write inclusions are sufficient for replay. -/
theorem Checked.ofScanned {readable writable : ℕ → Prop}
    (positiveFuel : 0 < p.stage.fuel)
    (recipeClock : (A.plan.recipes p.stage.phase).2.code.length+1+2*dispatch+5 ≤ cap)
    (dataClock : p.stage.fuel+3+4*((A.catalog p.stage.phase).params+1)+2*dispatch+5 ≤ cap)
    (start : p.stage.start = (first : Word w)) (stop : p.stage.stop = (N : Word w))
    (fit : N < 2^w) (shape : StageFrame.Scanned first N p.reports)
    (rd : Reads readable (eventLog p.reports)) (wr : Writes writable (eventLog p.reports))
    (readAt : ∀ x, readable x → levelStart L 0 ≤ x) (writeAt : ∀ x, writable x → levelStart L 0 ≤ x) :
    Checked A L cap p := by
  refine ⟨positiveFuel,recipeClock,dataClock,?_,fun a v h ↦ readAt _ (rd a v h),
    fun a v h ↦ writeAt _ (wr a v h)⟩
  rw [stop,start]
  exact shape.toProgress fit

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense shrinking packets at their global block-program ordinals

The window starts after the three header visits and six greedy visits of
the selected shrinking substep. Each packet uses the corresponding worker
table, physical bank and number of empty choice tapes from the native run.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBundlePackets

open BurstRAM BlockPlanner Compression ShrinkBundlePlan SourceOnline DescriptorSpace
open ShrinkBundlePlan.Scheduled (Stage)
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

local notation "A" => BlockProgram.script B

variable {g w : ℕ} (X : State (exponent i) (packingLaneBits (exponent i) g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "Z" => ShrinkInput.plan X start
local notation "worker" => Stage.visit (shape B) i.val (exponent i) (origin B i)

theorem runs (j : Fin stages.length) (mem : Memory w) (rs : List (Report w))
    (h : ShrinkBundlePlan.Scheduled.Source X T start (shape B) i.val (origin B i) stages[j.val] mem rs) :
    (visit B i X T start j).Runs mem rs := by
  unfold visit
  exact (SourceOnline.Visit.ofWorker_runs _ _ (congrArg BlockPlanner.Visit.worker (index_visit B i j)) _ _ _ _ _ mem rs).mpr h

/-- Runtime expressions for the global occurrence give the physical packet's
two cursors and operand bank, including the cast from the catalog arity. -/
theorem field_values (j : Fin stages.length) {pub : Fin 5 → Word w} {state : Word w} {mem : Memory w}
    (h : ShrinkBundlePlan.Reads X (shape B) i.val (origin B i) pub state mem start T) (fit : (Z).stop < 2^w) :
    let v := visit B i X T start j
    let raw := (A).visit (index B i j)
    raw.initial.eval pub state mem = v.start ∧ raw.stop.eval pub state mem = v.stop ∧
      ∀ u, (raw.params u).eval pub state mem = v.params u := by
  let s := stages[j.val]
  let raw := worker s
  have eq := index_visit B i j
  have hstart : raw.initial.eval pub state mem = 0 := by cases hs : s <;> simp only [raw,hs] <;> rfl
  have hstop := s.stop X h
  have operands := s.operands X h fit
  dsimp only
  refine ⟨(congrArg (fun z : BlockPlanner.Visit ↦ z.initial.eval pub state mem) eq).trans hstart,
    (congrArg (fun z : BlockPlanner.Visit ↦ z.stop.eval pub state mem) eq).trans hstop,?_⟩
  intro u
  have atParam {v z : BlockPlanner.Visit} (eqn : v = z) (n : Fin v.worker.params) :
      v.params n = z.params (Fin.cast (congrArg (fun x : BlockPlanner.Visit ↦ x.worker.params) eqn) n) := by
    subst z; rfl
  rw [atParam eq u]
  exact congrFun operands _

private theorem limit_fit (j : Stage) (fit : (Z).stop < 2^w) : j.limit X start < 2^w := by
  have scalars := (Z).scalarFits Fintype.card_pos fit
  have sum := BundleKeys.bundle_rows_total (Fintype.card X.Base) (exponent i) g
  change (Z).B*thickCount (exponent i)+(Z).B*(Z).Q = (Z).A at sum
  have hf := scalars.1
  have hb := scalars.2.1
  cases j <;> first
    | exact hf | exact hb | exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_lt hf
    | change (Z).B*thickCount (exponent i) < 2^w; omega | change (Z).B*(Z).Q < 2^w; omega

theorem visit_checked (L : DescriptorSpace.Layout) (j : Fin stages.length) (mem : Memory w) (rs : List (Report w))
    (fit : (Z).stop < 2^w) (before : levelStart L 0 ≤ start) {cap : ℕ}
    (clock : SourceOnline.scanCap A (maxFuel B i) ≤ cap)
    (cert : ShrinkBundlePlan.Scheduled.Certified X T start (levelStart L 0) (shape B) i.val (origin B i)
      stages[j.val] mem rs) :
    SourceOnline.Checked A L cap ⟨visit B i X T start j,mem,rs⟩ := by
  let stage := stages[j.val]
  let pkt : SourceWalk.Packet (SourceOnline.Visit A w) w := ⟨visit B i X T start j,mem,rs⟩
  have fuel : pkt.stage.fuel = (worker stage).worker.pcs-1 := rfl
  have positive : 0 < pkt.stage.fuel := by
    rw [fuel]; cases stage <;> change 0 < _ + 2 - 1 <;> omega
  have budget : pkt.stage.fuel ≤ maxFuel B i := Finset.le_sup (f := fun l : Fin stages.length ↦ (worker stages[l.val]).worker.pcs-1)
    (Finset.mem_univ j)
  obtain ⟨rc,dc⟩ := SourceOnline.scanCap_clocks (p := pkt) (maxFuel B i) budget clock
  exact SourceOnline.Checked.ofScanned (p := pkt) positive rc dc (first := 0) rfl rfl (limit_fit i X start stage fit)
    cert.2.1 cert.2.2.1 cert.2.2.2 (fun _ hx ↦ hx.1) (fun _ hx ↦ before.trans hx.1)

theorem checked_walk (L : DescriptorSpace.Layout) {cap : ℕ} (clock : SourceOnline.scanCap A (maxFuel B i) ≤ cap)
    {m : Memory w} (r : ShrinkInput.Run X T start m) {abs : List (Report w)} (last : AbsoluteRun r abs)
    (room : ShrinkInput.stop X start < 2^w) (low : ∀ c, levelStart L 0 ≤ (T.column c).val) :
    SourceWalk (fun v mem rs ↦ v.Runs mem rs ∧ SourceOnline.Checked A L cap ⟨v,mem,rs⟩ ∧
      SourceTransport.Writes (fun x ↦ start ≤ x ∧ x < ShrinkInput.stop X start) (eventLog rs))
      (List.ofFn (visit B i X T start)) r.greedy.post
      (ShrinkBundlePlan.Scheduled.preparationReports X T start r ++ abs) := by
  have raw := ShrinkBundlePlan.Scheduled.certified_sources r (shape B) i.val (origin B i) last (levelStart L 0) low room
  have before : levelStart L 0 ≤ start := (low 5).trans ((Nat.le_add_right ..).trans (r.greedy.old 5))
  have fit := (ShrinkInput.range_bounds X start).2.2.2.trans_lt room
  apply raw.mapAt
  intro j mem rs h
  exact ⟨runs B i X T start j mem rs h.1, visit_checked B i X T start L j mem rs fit before clock h,h.2.2.2⟩

private theorem packet_chain {script : Script} (L : DescriptorSpace.Layout) (cap low top : ℕ)
    (first raw : Memory w) (ps : List (SourceWalk.Packet (SourceOnline.Visit script w) w))
    (prior : ∀ j < low, raw j = first j)
    (chain : SourceWalk.Chronological (fun v mem rs ↦ v.Runs mem rs ∧
      SourceOnline.Checked script L cap ⟨v,mem,rs⟩ ∧ SourceTransport.Writes (fun j ↦ low ≤ j ∧ j < top) (eventLog rs))
      raw ps) :
    SourceWalk.Chronological SourceOnline.Visit.Runs raw ps ∧
      ∀ p ∈ ps, SourceOnline.Checked script L cap p ∧ ∀ j < low, p.input j = first j := by
  induction ps generalizing raw with
  | nil => exact ⟨trivial,by simp⟩
  | cons p ps ih =>
    obtain ⟨atEntry,⟨run,check,writes⟩,tail⟩ := chain
    have entry (j : ℕ) (hj : j < low) : p.input j = first j := (congrFun atEntry j).trans (prior j hj)
    have next (j : ℕ) (hj : j < low) : p.output j = first j :=
      (SourceTransport.after_outside p.input writes (by omega : ¬ (low ≤ j ∧ j < top))).trans (entry j hj)
    obtain ⟨chron,checked⟩ := ih p.output next tail
    refine ⟨⟨atEntry,run,chron⟩,?_⟩
    intro pkt hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨check,entry⟩
    · exact checked _ h

/-- All global packets run on consecutive data memories. Each packet retains
the physical header, row-count cell and pitch whenever they precede the arena. -/
theorem packets (L : DescriptorSpace.Layout) (cap : ℕ) (clock : SourceOnline.scanCap A (maxFuel B i) ≤ cap)
    {m : Memory w} (r : ShrinkInput.Run X T start m) (abs : List (Report w)) (last : AbsoluteRun r abs)
    (room : ShrinkInput.stop X start < 2^w) (low : ∀ c, levelStart L 0 ≤ (T.column c).val) :
    ∃ ps : List (SourceWalk.Packet (SourceOnline.Visit A w) w),
      ps.map SourceWalk.Packet.stage = List.ofFn (visit B i X T start) ∧
      ps.flatMap SourceWalk.Packet.reports = ShrinkBundlePlan.Scheduled.preparationReports X T start r ++ abs ∧
      SourceWalk.Chronological SourceOnline.Visit.Runs r.greedy.post ps ∧
      (∀ p ∈ ps, SourceOnline.Checked A L cap p ∧ ∀ j < start, p.input j = r.greedy.post j) ∧
      after r.greedy.post (eventLog (ps.flatMap SourceWalk.Packet.reports)) = after r.post (eventLog abs) := by
  obtain ⟨ps,order,logs,chain⟩ := (checked_walk B i X T start L clock r last room low).packets
  obtain ⟨chron,check⟩ := packet_chain L cap start (ShrinkInput.stop X start) r.greedy.post r.greedy.post ps
    (fun _ _ ↦ rfl) chain
  refine ⟨ps,order,logs,chron,check,?_⟩
  rw [logs,SourceWalk.after_append,ShrinkBundlePlan.Scheduled.preparation_post]

end CompressorRecords.ShrinkBundlePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGreedyHeaderValues
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

end CompressorRecords.ShrinkGreedyHeaderValues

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
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog (BlockProgram.script B))) base
local notation "first" => ((S.steps+1)*t)
local notation "st" => (levelStart L first : Word w)
local notation "H" => levelStart L 0
local notation "Pkt" => SourceWalk.Packet (SourceOnline.Visit script₀ w) w

/-- Read a dense visit's complete bank and launch its global worker at the
corresponding live directory row. -/
theorem prepared (j : Fin stages.length) (raw : Memory w) (rs : List (Report w))
    (header : ShrinkHeaderReads.Header i X T start L first raw)
    (rows : raw (pt).rows.val = (directoryRows L : Word w))
    (pitch : raw ((pt).directory-1).val = (levelWords L : Word w))
    (fit : (ShrinkInput.plan X start).stop < 2^w) (within : t < blocks) :
    SourceOnline.Prepared script₀ L base (startOrdinal B i t+j.val) (directoryRows L)
      ⟨visit B i X T start j,raw,rs⟩ := by
  let D := Window.operandRegion script₀ L base
  have lo : H ≤ levelStart L (first+i.val) := levelStart_mono L (Nat.zero_le _)
  have hfit : H < 2^w := lo.trans_lt ((Nat.le_add_right ..).trans_lt header.room)
  have entry : LevelFields.Entry L first (pt).data st raw := ⟨rfl,pitch⟩
  have values := field_values B i X T start j (header.reads B entry) fit
  have supp : HeaderOperands.Supported D (pt).data st raw ((script₀).visit (index B i j)) := by
    rw [index_visit]
    exact expr_reads B i header entry D (.inr (.inl rfl))
      (fun n _ ↦ .inr (.inr (lo.trans (Nat.le_add_right _ n)))) _
  let l := localIndex B i j
  let pos := (window B i).position l
  have live : (script₀).initial.length+t*(script₀).block.length+pos.val < directoryRows L := by
    rw [BlockProgram.directory_rows,(script₀).calendar_total]
    have h := Nat.mul_le_mul_right (script₀).block.length within
    rw [Nat.succ_mul] at h
    have hp := pos.isLt
    omega
  have ordinalEq : startOrdinal B i t+j.val = (script₀).initial.length+t*(script₀).block.length+pos.val :=
    Nat.add_assoc ..
  rw [ordinalEq]
  exact (window B i).prepared L base (BlockProgram.layout_arity ..).symm rfl hfit l t
    ⟨visit B i X T start j,raw,rs⟩ raw (fun _ _ ↦ rfl) rows pitch live
    ⟨rfl,values.1,values.2.1,values.2.2,supp.initial,supp.stop,supp.params⟩

/-- Every source packet sees the row total, immutable pitch and six incidence
heads from the published input header, through its own physical prefix of
worker writes. -/
theorem prepared_packets {m : Memory w} (r : ShrinkInput.Run X T start m)
    (header : ShrinkGreedyHeaderValues.Header i X T L first start (pt).data st m)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (fit : (ShrinkInput.plan X start).stop < 2^w) (within : t < blocks)
    (ps : List Pkt) (stagesEq : ps.map SourceWalk.Packet.stage = List.ofFn (visit B i X T start))
    (frame : ∀ p ∈ ps, ∀ x < start, p.input x = r.greedy.post x) (j : Fin ps.length) :
    SourceOnline.Prepared script₀ L base (startOrdinal B i t+j.val) (directoryRows L) ps[j.val] := by
  let p := ps[j.val]
  have len : ps.length = stages.length := by
    simpa only [List.length_map,List.length_ofFn] using congrArg List.length stagesEq
  let n := j.cast len
  have phase : p.stage = visit B i X T start n := by
    have he := congrArg (fun xs : List (SourceOnline.Visit script₀ w) ↦ xs[j.val]?) stagesEq
    change ps[j.val].stage = visit B i X T start ⟨j.val,n.isLt⟩
    simpa only [List.getElem?_map,List.getElem?_eq_getElem j.isLt,Option.map_some,
      List.getElem?_ofFn,dite_eq_left (show j.val < stages.length from n.isLt),Option.some.injEq] using he
  have same (x : ℕ) (hx : x < start) : p.input x = m x :=
    (frame p (List.getElem_mem ..) x hx).trans (r.greedy.below x hx)
  have hdr := header.keep_below same
  have lo := levelStart_mono L (Nat.zero_le (first+i.val))
  have room := header.raw.room
  have bounds := Window.lowCells (A := script₀) L base (BlockProgram.layout_arity ..).symm rfl
    (lo.trans_lt ((Nat.le_add_right ..).trans_lt room))
  have before := header.fieldsBelow
  have row := (same _ (bounds.1.trans (lo.trans_lt ((Nat.le_add_right ..).trans_lt before)))).trans rows
  have hp : (⟨visit B i X T start n,p.input,p.reports⟩ : Pkt) = p := by rw [← phase]
  have prep := prepared B i X T start base positions blocks t n p.input p.reports hdr.raw
    row hdr.entry.pitch fit within
  rw [hp] at prep
  exact prep

/-- The dense segment joins the greedy and term packet groups at its exact
directory offset and physical post-memory. -/
theorem group_oai {m : Memory w} (r : ShrinkInput.Run X T start m) (abs : List (Report w))
    (last : ShrinkBundlePlan.AbsoluteRun r abs) (room : ShrinkInput.stop X start < 2^w)
    (low : ∀ c, H ≤ (T.column c).val) (within : t < blocks)
    (header : ShrinkGreedyHeaderValues.Header i X T L first start (pt).data st m)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (cap : ℕ) (clock : SourceOnline.scanCap script₀ (maxFuel B i) ≤ cap) :
    ∃ ps : List Pkt,
      SourceOnline.Group script₀ L base cap (startOrdinal B i t) (directoryRows L) r.greedy.post ps ∧
      ps.map SourceWalk.Packet.stage = List.ofFn (visit B i X T start) ∧
      ps.flatMap SourceWalk.Packet.reports = ShrinkBundlePlan.Scheduled.preparationReports X T start r ++ abs ∧
      SourceOnline.post r.greedy.post ps = after r.post (eventLog abs) := by
  obtain ⟨ps,labels,logs,chron,checks,final⟩ := packets B i X T start L cap clock r abs last room low
  have fit := (ShrinkInput.range_bounds X start).2.2.2.trans_lt room
  exact ⟨ps,⟨chron,fun p hp ↦ (checks p hp).1,
    prepared_packets B i X T start base positions blocks t r header rows fit within ps labels
      (fun p hp ↦ (checks p hp).2)⟩,labels,logs,final⟩

end CompressorRecords.ShrinkBundlePackets

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.group_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.group_oai.{u_1}
