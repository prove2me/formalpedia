-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.after_core
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:19:31.170158+00:00
-- url     : https://prove2.me/submissions/4cbb76e3-0f93-48e6-bbb3-806f82cd2f77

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
import Theorems.hex_5e.hex_df.Thm_OAI_Computability_VPVNP_CompressorRecords_RefreshPlacement_install_metadata
import Theorems.hex_00.hex_11.Thm_OAI_Computability_VPVNP_CompressorRecords_SourceOnline_Group_append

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
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor addresses across compressor levels

Appendix E uses a fixed number of words per slot and position. We allocate
the controller header, its active frame and its directory first. Each level
then has a persistent header, six packed incidence columns, and rectangular
tables of fixed-width slot records. The old levels remain addressable
after the next level has been written. The initial column addresses agree
with the native cursor scan. Both exclusive cursors and addresses fit a
machine word throughout the logarithmic block schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorSpace

open BurstRAM CursorBounds Filter
open scoped Fin.CommRing

variable (L : Layout)

theorem packed_layout {w a l : ℕ} (X : Compression.State a l) (level : Fin L.levels)
    (fit : endAddress L < 2^w)
    (hrows : Fintype.card X.Base * 2^l * 2^a ≤ slotCapacity L) :
    (packedIncidence L w level (Fintype.card X.Base * 2^l * 2^a)).Layout X := by
  let rows := Fintype.card X.Base * 2^l * 2^a
  have room := packed_incidence_room L fit level hrows
  apply IncidenceDirectory.Layout.packed X (incidenceStart L level) room.le
  intro c
  rw [packed_column]
  have hc := Nat.mul_le_mul_right rows c.isLt.le
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.add_le_add_left hc _) room)

end CompressorRecords.DescriptorSpace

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open MotifConversion

end CompressorRecords.PortRefresh.LevelRecipe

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

theorem singleton {L : Layout} {v : BlockPlanner.Visit} {pub : Fin 5 → Word w} {s : Word w}
    {m : Memory w} {r : Report w} {fuel : ℕ} (positive : 0 < fuel)
    (run : rawCall v pub s m fuel = some r)
    (step : v.initial.eval pub s m < v.stop.eval pub s m)
    (ret : r.result = some (v.stop.eval pub s m))
    (rd : Reads (levelStart L 0 ≤ ·) r.events) (wr : Writes (levelStart L 0 ≤ ·) r.events) :
    Run L pub s v m [r] fuel [[]] := by
  refine ⟨positive,?_,.next step ret (.done le_rfl),?_,?_⟩
  · dsimp only
    rw [runSegment]
    change (match rawCall v pub s m fuel with
      | none => none
      | some rep => (some ([] : List (Report w))).map (rep :: ·)) = _
    rw [run]; rfl
  · simpa only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using rd
  · simpa only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using wr

open Compression LevelFields

end CompressorRecords.HeaderPacket

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPublishedHeadsRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native publication of consecutive DFS header words

Each published head executes one fixed six-instruction write and returns its
cursor at one. The following source packet evaluates its operands on the
memory left by that write. The frame and readback proofs ensure that each
value is the one computed from the original graph and its arena pointers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace PhaseRecipe BlockPlanner BlockHeaderRun SourceTransport SourceOnline
open scoped Fin.CommRing

variable {w N : ℕ}

theorem one (L : Layout) (pub : Fin 5 → Word w) (s : Word w) (dest val : Expr) (m : Memory w)
    (hw : 1 < 2^w) (hd : levelStart L 0 ≤ (dest.eval pub s m).val) :
    let d := dest.eval pub s m
    let x := val.eval pub s m
    HeaderPacket.Run L pub s (publish dest val) m [report d x] 7 [[]] ∧
      after m (eventLog [report d x]) = writeMemory m d x := by
  intro d x
  let par : Fin 2 → Word w := ![d,x]
  have raw : rawCall (publish dest val) pub s m 7 = some (report d x) := by
    have eq : (fun i ↦ ((publish dest val).params i).eval pub s m) = par := by
      funext i; fin_cases i <;> rfl
    unfold rawCall
    rw [eq]
    have h := (publish_native dest val par 0 m).1
    have i₀ : (publish dest val).initial.eval pub s m = 0 := Nat.cast_zero
    have p₀ : par 0 = d := rfl
    have p₁ : par 1 = x := rfl
    simpa only [i₀,p₀,p₁,report,zero_add] using h
  refine ⟨HeaderPacket.singleton (by decide) raw ?_ ?_ ?_ ?_,rfl⟩
  · apply Fin.lt_def.mpr
    change 0 % 2^w < 1 % 2^w
    simp [Nat.mod_eq_of_lt hw]
  · change some (1 : Word w) = some ((1 : ℕ) : Word w); simp
  · intro a v hv; simp [report] at hv
  · intro a v hv; simp [report] at hv; exact hv.1 ▸ hd

variable (L : Layout) (pub : Fin 5 → Word w) (state : Word w) (original : Memory w)
    (base : ℕ) (dst rhs : Fin N → Expr)

local notation "stage" => (fun j ↦ publish (dst j) (rhs j))
local notation "packet" => (fun j : Fin N ↦ report ((base + Fin.val j : ℕ) : Word w) (Expr.eval pub state original (rhs j)))
local notation "kernel" => (fun v m rs ↦ HeaderPacket.Run L pub state v m rs 7 [[]])

variable (hw : 1 < 2^w) (data : levelStart L 0 ≤ base) (fit : base+N ≤ 2^w)
    (stable : ∀ m, Agree (Outside base N) m original → ∀ j : Fin N,
      (dst j).eval pub state m = ((base+j.val : ℕ) : Word w) ∧
      (rhs j).eval pub state m = (rhs j).eval pub state original)

include hw data fit stable in
private theorem run_list (js : List (Fin N)) (nd : js.Nodup) (mem : Memory w)
    (frame : Agree (Outside base N) mem original) :
    let rs := js.map packet
    SourceWalk kernel (js.map stage) mem rs ∧
      (∀ j ∈ js, after mem (eventLog rs) (base+j.val) = (rhs j).eval pub state original) ∧
      ∀ a, (∀ j ∈ js, a ≠ base+j.val) → after mem (eventLog rs) a = mem a := by
  induction js generalizing mem with
  | nil =>
    refine ⟨.done _,?_,fun _ _ ↦ rfl⟩
    intro j hj; cases hj
  | cons j js ih =>
    let addr : Word w := ((base+j.val : ℕ) : Word w)
    let x := (rhs j).eval pub state original
    let mid := writeMemory mem addr x
    have atAddr : addr.val = base+j.val := Nat.mod_eq_of_lt (by have := j.isLt; omega)
    obtain ⟨dval,xval⟩ := stable mem frame j
    have hmin : levelStart L 0 ≤ ((dst j).eval pub state mem).val := by
      rw [dval]; change _ ≤ addr.val; rw [atAddr]; omega
    obtain ⟨call,update⟩ := one L pub state (dst j) (rhs j) mem hw hmin
    rw [dval,xval] at call update
    have midFrame : Agree (Outside base N) mid original := by
      intro a ha
      have neq : a ≠ base+j.val := by have := j.isLt; unfold Outside at ha; omega
      change (if a = addr.val then _ else _) = _
      rw [atAddr,ite_eq_right neq]
      exact frame _ ha
    obtain ⟨tail,read,keep⟩ := ih (List.nodup_cons.mp nd).2 mid midFrame
    have eq : after mem (eventLog ((j::js).map packet)) = after mid (eventLog (js.map packet)) := by
      exact (SourceWalk.after_append mem [packet j] (js.map packet)).trans
        (congrArg (fun m ↦ after m (eventLog (js.map packet))) update)
    have tail' : SourceWalk kernel (js.map stage) (after mem (eventLog [packet j])) (js.map packet) := by
      rw [update]; exact tail
    refine ⟨SourceWalk.next call tail',?_,?_⟩
    · intro k hk
      rw [eq]
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [keep _ (fun l hl e ↦ (List.nodup_cons.mp nd).1 (by
          rw [show k = l from Fin.ext (Nat.add_left_cancel e)]; exact hl))]
        simp [mid,writeMemory,atAddr,x]
      · exact read k hk
    · intro a ha
      rw [eq,keep _ (fun k hk ↦ ha k (List.mem_cons_of_mem _ hk))]
      simp [mid,writeMemory,atAddr,ha j (List.mem_cons_self ..)]

include hw data fit stable in
theorem run : Published L pub state original base dst rhs := by
  obtain ⟨walk,read,keep⟩ := run_list L pub state original base dst rhs hw data fit stable
    (List.finRange N) (List.nodup_finRange _) original (fun _ _ ↦ rfl)
  have ofFn {α : Type} (f : Fin N → α) : (List.finRange N).map f = List.ofFn f := by
    apply List.ext_getElem <;> simp
  rw [ofFn stage,ofFn packet] at walk
  rw [ofFn packet] at read keep
  refine ⟨walk,fun j ↦ read j (List.mem_finRange _),fun a ha ↦ keep _ (fun j _ ↦ ?_)⟩
  have := j.isLt
  unfold Outside at ha
  omega

/-- Specialize the consecutive destinations to fields of the old level
header. Its physical pitch survives every publication. -/
theorem run_fields (L : Layout) (first step offset : ℕ) (pub : Fin 5 → Word w) (state : Word w)
    (original : Memory w) (rhs : Fin N → Expr) (entry : LevelFields.Entry L first pub state original)
    (hw : 1 < 2^w) (fit : levelStart L (first+step)+offset+N ≤ 2^w)
    (pitch : Outside (levelStart L (first+step)+offset) N (pub 1-1).val)
    (stable : ∀ m, Agree (Outside (levelStart L (first+step)+offset) N) m original →
      ∀ j, (rhs j).eval pub state m = (rhs j).eval pub state original) :
    Published L pub state original (levelStart L (first+step)+offset)
      (fun j ↦ LevelFields.address step (offset+j.val)) rhs := by
  apply run _ _ _ _ _ _ _ hw _ fit
  · intro m frame j
    have e : LevelFields.Entry L first pub state m := ⟨entry.pointer,(frame _ pitch).trans entry.pitch⟩
    refine ⟨?_, stable m frame j⟩
    rw [LevelFields.eval_address e]
    simp only [Nat.add_assoc]
  · unfold levelStart; omega

theorem packet_cost : RAMBuckets.cost Report.probes (List.ofFn packet) = 2*N := by
  generalize h : List.ofFn packet = rs
  have lens : rs.length = N := h ▸ List.length_ofFn
  have cap (r : Report w) (hr : r ∈ rs) : r.probes = 1 :=  by
    rw [← h,List.mem_ofFn] at hr
    obtain ⟨i,rfl⟩ := hr; rfl
  rw [← lens]
  clear h lens
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change 1+r.probes+RAMBuckets.cost Report.probes rs = _
    rw [cap r (List.mem_cons_self ..),ih (fun z hz ↦ cap z (List.mem_cons_of_mem _ hz)),List.length_cons]
    omega

end CompressorRecords.PublishedHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadStability
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory read by the published term and DFS heads

The address formulas use four scalar words of the old level, its table
heads and the block pitch. The selected shrinking layout needs one more
read from the score table. Each of these cells is outside the fields
published at offsets 36 through 53.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockHeadStability

open BurstRAM BurstRAM.PrivateRAM DescriptorSpace PhaseRecipe LevelFields Compression SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {pub : Fin 5 → Word w} {state : Word w} {original mem : Memory w}
variable {L : Layout} {first : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

private theorem eval_add (p : Fin 5 → Word w) (s : Word w) (m : Memory w) (x y : Expr) :
    (x.add y).eval p s m = x.eval p s m + y.eval p s m := rfl

private theorem eval_mul (p : Fin 5 → Word w) (s : Word w) (m : Memory w) (x y : Expr) :
    (x.mul y).eval p s m = x.eval p s m * y.eval p s m := rfl

private theorem eval_lit (p : Fin 5 → Word w) (s : Word w) (m : Memory w) (n : ℕ) :
    (Expr.lit n).eval p s m = (n : Word w) := rfl

private theorem readInputs {step offset N : ℕ} (entry : Entry L first pub state original)
    (room : levelStart L (first+step)+66 ≤ 2^w) (pitch : (pub 1-1).val < levelStart L (first+step)+36)
    (lo : 36 ≤ offset) (hi : offset+N ≤ 54)
    (frame : Agree (PublishedHeads.Outside (levelStart L (first+step)+offset) N) mem original) :
    Inputs B step pub state mem original := by
  let base := levelStart L (first+step)
  have pitchKeep : mem (pub 1-1).val = original (pub 1-1).val :=
    frame _ (.inl (pitch.trans_le (Nat.add_le_add_left lo _)))
  have afterEntry : Entry L first pub state mem := ⟨entry.pointer,pitchKeep.trans entry.pitch⟩
  have scalarKeep (j : ℕ) (small : j < 66) (apart : j < 36 ∨ 54 ≤ j) :
      same pub state mem original (scalar step j) := by
    have fits : base+j < 2^w := (Nat.add_lt_add_left small _).trans_le room
    rw [same,eval_scalar afterEntry step j fits,eval_scalar entry step j fits]
    exact frame _ (apart.imp (fun h => Nat.add_lt_add_left (h.trans_le lo) _)
      (fun h => by change base+offset+N ≤ base+j; omega))
  refine ⟨scalarKeep 0 (by decide) (by decide),scalarKeep 1 (by decide) (by decide),
    scalarKeep 2 (by decide) (by decide),scalarKeep 3 (by decide) (by decide),fun j => ?_,?_⟩
  · change same pub state mem original (scalar step (54+6+j.val))
    exact scalarKeep _ (by have := j.isLt; omega) (.inr (by omega))
  · exact (eval_atLevel afterEntry (step+1)).trans (eval_atLevel entry (step+1)).symm

open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)

variable (i : Fin S.steps)

variable {offset N : ℕ}

theorem refresh_term_stable (entry : Entry L first pub state original)
    (room : levelStart L (first+S.steps)+66 ≤ 2^w) (pitch : (pub 1-1).val < levelStart L (first+S.steps)+36)
    (lo : 36 ≤ offset) (hi : offset+N ≤ 54)
    (frame : Agree (PublishedHeads.Outside (levelStart L (first+S.steps)+offset) N) mem original) (j : Fin 4) :
    (refreshTerms B j).eval pub state mem = (refreshTerms B j).eval pub state original := by
  have h := readInputs B entry room pitch lo hi frame
  have head : same pub state mem original (PortRefresh.LevelRecipe.termStart (RefreshBlockPlan.shape B)
      (RefreshBlockPlan.input (F B) S.steps (0 : Fin 6))) := by
    have ar : same pub state mem original (table (F B) S.steps (0 : Fin 6)) := h.arena 0
    simp only [same,PortRefresh.LevelRecipe.termStart,PortRefresh.LevelRecipe.demandStart,PortRefresh.LevelRecipe.blocks,
      PortRefresh.LevelRecipe.segments,PortRefresh.LevelRecipe.sites,RefreshBlockPlan.input,eval_add,eval_mul,eval_lit,
      h.vertex,h.residual,ar]
  fin_cases j <;> first | exact head | rfl

theorem next_level_stable {step : ℕ} (entry : Entry L first pub state original)
    (pitch : (pub 1-1).val < levelStart L (first+step)+36) (lo : 36 ≤ offset)
    (frame : Agree (PublishedHeads.Outside (levelStart L (first+step)+offset) N) mem original) :
    (atLevel (step+1)).eval pub state mem = (atLevel (step+1)).eval pub state original := by
  have afterEntry : Entry L first pub state mem :=
    ⟨entry.pointer,(frame _ (.inl (pitch.trans_le (Nat.add_le_add_left lo _)))).trans entry.pitch⟩
  exact (eval_atLevel afterEntry (step+1)).trans (eval_atLevel entry (step+1)).symm

end CompressorRecords.BlockHeadStability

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
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Read footprints of the shrinking and refresh head formulas

The online recipe can read its pitch and the graph data suffix. The four
level scalars and six table pointers lie in that suffix, as does the
selected shrinking layout bit. Arithmetic on these operands makes no
additional external reads.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockHeadReads

open BurstRAM BurstRAM.PrivateRAM DescriptorSpace PhaseRecipe Schedule BlockPlanner Compression LevelFields
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {A : Script} {L : Layout} {base state : Word w} {m : Memory w} {first : ℕ}

local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "pub" => Schedule.Ports.data pt
local notation "D" => Window.operandRegion A L base
local notation "read" => Expr.ReadsFrom D pub state m

private theorem add_reads {w : ℕ} (d : ℕ → Prop) (p : Fin 5 → Word w) (s : Word w) (mem : Memory w)
    (x y : Expr) : (x.add y).ReadsFrom d p s mem ↔ x.ReadsFrom d p s mem ∧ y.ReadsFrom d p s mem := Iff.rfl

private theorem mul_reads {w : ℕ} (d : ℕ → Prop) (p : Fin 5 → Word w) (s : Word w) (mem : Memory w)
    (x y : Expr) : (x.mul y).ReadsFrom d p s mem ↔ x.ReadsFrom d p s mem ∧ y.ReadsFrom d p s mem := Iff.rfl

private theorem lit_reads {w : ℕ} (d : ℕ → Prop) (p : Fin 5 → Word w) (s : Word w) (mem : Memory w) (n : ℕ) :
    (Expr.lit n).ReadsFrom d p s mem := trivial

/-- Level arithmetic reads the physical pitch cell allowed by the calendar. -/
theorem level (step : ℕ) : read (atLevel step) :=
  ⟨trivial,trivial,⟨trivial,trivial⟩,Or.inr (Or.inl rfl)⟩

theorem address (step off : ℕ) : read (LevelFields.address step off) := ⟨level step,trivial⟩

private theorem field {step : ℕ} (entry : Entry L first pub state m) (room : levelStart L (first+step)+66 ≤ 2^w)
    (j : ℕ) (small : j < 66) : read (scalar step j) := by
  refine ⟨address step j,Or.inr (Or.inr ?_)⟩
  rw [eval_address entry,Fin.val_natCast,Nat.mod_eq_of_lt ((Nat.add_lt_add_left small _).trans_le room)]
  exact (levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..)

private theorem inputs {step : ℕ} (entry : Entry L first pub state m) (room : levelStart L (first+step)+66 ≤ 2^w) :
    Inputs B step D pub state m :=
  ⟨field entry room 0 (by decide),field entry room 1 (by decide),field entry room 2 (by decide),
    field entry room 3 (by decide),fun j => field entry room (54+6+j.val) (by have := j.isLt; omega)⟩

variable (i : Fin S.steps)

local notation "st" => i.val
local notation "a" => ShrinkBlockInputs.a i
local notation "F" => BlockProgram.geometry B
local notation "o" => BlockProgram.arena B st 0

section Core

variable {d : ℕ → Prop} {p : Fin 5 → Word w}
local notation "reads" => Expr.ReadsFrom d p state m

private theorem bundle_heads (h : Inputs B st d p state m) :
    reads (ShrinkBundlePlan.owner st a o) ∧ reads (ShrinkBundlePlan.ranks st a o) ∧
    reads (ShrinkBundlePlan.ids st a o) ∧ reads (ShrinkBundlePlan.sorted st a o) ∧
    reads (ShrinkBundlePlan.prefixStart st a o) ∧ reads (ShrinkBundlePlan.abStart st a o) ∧
    reads (ShrinkBundlePlan.absoluteCD st a o) ∧ reads (ShrinkBundlePlan.blockSize st a) := by
  simp only [ShrinkBundlePlan.absoluteCD,ShrinkBundlePlan.prefixStart,ShrinkBundlePlan.abStart,
    ShrinkBundlePlan.totalStart,ShrinkBundlePlan.sorted,ShrinkBundlePlan.ranks,ShrinkBundlePlan.gathered,
    ShrinkBundlePlan.ids,ShrinkBundlePlan.counts,ShrinkBundlePlan.owner,ShrinkBundlePlan.preliminary,
    ShrinkBundlePlan.rectangle,ShrinkBundlePlan.bucketCount,ShrinkBundlePlan.blockSize,ShrinkBundlePlan.bundles,
    GreedyLevelPlan.greedyStop,GreedyLevelPlan.zeroAddress,GreedyLevelPlan.shiftBase,GreedyLevelPlan.offsetBase,
    recordsEnd,firstRecord,LevelFields.sites,LevelFields.slots,add_reads,mul_reads,lit_reads,h.arena,h.vertex,h.deg,h.lane,h.residual,and_self]

end Core

theorem refresh_terms (entry : Entry L first pub state m) (room : levelStart L (first+S.steps)+66 ≤ 2^w) (j : Fin 4) :
    read (BlockHeadStability.refreshTerms B j) := by
  have h := inputs B entry room
  fin_cases j
  · have arena : read (table F S.steps (0 : Fin 6)) := h.arena 0
    change read (PortRefresh.LevelRecipe.termStart (RefreshBlockPlan.shape B)
      (RefreshBlockPlan.input F S.steps (0 : Fin 6)))
    simp only [PortRefresh.LevelRecipe.termStart,PortRefresh.LevelRecipe.demandStart,PortRefresh.LevelRecipe.blocks,
      PortRefresh.LevelRecipe.segments,PortRefresh.LevelRecipe.sites,RefreshBlockPlan.input,add_reads,mul_reads,lit_reads,
      h.vertex,h.residual,arena,and_self]
  all_goals trivial

end CompressorRecords.BlockHeadReads

end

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
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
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

private theorem reports_write (base : ℕ) (pub : Fin 5 → Word w) (st : Word w) (m : Memory w)
    (rhs : Fin N → Expr) (fit : base+N ≤ 2^w) :
    Writes (fun a ↦ ¬ Outside base N a) (eventLog (fieldReports base pub st m rhs)) := by
  intro a v hav
  obtain ⟨r,hr,hev⟩ := List.mem_flatMap.mp hav
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  have address : ((base+j.val : ℕ) : Word w).val = base+j.val := Nat.mod_eq_of_lt (by have := j.isLt; omega)
  simp only [report,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,false_or,or_self] at hev
  rw [(Event.write.inj hev).1,address]
  unfold Outside
  have := j.isLt
  omega

/-- Strengthen each actual visit along a chronological walk. The common
frame is propagated using the write footprint of the complete report list. -/
private theorem framedWalk {J : Type*} {run more : J → Memory w → List (Report w) → Prop}
    {js : List J} {m original : Memory w} {rs : List (Report w)} {keep : ℕ → Prop}
    (walk : SourceWalk run js m rs) (write : Writes (fun a ↦ ¬ keep a) (eventLog rs))
    (frame : Agree keep m original)
    (lift : ∀ j ∈ js, ∀ mem log, Agree keep mem original → run j mem log → more j mem log) :
    SourceWalk more js m rs := by
  induction walk with
  | done => exact .done _
  | @next j js mem head tail step _ ih =>
    have wr (a v) (h : Event.write a v ∈ eventLog head ++ eventLog tail) : ¬ keep a.val :=
      write a v (by simpa only [eventLog,List.flatMap_append] using h)
    refine .next (lift j (List.mem_cons_self ..) mem head frame step) (ih ?_ ?_ ?_)
    · exact fun a v h ↦ wr a v (List.mem_append_right _ h)
    · intro a ha
      exact (after_outside (data := fun a ↦ ¬ keep a) mem (fun x y h ↦ wr x y (List.mem_append_left _ h)) (not_not_intro ha)).trans (frame a ha)
    · exact fun q h ↦ lift q (List.mem_cons_of_mem j h)

theorem chronological_tapes {A : Script} (m : Memory w)
    (ps : List (SourceWalk.Packet (SourceOnline.Visit A w) w)) (chron : SourceWalk.Chronological SourceOnline.Visit.Runs m ps) :
    ps.flatMap (fun p ↦ p.stage.choices) = branchPaths (ps.flatMap SourceWalk.Packet.reports) := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨rfl,run,tail⟩ := chron
    rw [List.flatMap_cons,List.flatMap_cons,branchPaths,List.map_append,ih _ tail]
    exact congrArg (· ++ _) ((runSegment_iff ..).mp run).2.2.symm

variable {k : Type*} [_root_.Field k] {S : Compression.BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t step offset : ℕ) (rhs : Fin N → Expr)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock prog * t
local notation "st" => (levelStart L (first) : Word w)
local notation "head" => levelStart L (first+step)
local notation "D" => Window.operandRegion prog L base
local notation "stages" => fieldVisits step offset rhs

theorem level_room (ltBlock : t < blocks) (substep : step ≤ S.steps) (fit : endAddress L < 2^w) :
    head+66 ≤ 2^w := by
  have idx : first+step < (L).levels := by
    have hb := Nat.mul_le_mul_left (S.steps+1) ltBlock
    change (S.steps+1)*t+step < 1+(S.steps+1)*blocks
    rw [Nat.mul_succ] at hb
    omega
  have h := DescriptorSpace.level_room L fit ⟨first+step,idx⟩
  change levelStart L (first+step+1) < 2^w at h
  have nh : levelHeaderWords L = 66 := rfl
  simp only [levelStart,Nat.succ_mul,levelWords,nh] at *
  omega

theorem windowLive {visits : List Visit} (W : Window prog visits) (ltBlock : t < blocks) (j : Fin visits.length) :
    Window.ordinal (A:=prog) t (W.index j) < directoryRows L := by
  rw [W.ordinal_index,BlockProgram.directory_rows,(prog).calendar_total]
  have hp := (W.position j).isLt
  have hb := Nat.mul_le_mul_right (prog).block.length ltBlock
  rw [Nat.succ_mul] at hb
  omega

/-- Install one of the actual publication groups. Each source load has a
specified read address, and preceding writes in the group preserve it. -/
theorem install (W : Window prog stages) (cap : ℕ) (m : Memory w) (ltBlock : t < blocks)
    (fit : endAddress L < 2^w) (substep : step ≤ S.steps) (high : offset+N ≤ 54)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (pitch : m (pub 1-1).val = (levelWords L : Word w))
    (clock : SourceOnline.scanCap prog 7 ≤ cap)
    (stable : ∀ mem, Agree (Outside (head+offset) N) mem m → ∀ j,
      (rhs j).eval pub st mem = (rhs j).eval pub st m)
    (support : ∀ mem, Agree (Outside (head+offset) N) mem m → ∀ j,
      (rhs j).ReadsFrom D pub st mem) : Installed B base positions blocks t step offset rhs W cap m := by
  have room := level_room B base positions blocks t step ltBlock substep fit
  have fits : levelStart L 0 < 2^w := (levelStart_mono L (Nat.zero_le _)).trans_lt fit
  have controls := Window.lowCells (A:=prog) L base rfl rfl fits
  have pp : Outside (head+offset) N (pub 1-1).val := .inl (controls.2.trans_le
    ((levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..)))
  have extent : head+offset+N ≤ 2^w := by omega
  have entry : LevelFields.Entry L (first) pub st m := ⟨rfl,pitch⟩
  have published := run_fields L (first) step offset pub st m rhs entry (by omega) extent pp stable
  refine ⟨published,?_⟩
  let reports := fieldReports (head+offset) pub st m rhs
  have raw : SourceWalk (Window.Raw (A:=prog) L base t 7) stages m reports := by
    apply framedWalk published.walk (reports_write _ pub st m rhs extent) (fun _ _ ↦ rfl)
    intro v hv mem log frame run
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    refine ⟨7,[[]],le_rfl,run,⟨trivial,trivial,?_⟩⟩
    intro l
    fin_cases l
    · exact ⟨⟨trivial,trivial,⟨trivial,trivial⟩,Or.inr (.inl rfl)⟩,trivial⟩
    · exact support mem frame j
  have bounds (j : Fin (prog).size) :
      ((prog).plan.recipes j).2.code.length+1+2*Online.N (prog).size (prog).size+5 ≤ cap ∧
      7+3+4*(((prog).catalog j).params+1)+2*Online.N (prog).size (prog).size+5 ≤ cap := by
    let p : SourceOnline.Visit prog w := HeaderPacket.attach prog j pub st m 7 [[]]
    exact SourceOnline.scanCap_clocks (p := ⟨p,m,[]⟩) 7 (by rfl) clock
  obtain ⟨ps,hp,ph,rs⟩ := W.group L base t rfl rfl fits cap 7 m reports raw rows pitch
    (windowLive B base positions blocks t W ltBlock) (fun j _ ↦ (bounds j).1) (fun j _ ↦ (bounds j).2)
  refine ⟨ps,hp,ph,rs,?_⟩
  rw [chronological_tapes m ps hp.chronological,rs]
  change branchPaths (List.ofFn _) = _
  rw [branchPaths,List.map_ofFn]
  change List.ofFn (fun _ : Fin N ↦ ([] : List Bool)) = _
  simp

end CompressorRecords.PublishedHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four DFS publication windows of a compression block

A shrinking block publishes four term operands and fourteen addresses.
The refresh publishes four term operands and the next level address.
Every group runs at its occurrence in the global online script.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace PhaseRecipe BlockPlanner Schedule SourceTransport Compression
open scoped Fin.CommRing

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t cap : ℕ) (m : Memory w)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock prog * t
local notation "st" => (levelStart L (first) : Word w)

variable {B base positions blocks t cap m}

private theorem Ready.pitch_before (h : Ready B base positions blocks t cap m) (step : ℕ) :
    (pub 1-1).val < levelStart L (first+step)+36 := by
  have fit := (levelStart_mono L (Nat.zero_le _)).trans_lt h.room
  have controls := Window.lowCells (A:=prog) L base rfl rfl fit
  exact controls.2.trans_le ((levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..))

private theorem Ready.entry (h : Ready B base positions blocks t cap m) :
    LevelFields.Entry L (first) pub st m := ⟨rfl,h.pitch⟩

private theorem Ready.framedEntry (h : Ready B base positions blocks t cap m) {mem : Memory w}
    {step offset n : ℕ} (lo : 36 ≤ offset)
    (frame : Agree (Outside (levelStart L (first+step)+offset) n) mem m) :
    LevelFields.Entry L (first) pub st mem :=
  ⟨rfl,(frame _ (.inl ((h.pitch_before step).trans_le (Nat.add_le_add_left lo _)))).trans h.pitch⟩

variable (B) (i : Fin S.steps)

theorem refresh_terms_window (h : Ready B base positions blocks t cap m) :
    Installed B base positions blocks t S.steps 36 (BlockHeadStability.refreshTerms B) (BlockGroups.refresh B 5) cap m := by
  have room := level_room B base positions blocks t S.steps h.block le_rfl h.room
  apply install _ _ _ _ _ _ _ _ _ _ _ h.block h.room le_rfl (by decide) h.rows h.pitch h.clock
  · exact fun _ frame j ↦ BlockHeadStability.refresh_term_stable B h.entry room (h.pitch_before S.steps) le_rfl (by decide) frame j
  · exact fun _ frame j ↦ BlockHeadReads.refresh_terms B (h.framedEntry le_rfl frame) room j

theorem refresh_next_window (h : Ready B base positions blocks t cap m) :
    Installed B base positions blocks t S.steps 40 (fun _ : Fin 1 ↦ LevelFields.atLevel (S.steps+1))
      (BlockGroups.refresh B 6) cap m := by
  apply install _ _ _ _ _ _ _ _ _ _ _ h.block h.room le_rfl (by decide) h.rows h.pitch h.clock
  · exact fun _ frame _ ↦ BlockHeadStability.next_level_stable h.entry (h.pitch_before S.steps) (by decide) frame
  · exact fun _ _ _ ↦ BlockHeadReads.level (S.steps+1)

variable {B}

theorem Ready.after_publication {N step offset : ℕ} {rhs : Fin N → Expr} {W : Window prog (fieldVisits step offset rhs)}
    (h : Ready B base positions blocks t cap m) (group : Installed B base positions blocks t step offset rhs W cap m) :
    Ready B base positions blocks t cap (image pub st m (levelStart L (first+step)+offset) rhs) := by
  have fit := (levelStart_mono L (Nat.zero_le _)).trans_lt h.room
  have controls := Window.lowCells (A:=prog) L base rfl rfl fit
  have bound : levelStart L 0 ≤ levelStart L (first+step)+offset :=
    (levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..)
  exact ⟨h.block,h.room,(group.source.outside _ (.inl (controls.1.trans_le bound))).trans h.rows,
    (group.source.outside _ (.inl (controls.2.trans_le bound))).trans h.pitch,h.clock⟩

end CompressorRecords.PublishedHeads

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
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock prog * t
local notation "st" => (levelStart L (first) : Word w)
local notation "here" => levelStart L (first+step)

variable {N : ℕ} (terms : Fin 4 → Expr) (heads : Fin N → Expr)
    (W : Window (BlockProgram.script B) (fieldVisits step 36 terms))
    (V : Window (BlockProgram.script B) (fieldVisits step 40 heads))
local notation "mid" => image pub st m (here+36) terms

variable {B base positions blocks t step cap m terms heads W V}

theorem Pair.online (pair : Pair B base positions blocks t step cap m terms heads W V) :
    ∃ ps : List (SourceOnline.Packet prog w),
      SourceOnline.Group prog L base cap ((prog).initial.length+t*(prog).block.length+W.before.length)
        (directoryRows L) m ps ∧
      ps.map (fun p ↦ p.stage.phase) = W.indices++V.indices ∧
      ps.flatMap SourceWalk.Packet.reports = fieldReports (here+36) pub st m terms ++ fieldReports (here+40) pub st mid heads ∧
      ps.flatMap (fun p ↦ p.stage.choices) = List.replicate (4+N) [] := by
  obtain ⟨ps,p,pp,pr,pb⟩ := pair.termGroup.online
  obtain ⟨qs,q,qp,qr,qb⟩ := pair.dataGroup.online
  have len : ps.length = 4 := by
    simpa only [Window.indices,List.length_map,List.length_ofFn,fieldVisits] using congrArg List.length pp
  have same : SourceOnline.post m ps = mid := by rw [SourceOnline.post,pr]; rfl
  have next : (prog).initial.length+t*(prog).block.length+W.before.length+ps.length =
      (prog).initial.length+t*(prog).block.length+V.before.length := by rw [pair.consecutive,len,Nat.add_assoc]
  refine ⟨ps++qs,p.append (by rw [same,next]; exact q),?_,?_,?_⟩
  · simp only [List.map_append,pp,qp]
  · simp only [List.flatMap_append,pr,qr]
  · simp only [List.flatMap_append,pb,qb,List.replicate_add]

theorem Pair.frame (pair : Pair B base positions blocks t step cap m terms heads W V) (x : ℕ)
    (out : x < here+36 ∨ here+40+N ≤ x) :
    image pub st mid (here+40) heads x = m x := by
  have d := pair.dataGroup.source.outside x (by unfold Outside; omega)
  exact d.trans (pair.termGroup.source.outside x (by unfold Outside; omega))

theorem pair_charge (ports : Fin 5 → Word w) (state : Word w) (m : Memory w) (start : ℕ)
    (terms : Fin 4 → Expr) (heads : Fin N → Expr) :
    let nextMem := image ports state m (start+36) terms
    RAMBuckets.cost Report.probes (fieldReports (start+36) ports state m terms ++ fieldReports (start+40) ports state nextMem heads) =
      2*(4+N) := by
  intro nextMem
  have charge {n : ℕ} (head : ℕ) (input : Memory w) (rhs : Fin n → Expr) :
      RAMBuckets.cost Report.probes (fieldReports head ports state input rhs) = 2*n := packet_cost ports state input head rhs
  rw [RAMBuckets.cost_append,charge,charge,Nat.mul_add]

private theorem offset_length {α : Type*} (ls : List (List α)) (j : ℕ) (hj : j < ls.length) :
    (ls.take (j+1)).flatten.length = (ls.take j).flatten.length + ls[j].length := by
  rw [List.take_succ_eq_append_getElem hj,List.flatten_append,List.length_append,List.flatten_cons,
    List.flatten_nil,List.append_nil]

variable (B) (i : Fin S.steps)

/-- The four refresh term pointers are followed by its next-level address. -/
theorem refresh_pair (h : Ready B base positions blocks t cap m) :
    Pair B base positions blocks t S.steps cap m (BlockHeadStability.refreshTerms B)
      (fun _ : Fin 1 ↦ LevelFields.atLevel (S.steps+1)) (BlockGroups.refresh B 5) (BlockGroups.refresh B 6) := by
  have term := refresh_terms_window B h
  refine ⟨term,refresh_next_window B (h.after_publication term),?_⟩
  rw [BlockGroups.refresh_offset,BlockGroups.refresh_offset]
  have lens := offset_length (BlockGroups.refreshParts B) 5 (by rw [BlockGroups.refreshParts_length]; decide)
  have four : ((BlockGroups.refreshParts B)[5]'(by rw [BlockGroups.refreshParts_length]; decide)).length = 4 :=
    BlockProgram.termPointers_length ..
  change _+((BlockGroups.refreshParts B).take 6).flatten.length = _+((BlockGroups.refreshParts B).take 5).flatten.length+4
  rw [lens,four,Nat.add_assoc]

end CompressorRecords.PublishedHeads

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCopyIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying the six incidence columns into the next level

The worker copies one external word per call. Each column starts at cursor zero
and stops after its populated rows. The three base columns therefore copy only
base ports, even when the actual columns have many more lane positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CopyIncidence

open BurstRAM BurstRAM.PrivateRAM Compression PrimedStackRAM PhaseRecipe
open scoped Fin.CommRing

variable {w a l : ℕ}

private theorem scan_after (src dst : Word w) (k n : ℕ) (m : Memory w) :
    after m (eventLog (scan src dst k (n+1) m)) =
      after (after m (row src dst k m).events)
        (eventLog (scan src dst (k+1) n (after m (row src dst k m).events))) :=
  List.foldl_append

theorem scan_outside (src dst : Word w) (k n : ℕ) (m : Memory w) (addr : ℕ)
    (away : ∀ j, k ≤ j → j < k+n → addr ≠ cell dst j) :
    after m (eventLog (scan src dst k n m)) addr = m addr := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih =>
    rw [scan_after, ih _ _ (fun j hj h ↦ away j (by omega) (by omega)), (row_spec ..).2.2.1]
    exact ite_eq_right (away k le_rfl (by omega))

private theorem cell_inj (base : Word w) {i j : ℕ} (hi : i < 2^w) (hj : j < 2^w)
    (eqn : cell base i = cell base j) : i = j := by
  have h : (i : Word w) = (j : Word w) := add_left_cancel (Fin.ext eqn : base+(i : Word w) = base+(j : Word w))
  have v : i % (2^w) = j % (2^w) := congrArg Fin.val h
  simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using v

theorem scan_read (src dst : Word w) (k n : ℕ) (m : Memory w) (fit : k+n ≤ 2^w)
    (apart : ∀ i j, k ≤ i → i < k+n → k ≤ j → j < k+n → cell src i ≠ cell dst j)
    (i : ℕ) (lo : k ≤ i) (hi : i < k+n) :
    after m (eventLog (scan src dst k n m)) (cell dst i) = m (cell src i) := by
  induction n generalizing k m with
  | zero => omega
  | succ n ih =>
    rw [scan_after]
    by_cases e : i = k
    · subst i
      rw [scan_outside _ _ _ _ _ _ (fun j hj h eqn ↦ by
        have := cell_inj dst (by omega) (by omega) eqn
        omega), (row_spec ..).2.2.1]
      exact ite_eq_left rfl
    · rw [ih _ _ (by omega) (fun i j hi hi' hj hj' ↦ apart i j (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega), (row_spec ..).2.2.1]
      exact ite_eq_right (apart i k lo hi le_rfl (by omega))


private theorem cell_val (base : Word w) {n j : ℕ} (room : base.val+n ≤ 2^w) (hj : j < n) :
    cell base j = base.val+j := by
  have hv : (j : Word w).val = j := Nat.mod_eq_of_lt (by omega)
  rw [cell,Fin.val_add,hv,Nat.mod_eq_of_lt (by omega)]

/-- The native degree-refresh output can occupy either side of the canonical
level directory. Each column has room for the new state's actual slots,
and the copy scan uses the shorter base-port count in its first three columns. -/
theorem Regions.refresh_to_level (X : State a l) (P : PortRefresh.Allocation.Plan)
    (L : DescriptorSpace.Layout) (level : Fin L.levels)
    (scratchRoom : P.stop ≤ 2^w) (levelRoom : DescriptorSpace.endAddress L < 2^w)
    (scratchCapacity : X.positions * 2^a ≤ P.capacity)
    (levelCapacity : X.positions * 2^a ≤ DescriptorSpace.slotCapacity L)
    (apart : P.stop ≤ DescriptorSpace.incidenceStart L level ∨
      DescriptorSpace.incidenceStart L level + 6*(X.positions * 2^a) ≤ P.next) :
    Regions X (P.output w) (DescriptorSpace.packedIncidence L w level (X.positions * 2^a)) := by
  let n := X.positions * 2^a
  let start := DescriptorSpace.incidenceStart L level
  let U := DescriptorSpace.packedIncidence L w level n
  have room : start + 6*n < 2^w := DescriptorSpace.packed_incidence_room L levelRoom level levelCapacity
  have fit : n ≤ 2^w := by omega
  have layout : U.Layout X := by
    change (DescriptorSpace.packedIncidence L w level (X.positions * 2^a)).Layout X
    rw [actual_rows]
    exact DescriptorSpace.packed_layout L X level levelRoom (by rwa [← actual_rows])
  have dest (c : Fin 6) (j : ℕ) (hj : j < n) :
      start ≤ cell (U.column c) j ∧ cell (U.column c) j < start + 6*n := by
    have hc := Nat.mul_le_mul_right n c.isLt
    rw [Nat.succ_mul] at hc
    have hbase : (U.column c).val = start + c.val*n := by
      rw [show U = DescriptorSpace.packedIncidence L w level n from rfl,DescriptorSpace.packed_column]
      exact Nat.mod_eq_of_lt (by change start+c.val*n < _; omega)
    rw [cell_val _ (by rw [hbase]; omega : (U.column c).val+n ≤ 2^w) hj,hbase]
    constructor <;> omega
  refine ⟨fun c ↦ (rows_le_slots X c).trans fit,?_,?_⟩
  · intro c d i j hi hj
    have hi' : i < n := hi.trans_le (rows_le_slots X c)
    have hj' : j < n := hj.trans_le (rows_le_slots X d)
    have hw : (i : Word w).val = i := Nat.mod_eq_of_lt (hi'.trans_le fit)
    have hs := P.column_interval scratchRoom c (i : Word w) (by rw [hw]; exact hi'.trans_le scratchCapacity)
    have hd := dest d j hj'
    change P.next ≤ cell ((P.output w).column c) i ∧ cell ((P.output w).column c) i < P.stop at hs
    change P.stop ≤ start ∨ start + 6*n ≤ P.next at apart
    change cell ((P.output w).column c) i ≠ cell (U.column d) j
    omega
  · intro c d i j hcd hi hj eqn
    have slot (t : Fin 6) (k : ℕ) (hk : k < rows X t) : (k : Word w).val < Fintype.card X.Base * 2^l * 2^a := by
      have h : k < n := hk.trans_le (rows_le_slots X t)
      rw [← actual_rows]
      exact (Nat.mod_le ..).trans_lt h
    exact hcd (((layout.apart c d (i : Word w) (j : Word w) (slot c i hi) (slot d j hj)).mp eqn).1)

variable (X : State a l) (T U : IncidenceDirectory w)

private theorem reports_after (c : Fin 6) (cs : List (Fin 6)) (m : Memory w) :
    let out := after m (eventLog (columnScan X T U c m))
    after m (eventLog (reports X T U (c::cs) m)) = after out (eventLog (reports X T U cs out)) := by
  simp only [reports,eventLog,List.flatMap_append,after,List.foldl_append]

theorem reports_outside (cs : List (Fin 6)) (m : Memory w) (v : ℕ)
    (away : ∀ c ∈ cs, ∀ j, j < rows X c → v ≠ cell (U.column c) j) :
    after m (eventLog (reports X T U cs m)) v = m v := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    rw [reports_after,ih _ (fun d hd ↦ away d (.tail _ hd))]
    exact scan_outside _ _ _ _ _ _ (fun j _ hj ↦ away c (.head _) j (by simpa using hj))

theorem reports_read (reg : Regions X T U) (cs : List (Fin 6)) (m : Memory w)
    (c : Fin 6) (hc : c ∈ cs) (j : ℕ) (hj : j < rows X c) :
    after m (eventLog (reports X T U cs m)) (cell (U.column c) j) = m (cell (T.column c) j) := by
  induction cs generalizing m with
  | nil => simp at hc
  | cons d ds ih =>
    rw [reports_after]
    by_cases h : c ∈ ds
    · rw [ih _ h]
      exact scan_outside _ _ _ _ _ _ (fun i _ hi ↦ reg.source c d j i hj (by simpa using hi))
    · have he : c = d := (List.mem_cons.mp hc).resolve_right h
      subst d
      rw [reports_outside X T U ds _ _ (fun d hd i hi ↦ reg.destination c d j i
        (fun e ↦ h (e ▸ hd)) hj hi)]
      exact scan_read _ _ _ _ _ (by simpa using reg.fits c)
        (fun i t _ hi _ ht ↦ reg.source c c i t (by simpa using hi) (by simpa using ht)) j
        (Nat.zero_le j) (by simpa using hj)

theorem reports_work (cs : List (Fin 6)) (m : Memory w) :
    let rs := reports X T U cs m
    rs.length = (cs.map (rows X)).sum ∧ RAMBuckets.cost Report.probes rs = 3*(cs.map (rows X)).sum ∧
    ∀ r ∈ rs, r.events.length = 11 ∧ r.probes = 2 ∧ choiceBits r.events = [] := by
  induction cs generalizing m with
  | nil => exact ⟨rfl,rfl,by simp [reports]⟩
  | cons c cs ih =>
    let rs := columnScan X T U c m
    obtain ⟨_,_,hl,hw,hcost⟩ := scan_native (T.column c) (U.column c) 0 (rows X c) m
    obtain ⟨ht,hct,hwt⟩ := ih (after m (eventLog rs))
    dsimp only
    simp only [reports,List.map_cons,List.sum_cons,List.length_append,RAMBuckets.cost_append,List.mem_append]
    exact ⟨congrArg₂ (·+·) hl ht, (congrArg₂ (·+·) hcost hct).trans (Nat.mul_add ..).symm,
      fun r h ↦ h.elim (hw r) (hwt r)⟩

private theorem mem_allColumns (c : Fin 6) : c ∈ allColumns := by fin_cases c <;> decide

private theorem full_count : (allColumns.map (rows X)).sum =
    3*(Fintype.card X.Base * 2^a) + 3*(X.positions * 2^a) := by
  change _ + (_ + (_ + (_ + (_ + (_ + 0))))) = _
  dsimp [allColumns,rows]
  omega

/-- The scratch incidence state is transferred in six actual native segments.
All populated destination cells represent the same graph, including inverse
ports, displacements and widths. The charge is three units per copied cell. -/
theorem copy_directory (m : Memory w) (reg : Regions X T U) (rep : T.Represents X m) :
    let rs := reports X T U allColumns m
    let out := after m (eventLog rs)
    let N := 3*(Fintype.card X.Base * 2^a) + 3*(X.positions * 2^a)
    Runs X T U allColumns m rs ∧ U.Represents X out ∧ rs.length = N ∧
    RAMBuckets.cost Report.probes rs = 3*N ∧
    (∀ r ∈ rs, r.events.length = 11 ∧ r.probes = 2 ∧ choiceBits r.events = []) ∧
    ∀ v, (∀ c j, j < rows X c → v ≠ cell (U.column c) j) → out v = m v := by
  intro rs out N
  have readback (c : Fin 6) (j : ℕ) (hj : j < rows X c) :=
    reports_read X T U reg allColumns m c (mem_allColumns c) j hj
  have base (c : Fin 6) (hc : c.val < 3) (e : X.Base × Fin (2^a)) :
      out (U.column c + IncidenceDirectory.basePort X e).val =
      m (T.column c + IncidenceDirectory.basePort X e).val := by
    rw [IncidenceDirectory.basePort_number]
    exact readback c _ (by simp only [rows,ite_eq_left hc]; exact (IncidenceDirectory.baseOrder X e).isLt)
  have actual (c : Fin 6) (hc : 3 ≤ c.val) (e : (X.Base × BitWord l) × Fin (2^a)) :
      out (U.column c + IncidenceDirectory.actualPort X e).val =
      m (T.column c + IncidenceDirectory.actualPort X e).val := by
    rw [IncidenceDirectory.actualPort_number]
    apply readback
    rw [rows,ite_eq_right (Nat.not_lt.mpr hc),State.positions,Fintype.card_prod,
      Fintype.card_congr (bitWordFinEquiv l),Fintype.card_fin]
    exact (IncidenceDirectory.actualOrder X e).isLt
  have hrep : U.Represents X out := ⟨fun e ↦ (base 0 (by decide) e).trans (rep.baseOut e),
    fun e ↦ (base 1 (by decide) e).trans (rep.baseIn e),
    fun e ↦ (base 2 (by decide) e).trans (rep.shift e),
    fun e ↦ (actual 3 (by decide) e).trans (rep.actualOut e),
    fun e ↦ (actual 4 (by decide) e).trans (rep.actualIn e),
    fun e ↦ (actual 5 (by decide) e).trans (rep.width e)⟩
  obtain ⟨hlen,hcost,hwork⟩ := reports_work X T U allColumns m
  rw [full_count] at hlen hcost
  exact ⟨reports_run ..,hrep,hlen,hcost,hwork,fun v hv ↦ reports_outside X T U allColumns m v (fun c _ ↦ hv c)⟩

end CompressorRecords.CopyIncidence

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCopyGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed copy geometry for a selected degree refresh

The scratch columns and canonical successor columns use the full number of
output slots as their common stride. Only the populated prefix of each
column participates in the copy. The first three prefixes end after the
base ports, and the last three include all residual lanes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.CopyGeometry

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open DescriptorSpace CopyIncidence

namespace Packed

variable {b l w : ℕ} {Y : State b l} {P : Allocation.Plan} {L : Layout} {level : Fin L.levels}
variable (G : Packed Y P L level w)
local notation "N" => Y.positions * 2^b
local notation "T" => P.output w
local notation "U" => packedIncidence L w level N

private theorem column_end (c : Fin 6) (stride : ℕ) : c.val*stride + stride ≤ 6*stride := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right stride c.isLt

include G

private theorem destRoom : incidenceStart L level + 6*N < 2^w :=
  packed_incidence_room L G.fit level G.capacity

private theorem scratchRoom : P.stop < 2^w :=
  G.apart.trans_lt ((Nat.le_add_right _ _).trans_lt G.destRoom)

theorem sourceHead (c : Fin 6) : ((T).column c).val = P.next+c.val*P.capacity := by
  rw [P.output_column]
  have bound := column_end c P.capacity
  have room : P.next+6*P.capacity < 2^w := G.scratchRoom
  exact Nat.mod_eq_of_lt (by omega)

theorem destinationHead (c : Fin 6) : ((U).column c).val = incidenceStart L level+c.val*N := by
  rw [packed_column]
  have bound := column_end c N
  have room := G.destRoom
  exact Nat.mod_eq_of_lt (by unfold incidenceBase; omega)

private theorem source_end (c : Fin 6) : ((T).column c).val + rows Y c ≤ P.stop := by
  rw [G.sourceHead]
  have count := (rows_le_slots Y c).trans_eq G.slots
  have bound := column_end c P.capacity
  unfold Allocation.Plan.stop
  omega

private theorem destination_end (c : Fin 6) :
    ((U).column c).val + rows Y c ≤ incidenceStart L level + 6*N := by
  rw [G.destinationHead]
  have count := rows_le_slots Y c
  have bound := column_end c N
  omega

theorem roomT (c : Fin 6) : ((T).column c).val + rows Y c ≤ 2^w :=
  (G.source_end c).trans G.scratchRoom.le

theorem roomU (c : Fin 6) : ((U).column c).val + rows Y c ≤ 2^w :=
  (G.destination_end c).trans G.destRoom.le

theorem rowsFit (c : Fin 6) : rows Y c < 2^w :=
  (Nat.le_add_left ..).trans_lt ((G.destination_end c).trans_lt G.destRoom)

theorem regions : Regions Y T U :=
  Regions.refresh_to_level Y P L level G.scratchRoom.le G.fit G.slots.le G.capacity (Or.inl G.apart)

/-- Natural intervals of all live source and destination cells, in the
form used by the native copy worker's event footprint. -/
theorem source (x : ℕ) (hx : ColumnCell Y T x) : P.next ≤ x ∧ x < P.stop := by
  obtain ⟨c, lo, hi⟩ := hx
  rw [G.sourceHead c] at lo
  exact ⟨(Nat.le_add_right ..).trans lo, hi.trans_le (G.source_end c)⟩

theorem destination (x : ℕ) (hx : ColumnCell Y U x) :
    incidenceStart L level ≤ x ∧ x < incidenceStart L level + 6*N := by
  obtain ⟨c, lo, hi⟩ := hx
  rw [G.destinationHead c] at lo
  exact ⟨(Nat.le_add_right ..).trans lo, hi.trans_le (G.destination_end c)⟩

theorem sourceAbove (x : ℕ) (hx : ColumnCell Y T x) : levelStart L 0 ≤ x :=
  G.lower.trans (G.source x hx).1

end Packed

variable {a g a₀ dH w : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a + g)) (E : RegularArcGraph (Fin (2 ^ a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2 ^ a₀) K K')
  (hD : 1 < 2 ^ a) (hd : dH + 1 ≤ 2 ^ a₀) (choice : DyadicRefreshChoice X E hdH conn F)

local notation "Y" => dyadicRefreshNext X E hdH conn F hD hd choice

theorem base_count : Fintype.card (Y).Base = Fintype.card X.Base * 2^a := by
  change Fintype.card (X.Base × Fin (2^a)) = _
  simp

theorem slot_count (ties stride start : ℕ) :
    (Y).positions * 2^a₀ = (Allocation.plan X a₀ dH ties stride start).capacity := by
  rw [State.positions, Fintype.card_prod, base_count X E hdH conn F hD hd choice,
    Fintype.card_congr (bitWordFinEquiv g), Fintype.card_fin]
  rfl

variable (ties stride : ℕ) (L : Layout) (old : ℕ) (level : Fin L.levels)
local notation "P" => Allocation.plan X a₀ dH ties stride (arrayBase L old)

/-- For the actual branch, the old level's array head locates the scratch
plan above the controller, and the two bounded allocations justify every
source and destination address in the copy. -/
theorem packed (apart : (P).stop ≤ incidenceStart L level) (fit : endAddress L < 2 ^ w)
    (capacity : (Y).positions * 2 ^ a₀ ≤ slotCapacity L) : Packed Y P L level w := by
  refine ⟨slot_count X E hdH conn F hD hd choice ties stride _, capacity, apart, fit, ?_⟩
  have lo := levelStart_mono L (Nat.zero_le old)
  have h : levelStart L old ≤ (P).start := by
    change levelStart L old ≤ arrayBase L old
    unfold arrayBase incidenceStart
    omega
  exact (lo.trans h).trans (by
    simp only [Allocation.Plan.next, Allocation.Plan.reverseSlot, Allocation.Plan.targetPort,
      Allocation.Plan.supply, Allocation.Plan.term, Allocation.Plan.demand]
    omega)

end CompressorRecords.PortRefresh.CopyGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCoreHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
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

/-- The live scalar and pointer publications produce the exact header used
by the refresh, including the packed old - slot incidence table. -/
theorem Header.ofPublished {L : Layout} {i dH : ℕ} {m : Memory w} {v : SelectedLevel B f hf}
    (h : Published L i v dH m) (bank : TraversalHeaders.HeadBank L i v.oldSlots m)
    (fields : L.shape.scalarFields = 54) (tables : 0 < L.shape.tables)
    (room : levelStart L i + 60 < 2 ^ w) :
    Header (Fintype.card v.input.Base) v.outputLanes (levelStart L i) (arrayBase L i)
      (packedIncidence L w i v.oldSlots) m := by
  refine ⟨room,h.vertices,h.residual,fun c ↦ ?_,?_⟩
  · rw [packed_column]
    simpa only [incidenceHead,fields] using bank.incidence c
  · simpa [tableHead,tableBase,fields,Nat.add_assoc] using bank.tables ⟨0,tables⟩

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
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCopyHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Planner operands of the six native refresh column copies

The input header supplies the old vertex count, residual lanes and scratch origin.
The output header supplies each canonical destination pointer. The first three scans
copy one word per promoted base port and the last three copy one word per actual slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshCopyHeader

open BurstRAM Compression DescriptorSpace PhaseRecipe BlockPlanner Schedule
open PortRefresh LevelRecipe NewSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (X : State S.portExponent (S.portExponent + g))
  (Y : State (S.degreeExponent 0) g)
variable (start : ℕ) (old : IncidenceDirectory w)

local notation "geom" => BlockProgram.geometry B
local notation "shapeR" => RefreshBlockPlan.shape B
local notation "inputR" => RefreshBlockPlan.input geom S.steps (0 : Fin 6)
local notation "P" => Allocation.plan X (LevelRecipe.Shape.a₀ shapeR) (LevelRecipe.Shape.dH shapeR)
  (LevelRecipe.Shape.ties shapeR) (LevelRecipe.Shape.stride shapeR) start
local notation "visit" => RefreshBlockPlan.copyColumn B geom S.steps inputR

private theorem column_reads {s : LevelRecipe.Shape} {I : Input} {C : Context w} {D : ℕ → Prop}
    (h : InputReads D C.pub C.state C.memory I) (i : Fin 6) :
    (column s I i).ReadsFrom D C.pub C.state C.memory := by
  let R := Expr.ReadsFrom D C.pub C.state C.memory
  have ps : R (sites s I) := ⟨⟨h.vertices, trivial⟩, h.lanes⟩
  have bl : R (blocks I) := ⟨h.vertices, h.lanes⟩
  have dem : R (demandStart s I) := ⟨h.start, trivial, ps, trivial⟩
  have term : R (termStart s I) := ⟨dem, bl, trivial⟩
  have sup : R (supplyStart s I) := ⟨term, bl, trivial⟩
  have target : R (targetPort s I) := ⟨sup, ps, trivial⟩
  have rev : R (reverseSlot s I) := ⟨target, trivial, trivial⟩
  exact ⟨⟨rev, trivial, trivial⟩, trivial, ps, trivial⟩

variable {L : Layout} {first rows : ℕ} (C : Context w)
local notation "next" => first + (S.steps + 1)
local notation "U" => packedIncidence L w (next) rows

/-- Stop and parameter words at the actual copy visit. The count equalities identify
its two scan lengths with those of the refreshed state. -/
theorem eval (entry : LevelFields.Entry L first C.pub C.state C.memory)
    (header : RefreshCore.Header (Fintype.card X.Base) g (levelStart L (first + S.steps))
      start old C.memory)
    (successor : TraversalHeaders.HeadBank L (next) rows C.memory)
    (fields : L.shape.scalarFields = 54)
    (room : levelStart L (next) + 59 < 2 ^ w)
    (baseCount : Fintype.card Y.Base = Fintype.card X.Base * 2 ^ S.portExponent)
    (actualCount : Y.positions * 2 ^ (S.degreeExponent 0) = (P).capacity) (c : Fin 6) :
    C.eval ((visit c).stop) = word (CopyIncidence.rows Y c) ∧
      ∀ j : Fin 3, C.eval ((visit c).params j) =
        CopyIncidence.copyPublic (((P).output w).column c) ((U).column c) j := by
  have data : Describes (s := shapeR) inputR C X start old :=
    RefreshCore.Header.describes (F := geom) rfl (0 : Fin 6) rfl entry header
  have h := addresses (s := shapeR) inputR C X start old data
  have dest : C.eval (LevelFields.incidence geom (S.steps + 1) c) = (U).column c := by
    rw [packed_column]
    have read := LevelFields.eval_scalar entry (S.steps + 1) (54 + c.val) (by have := c.isLt; omega)
    exact read.trans (by
      simpa only [incidenceHead, fields, Nat.add_assoc] using successor.incidence c)
  constructor
  · change C.eval (RefreshBlockPlan.columnCount B inputR c) = _
    by_cases small : c.val < 3
    · simp only [RefreshBlockPlan.columnCount,CopyIncidence.rows,small,↓reduceIte,baseCount]
      exact (counters (s := shapeR) inputR C X start old data (.base : Stage shapeR)).2
    · simp only [RefreshBlockPlan.columnCount,CopyIncidence.rows,small,↓reduceIte,actualCount]
      exact h.capacity_eq
  · intro j
    fin_cases j
    · rfl
    · exact h.column_eq c
    · exact dest

/-- Support in a general preserved memory region follows from the old header cells,
the new pointer cells, and the single pitch read. -/
theorem reads {D : ℕ → Prop} (entry : LevelFields.Entry L first C.pub C.state C.memory)
    {V : ℕ} (header : RefreshCore.Header V g (levelStart L (first + S.steps))
      start old C.memory)
    (room : levelStart L (next) + 59 < 2 ^ w) (pitch : D (C.pub 1 - 1).val)
    (oldCells : ∀ n ≤ 60, D (levelStart L (first + S.steps) + n))
    (newCells : ∀ c : Fin 6, D (levelStart L (next) + (54 + c.val))) (c : Fin 6) :
    HeaderOperands.Supported D C.pub C.state C.memory (visit c) := by
  have data : InputReads D C.pub C.state C.memory inputR :=
    RefreshCore.Header.reads (F := geom) rfl (0 : Fin 6) rfl entry header pitch oldCells
  refine ⟨trivial, ?_, ?_⟩
  · change (RefreshBlockPlan.columnCount B inputR c).ReadsFrom D C.pub C.state C.memory
    unfold RefreshBlockPlan.columnCount
    split
    · exact ⟨⟨data.vertices, trivial⟩, trivial⟩
    · exact ⟨⟨⟨data.vertices, trivial⟩, data.lanes⟩, trivial⟩
  · intro j
    fin_cases j
    · trivial
    · exact column_reads (C := C) data c
    · exact GreedyVisit.scalar_support D L first (S.steps + 1) (54 + c.val) entry pitch
        (newCells c) (by have := c.isLt; omega)

section Physical

variable (base : Word w) (positions blocks t : ℕ)
local notation "scr" => BlockProgram.script B
local notation "lay" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Schedule.Ports.data pt
local notation "idx" => Script.levelsPerBlock scr * t
local notation "st" => (levelStart lay (idx) : Word w)
local notation "succIdx" => (idx) + (S.steps + 1)
local notation "dest" => packedIncidence lay w (succIdx) rows

/-- The six installed scans use the native parameters and only read cells permitted
by the physical calendar. The old and new publications are read at this visit's memory. -/
theorem operands (m : Memory w)
    (header : RefreshCore.Header (Fintype.card X.Base) g (levelStart lay ((idx) + S.steps))
      start old m)
    (successor : TraversalHeaders.HeadBank lay (succIdx) rows m)
    (pitch : m (pub 1 - 1).val = (levelWords lay : Word w)) (live : t < blocks)
    (fit : endAddress lay < 2 ^ w)
    (baseCount : Fintype.card Y.Base = Fintype.card X.Base * 2 ^ S.portExponent)
    (actualCount : Y.positions * 2 ^ (S.degreeExponent 0) = (P).capacity) (c : Fin 6) :
    (visit c).stop.eval pub st m = word (CopyIncidence.rows Y c) ∧
      (∀ j : Fin 3, ((visit c).params j).eval pub st m =
        CopyIncidence.copyPublic (((P).output w).column c) ((dest).column c) j) ∧
      HeaderOperands.Supported (Window.operandRegion scr lay base) pub st m (visit c) := by
  have liveNext : succIdx < (lay).levels := by
    have bound := Nat.mul_le_mul_left (S.steps + 1) live
    change (S.steps + 1) * t + (S.steps + 1) < 1 + (S.steps + 1) * blocks
    rw [Nat.mul_succ] at bound; omega
  have room : levelStart lay (succIdx) + 59 < 2 ^ w := by
    have h := DescriptorSpace.level_room lay fit ⟨succIdx, liveNext⟩
    change levelStart lay ((succIdx) + 1) < 2 ^ w at h
    have size : levelHeaderWords lay = 66 := rfl
    simp only [levelStart, Nat.succ_mul, levelWords, size] at h ⊢; omega
  let C : Context w := ⟨pub, st, m⟩
  have entry : LevelFields.Entry lay (idx) C.pub C.state C.memory := ⟨rfl, pitch⟩
  obtain ⟨stop, params⟩ :=
    eval B X Y start old C entry header successor rfl room baseCount actualCount c
  refine ⟨stop, params, reads B start old C entry header room (Or.inr (Or.inl rfl)) ?_ ?_ c⟩
  · intro n _
    exact Or.inr (Or.inr ((levelStart_mono lay (Nat.zero_le _)).trans (Nat.le_add_right ..)))
  · intro j
    exact Or.inr (Or.inr ((levelStart_mono lay (Nat.zero_le _)).trans (Nat.le_add_right ..)))

end Physical
end CompressorRecords.RefreshCopyHeader

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCopyPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The six successor - incidence copy launches in the refresh script

Each column resets its own cursor and reads its source and destination pointers
from the persisted physical headers. The fixed packet window copies the three
base - port columns and the three actual - port columns at their respective lengths.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshCopyPackets

open BurstRAM BlockPlanner DescriptorSpace Schedule Compression SourceTransport SourceOnline
  CopyIncidence
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

variable {w g : ℕ} (base : Word w) (positions blocks t : ℕ) (Y : State (S.degreeExponent 0) g)
  (T U : IncidenceDirectory w)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Ports.data pt
local notation "first" => Script.levelsPerBlock scr * t
local notation "st" => (levelStart L (first) : Word w)
local notation "head" => levelStart L 0

open _root_.OAI.Computability.VPVNP.CompressorRecords.CopyIncidence (row_spec)

private theorem scanned (src dst : Word w) (j n : ℕ) (m : Memory w) :
    StageFrame.Scanned j (j + n) (scan src dst j n m) := by
  induction n generalizing j m with
  | zero => exact .done _
  | succ n ih =>
    refine .next (by omega) (row_spec src dst j m).2.1 ?_
    simpa only [show j + 1 + n = j + (n + 1) by omega] using ih (j + 1) (after m
      (row src dst j m).events)

private theorem column_access (m : Memory w) (c : Fin 6)
    (roomT : ∀ c, (T.column c).val + rows Y c ≤ 2 ^ w) (roomU : ∀ c,
      (U.column c).val + rows Y c ≤ 2 ^ w) :
    LogAccess (ColumnCell Y T) (ColumnCell Y U) (columnScan Y T U c m) := by
  simpa only [reports, List.append_nil] using (reports_run Y T U [c] m).footprint roomT roomU

/-- Evaluate the chronological columns in their actual input memories. The
source and successor headers are below the copied cells throughout the run. -/
theorem raw (m : Memory w) (boundary : ℕ) (headBefore : head ≤ boundary)
    (roomT : ∀ c, (T.column c).val + rows Y c ≤ 2 ^ w) (roomU : ∀ c,
      (U.column c).val + rows Y c ≤ 2 ^ w)
    (fit : ∀ c, rows Y c < 2 ^ w)
    (source : ∀ x, ColumnCell Y T x → head ≤ x) (destination : ∀ x, ColumnCell Y U x → boundary ≤ x)
    (operands : ∀ mem : Memory w, (∀ x < boundary, mem x = m x) →
      ∀ c, Operands B base positions blocks t Y T U mem c) :
    SourceWalk (Window.Raw (A := scr) L base t 12) (visits B) m (reports Y T U allColumns m) := by
  have loop (cs : List (Fin 6)) (mem : Memory w) (retained : ∀ x < boundary, mem x = m x) :
      SourceWalk (Window.Raw (A := scr) L base t 12) (cs.map (visit B)) mem
        (reports Y T U cs mem) := by
    induction cs generalizing mem with
    | nil => exact .done _
    | cons c cs ih =>
      let rs := columnScan Y T U c mem
      have access := column_access Y T U mem c roomT roomU
      have op := operands mem retained c
      have initial : (visit B c).initial.eval pub st mem = 0 := rfl
      have native := (scan_native (T.column c) (U.column c) 0 (rows Y c) mem).1
      refine .next (rs := rs) ⟨12, List.replicate (rows Y c) [], le_rfl, ?_, op.supported⟩
        (ih _ (fun x hx => (after_outside mem access.2 (fun h =>
          (destination x h).not_gt hx)).trans (retained x hx)))
      refine ⟨by decide, ?_, ?_, fun a v h => source _ (access.1 a v h),
        fun a v h => headBefore.trans (destination _ (access.2 a v h))⟩
      · change runSegment (copyPass.table.instantiate w (fun i =>
        ((visit B c).params i).eval pub st mem)).program
          12 (some ((visit B c).initial.eval pub st mem)) mem _ = _
        rw [funext op.bank, initial]
        exact native
      · rw [op.stop, initial]
        simpa only [rs, columnScan, Nat.zero_add, Nat.cast_zero] using
          (scanned (T.column c) (U.column c) 0 (rows Y c) mem).toProgress (by simpa using fit c)
  have order : (allColumns.map (visit B)) = visits B := rfl
  exact order ▸ loop allColumns m (fun _ _ => rfl)

/-- Attach the six checked copies at their global program ordinals and retain
the exact reports whose post-memory contains the canonical successor graph. -/
theorem group_of_operands (m : Memory w) (boundary cap : ℕ) (ht : t < blocks)
    (endFit : endAddress L < 2 ^ w) (rowsCell : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory - 1).val = (levelWords L : Word w)) (clock : scanCap scr 12 ≤ cap)
    (headBefore : head ≤ boundary) (roomT : ∀ c, (T.column c).val + rows Y c ≤ 2 ^ w)
    (roomU : ∀ c, (U.column c).val + rows Y c ≤ 2 ^ w) (fit : ∀ c, rows Y c < 2 ^ w)
    (source : ∀ x, ColumnCell Y T x → head ≤ x) (destination : ∀ x, ColumnCell Y U x → boundary ≤ x)
    (operands : ∀ mem : Memory w, (∀ x < boundary, mem x = m x) →
      ∀ c, Operands B base positions blocks t Y T U mem c) :
    ∃ ps : List (Packet scr w), Group scr L base cap
      ((scr).initial.length + t * (scr).block.length + (window B).before.length)
        (directoryRows L) m ps ∧
      ps.map (fun p => p.stage.phase) = (window B).indices ∧
      ps.flatMap SourceWalk.Packet.reports = reports Y T U allColumns m := by
  have Hfit : head < 2 ^ w := (levelStart_mono L (Nat.zero_le _)).trans_lt endFit
  have bounds (j : Fin (scr).size) := SourceOnline.scanCap_clocks
    (p := ⟨HeaderPacket.attach scr j pub st m 12 [], m, []⟩) 12 le_rfl clock
  have live (j : Fin (visits B).length) : Window.ordinal (A := scr) t
    ((window B).index j) < directoryRows L := by
    rw [(window B).ordinal_index, BlockProgram.directory_rows, (scr).calendar_total]
    have pos := ((window B).position j).isLt
    have mul := Nat.mul_le_mul_right (scr).block.length ht
    rw [Nat.succ_mul] at mul
    omega
  exact (window B).group L base t rfl rfl Hfit cap 12 m _ (raw B base positions blocks t Y T U m
    boundary
    headBefore roomT roomU fit source destination operands) rowsCell pitch live
    (fun j _ => (bounds j).1) (fun j _ => (bounds j).2)

end CompressorRecords.RefreshCopyPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCopyGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => first + S.steps
local notation "nxt" => first + (S.steps + 1)
local notation "start" => arrayBase L cur
local notation "P" => Allocation.plan X (S.degreeExponent 0) (LevelRecipe.Shape.dH s)
  (LevelRecipe.Shape.ties s) (LevelRecipe.Shape.stride s) start
local notation "T" => Allocation.Plan.output P w
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "hE" => Nat.two_pow_pos S.expanderExponent
variable (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
local notation "Y" => dyadicRefreshNext X S.graph hE hC B.refresh S.port_order
  (And.right S.degree_bounds) choice
local notation "N" => State.positions Y * 2 ^ (S.degreeExponent 0)
local notation "U" => packedIncidence L w nxt N

section Frame

variable {B base positions blocks t X choice}

theorem Copied.frame {m : Memory w} {rs : List (Report w)} (copied : Copied B base positions
    blocks t X choice m rs)
    (x : ℕ) (away : x < incidenceStart L nxt ∨ incidenceStart L nxt + 6 * (N) ≤ x) :
    after m (eventLog rs) x = m x := after_outside m copied.write (by omega)

end Frame

/-- The old header, canonical successor head bank and physically populated
temporary graph suffice for all six real online launches. The block size
bound places their source and destination in disjoint reserved intervals. -/
theorem group (cap : ℕ) (m : Memory w) (old : IncidenceDirectory w)
    (ht : t < blocks) (size : X.positions ≤ positions) (fit : endAddress L < 2 ^ w)
    (rowsCell : m (pt).rows.val = (directoryRows L : BurstRAM.Word w))
    (pitch : m ((pt).directory - 1).val = (levelWords L : BurstRAM.Word w))
      (clock : scanCap scr 12 ≤ cap)
    (header : RefreshCore.Header (Fintype.card X.Base) g (levelStart L cur) start old m)
    (successor : TraversalHeaders.HeadBank L nxt (N) m) (rep : (T).Represents Y m) :
    ∃ ps : List (Packet scr w), Group scr L base cap
      ((scr).initial.length + t * (scr).block.length + (window B).before.length)
        (directoryRows L) m ps ∧
      ps.map (fun p => p.stage.phase) = (window B).indices ∧
      Copied B base positions blocks t X choice m (ps.flatMap SourceWalk.Packet.reports) := by
  have nextLive : nxt < (L).levels := by
    have h := Nat.mul_le_mul_left (S.steps + 1) ht
    change (S.steps + 1) * t + (S.steps + 1) < 1 + (S.steps + 1) * blocks
    rw [Nat.mul_succ] at h; omega
  let current : Fin (L).levels := ⟨cur, by omega⟩
  let next : Fin (L).levels := ⟨nxt, nextLive⟩
  have endOfPlan := (BlockLevelFit.refresh B base.val positions blocks current rfl X size
    fit).1.next
  have table0 : BlockLevelFit.tableStart L cur 0 = start := by
    simp only [BlockLevelFit.tableStart, Nat.zero_mul, Nat.add_zero]
  change (Allocation.plan X (S.degreeExponent 0) (s).dH (s).ties (s).stride
    (BlockLevelFit.tableStart L cur 0)).stop ≤
    levelStart L ((cur) + 1) at endOfPlan
  rw [table0, show (cur) + 1 = nxt by omega] at endOfPlan
  have separate := endOfPlan.trans (Nat.le_add_right (levelStart L nxt) (levelHeaderWords L))
  have count := dyadicRefreshNext_positions X S.graph hE hC B.refresh S.port_order
    (And.right S.degree_bounds) choice
  have degree := (Finset.le_sup (f := fun j : Fin (S.steps + 1) => 2 ^ S.degreeExponent j)
    (Finset.mem_univ 0)).trans (le_max_right (2 ^ S.portExponent) _)
  have capacity : N ≤ slotCapacity L := Nat.mul_le_mul (count.le.trans size) degree
  have geometry := CopyGeometry.packed X S.graph hE hC B.refresh S.port_order
    (And.right S.degree_bounds) choice
    (s).ties (s).stride L cur next separate fit capacity
  have earlier := levelStart_mono L (show cur ≤ nxt by omega)
  have firstHead := levelStart_mono L (show 0 ≤ nxt from Nat.zero_le _)
  have low := Window.lowCells (A := scr) L base rfl rfl ((levelStart_mono L
    (Nat.zero_le _)).trans_lt fit)
  have headerLength : levelHeaderWords L = 66 := rfl
  have data (mem : Memory w) (retained : ∀ x < incidenceStart L nxt, mem x = m x) (c : Fin 6) :
      Operands B base positions blocks t Y T U mem c := by
    have oldRead := header.keep (fun i hi => retained _ (by unfold incidenceStart; omega))
    have newRead := successor.keep (fun i hi => retained _ (by unfold incidenceStart; omega))
    have pitch' := (retained _ (low.2.trans_le (firstHead.trans (Nat.le_add_right ..)))).trans pitch
    have card := CopyGeometry.base_count X S.graph hE hC B.refresh S.port_order
      (And.right S.degree_bounds) choice
    obtain ⟨stop, bank, supp⟩ := RefreshCopyHeader.operands B X Y start old base positions blocks
      t mem
      oldRead newRead pitch' ht fit card geometry.slots c
    exact ⟨stop, bank, supp⟩
  obtain ⟨ps, packets, phases, hreports⟩ := group_of_operands B base positions blocks t Y T U m
    (incidenceStart L nxt) cap ht fit rowsCell pitch clock (firstHead.trans (Nat.le_add_right ..))
    geometry.roomT geometry.roomU geometry.rowsFit geometry.sourceAbove (fun x h =>
      (geometry.destination x h).1) data
  obtain ⟨run, rep', calls, cost, _, _⟩ := copy_directory Y T U m geometry.regions rep
  have access := run.footprint geometry.roomT geometry.roomU
  refine ⟨ps, packets, phases, ?_⟩
  rw [hreports]
  exact ⟨rfl, separate, endOfPlan.trans_lt ((levelStart_mono L nextLive.le).trans_lt fit), rep',
    fun a v hv => geometry.source _ (access.1 a v hv),
    fun a v hv => geometry.destination _ (access.2 a v hv), calls, cost.trans (congrArg
      (3 * ·) calls.symm)⟩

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
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementTrace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed placement arrays and the native degree - refresh trace

The owner, count and singleton preimage columns occupy three consecutive arrays.
Each source report writes the three cells of its ordinal and returns the next
ordinal. Thus a complete scan writes every address in the placement arena.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPlacement

open BurstRAM SourceTransport
open scoped Fin.CommRing

private theorem packed_fields {w start N : ℕ} (fit : start + 3 * N < 2 ^ w) :
    (packed w start N 0).val = N ∧ (packed w start N 1).val = start ∧
    (packed w start N 2).val = N ∧ (packed w start N 3).val = start + N ∧
    (packed w start N 4).val = 1 % (2 ^ w) ∧ (packed w start N 5).val = start + 2 * N := by
  have a : start < 2 ^ w := by omega
  have b : N < 2 ^ w := by omega
  have c : start + N < 2 ^ w := by omega
  have d : start + 2 * N < 2 ^ w := by omega
  exact ⟨Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,
    rfl,Nat.mod_eq_of_lt d⟩

theorem packed_values {w start N : ℕ} (fit : start + 3 * N < 2 ^ w) (one : 1 < 2 ^ w) :
    (packed w start N 0).val = N ∧ (packed w start N 1).val = start ∧
    (packed w start N 2).val = N ∧ (packed w start N 3).val = start + N ∧
    (packed w start N 4).val = 1 ∧ (packed w start N 5).val = start + 2 * N := by
  simpa only [Nat.mod_eq_of_lt one] using packed_fields fit

end CompressorRecords.RefreshPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected refresh placement packet

The fourth refresh window fills three consecutive arrays in table four.
The old scalar header gives the number of sites and its native table-head
bank gives the base. The output identifies the singleton preimages of the
selected term and retains the headers and controller words.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshPlacement

open BurstRAM BlockPlanner Compression Compression.DegreeRefresh
open DescriptorSpace PhaseRecipe Schedule SourceTransport SourceOnline
open PairSimulation.TraversalRows
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t : ℕ)

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => (first) + S.steps
local notation "start" => tableBase L (cur) (4 : Fin 6)

private theorem space {N : ℕ} (hN : N ≤ positions) (live : t < blocks)
    (fit : endAddress L < 2 ^ w) :
    start + 3 * N ≤ levelStart L (cur + 1) ∧ levelStart L (cur + 1) < 2 ^ w := by
  have size : 3 * N ≤ tableWords L := by
    rw [Nat.mul_comm]
    change N * 3 ≤ positions * (L).shape.slots * (L).shape.fields
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hN (BlockProgram.field_rates B base.val positions blocks).2.2.2
  have active : cur + 1 ≤ (L).levels := by
    have bound := Nat.mul_le_mul_left (S.steps + 1) live
    change (S.steps + 1) * t + S.steps + 1 ≤ 1 + (S.steps + 1) * blocks
    rw [Nat.mul_succ] at bound; omega
  exact ⟨(Nat.add_le_add_left size _).trans (tableEnd_le_nextLevel L (cur) (4 : Fin 6)),
    (levelStart_mono L active).trans_lt fit⟩

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeadReads (field)

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Traversal geometry after the final refresh publications

The placement scan fills table four before the metadata workers publish the
argument arena and stride. The final term and successor pointer publications
write offsets 36 through 40, disjoint from every traversal geometry field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPlacement

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule PortRefresh.TraversalHeaders
open scoped Fin.CommRing

/-- Geometry after the term and successor-head packets, using their exact
five-word footprint in the old header. -/
theorem keep_geometry_heads {w V g oldHead newHead start : ℕ}
    {A : PairSimulation.NodeArguments.Arena} {T U : IncidenceDirectory w} {m out : Memory w}
    (geom : Geometry V g oldHead newHead start A T U m)
    (gap : oldHead+66 ≤ newHead)
    (keep : ∀ x, x < oldHead+36 ∨ oldHead+41 ≤ x → out x = m x) :
    Geometry V g oldHead newHead start A T U out := by
  refine ⟨geom.oldRoom, geom.newRoom, (keep _ (.inl (by omega))).trans geom.vertices,
    (keep _ (.inl (by omega))).trans geom.residual, (keep _ (.inl (by omega))).trans geom.arena,
    (keep _ (.inl (by omega))).trans geom.stride,
    fun c => (keep _ (.inr (by omega))).trans (geom.oldIncidence c),
    fun c => (keep _ (.inr (by omega))).trans (geom.newIncidence c),
    (keep _ (.inr (by omega))).trans geom.scratch⟩

open _root_.OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement (space)

end CompressorRecords.RefreshPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementEmission
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The directory and pointers emitted by the refresh

The placement, DFS metadata and two pointer publications run consecutively.
The ordered singleton rows, their five traversal fields and the native term
table are all read from the final packet memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshPlacement

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule PhaseRecipe SourceOnline
open SelectedDirectoryHistory PairSimulation.TraversalRows SourceTransport
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t cap : ℕ)
variable (f : B.Entry → R) (hf : B.IsSolution f) (X : State S.portExponent (S.portExponent + g))
variable (c : Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => (first) + S.steps
local notation "head" => levelStart L (cur)
local notation "nextHead" => levelStart L (cur + 1)
local notation "st" => (levelStart L (first) : Word w)
local notation "start" => tableBase L (cur) (4 : Fin 6)
local notation "level" => selectedLevel B f hf X c sel
local notation "W₃" => BlockGroups.refresh B 3
local notation "W₄" => BlockGroups.refresh B 4
local notation "W₅" => BlockGroups.refresh B 5
local notation "off" => List.length (Script.initial scr) + t * List.length (Script.block scr)

open _root_.OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement (space)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PublishedHeads (offset_length)

private theorem offsets :
    (W₄).before.length = (W₃).before.length + 1 ∧
      (W₅).before.length = (W₄).before.length + 3 := by
  have len := BlockGroups.refreshParts_length B
  have h := offset_length (BlockGroups.refreshParts B) 3 (by rw [len]; decide)
  have k := offset_length (BlockGroups.refreshParts B) 4 (by rw [len]; decide)
  have one : ((BlockGroups.refreshParts B)[3]'(by rw [len]; decide)).length = 1 := rfl
  have three : ((BlockGroups.refreshParts B)[4]'(by rw [len]; decide)).length = 3 := rfl
  rw [one] at h
  rw [three] at k
  constructor
  · rw [BlockGroups.refresh_offset, BlockGroups.refresh_offset, Nat.add_assoc]
    exact congrArg (Nat.add _) h
  · rw [BlockGroups.refresh_offset, BlockGroups.refresh_offset, Nat.add_assoc]
    exact congrArg (Nat.add _) k

private theorem head_span : head + 66 ≤ start ∧ head + 66 ≤ nextHead := by
  have len : levelHeaderWords L = 66 := rfl
  have lo : head + 66 ≤ start := by unfold tableBase arrayBase incidenceStart; omega
  exact ⟨lo, lo.trans ((Nat.le_add_right ..).trans (tableEnd_le_nextLevel L (cur) (4 : Fin 6)))⟩

local notation "shape" => RefreshBlockPlan.shape B
local notation "arena" => arrayBase L (cur)
local notation "termVals" => BlockHeadStability.refreshTerms B
local notation "nextVals" => (fun _ : Fin 1 => LevelFields.atLevel (S.steps + 1))

set_option maxHeartbeats 1600000 in
-- The selected term and traversal share the dependent block memory and packet types.
/-- The final five pointer publications retain the selected directory and
record the native refresh term bank and physical successor header. -/
theorem install_tail (m : Memory w) (live : t < blocks) (size : X.positions ≤ positions)
    (fit : endAddress L < 2 ^ w) (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m (pub 1 - 1).val = (levelWords L : Word w)) (clock : scanCap scr 42 ≤ cap)
    (dH : ℕ) (header : LevelFields.Published L (cur) level dH m)
    (pointers : PortRefresh.TraversalHeaders.HeadBank L (cur) (level).oldSlots m) :
    ∃ ps, TailResult B base positions blocks t cap f hf X c sel m ps := by
  obtain ⟨ps, old⟩ := install_metadata B base positions blocks t cap f hf X c sel
    m live size fit rows pitch clock dH header pointers
  let mid := post m ps
  have span := head_span B base positions blocks t
  have before (x : ℕ) (hx : x < head) : mid x = m x := old.frame _ ⟨.inl (by omega),
    .inl (by omega), by omega, by omega⟩
  have lower := levelStart_mono L (Nat.zero_le (cur))
  have ctl := Window.lowCells (A := scr) L base rfl rfl
    ((levelStart_mono L (Nat.zero_le (L).levels)).trans_lt fit)
  have pitch₄ := (before _ (ctl.2.trans_le lower)).trans pitch
  have ready : PublishedHeads.Ready B base positions blocks t cap mid :=
    ⟨live, fit, (before _ (ctl.1.trans_le lower)).trans rows, pitch₄,
      by unfold scanCap at clock ⊢; omega⟩
  have pair := PublishedHeads.refresh_pair B ready
  obtain ⟨qs, group, labels, logs, tapes⟩ := pair.online
  have count : ps.length = 4 := by
    have h := congrArg List.length old.phases
    simp only [List.length_map, List.length_append, Window.indices, List.length_ofFn] at h
    exact h.trans (by rfl)
  have ord : off + (W₃).before.length + ps.length = off + (W₅).before.length := by
    obtain ⟨a, b⟩ := offsets B; omega
  let termMem := PublishedHeads.image pub st mid (head + 36) termVals
  let finalMem := PublishedHeads.image pub st termMem (head + 40) nextVals
  have eqn : post m (ps ++ qs) = finalMem := by
    rw [post_append, post, logs, SourceWalk.after_append]
    rfl
  have keep (x : ℕ) (hx : x < head + 36 ∨ head + 41 ≤ x) : post m (ps ++ qs) x = mid x :=
    (congrFun eqn x).trans (pair.frame _ hx)
  have hfit := (space B base positions blocks t size live fit)
  have pfit := hfit.1.trans_lt hfit.2
  obtain ⟨em, emBank⟩ := old.emits
  have owner : (em.dir.pub 1).val = start := by
    rw [emBank]; exact (packed_values pfit (by have := header.room; omega)).2.1
  have arrays : Agree (Directory.cells em.dir.pub) mid (post m (ps ++ qs)) := by
    intro x hx
    have lo := (Directory.cells_interval em.dir hx).1
    rw [owner] at lo
    exact (keep _ (.inr (by omega))).symm
  let e := em.transfer arrays
    (fun o ho => keep _ (.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega)))
    (fun o _ => keep _ (.inr (by omega)))
  have cap₄ := PublishedHeads.level_room B base positions blocks t S.steps live le_rfl fit
  have still (n : ℕ) (hn : n < 66) (hf : n < 15 ∨ 27 ≤ n) : mid (head + n) = m (head + n) :=
    old.frame _ ⟨.inl (by omega), by omega, by omega, by omega⟩
  have hdr : LevelFields.Published L (cur) level dH mid :=
    ⟨header.room, (still 0 (by decide) (.inl (by decide))).trans header.vertices,
      (still 1 (by decide) (.inl (by decide))).trans header.degree,
      (still 2 (by decide) (.inl (by decide))).trans header.lanes,
      (still 3 (by decide) (.inl (by decide))).trans header.residual,
      (still 4 (by decide) (.inl (by decide))).trans header.nextDegree,
      (still 5 (by decide) (.inl (by decide))).trans header.expander⟩
  have bank₄ : PortRefresh.TraversalHeaders.HeadBank L (cur) (level).oldSlots mid := by
    constructor
    · intro j
      have hj := j.isLt
      have hj' := still (54 + j.val) (by omega) (.inr (by omega))
      simpa only [incidenceHead, show (L).shape.scalarFields = 54 from rfl, Nat.add_assoc]
        using hj'.trans (by simpa only [incidenceHead,
          show (L).shape.scalarFields = 54 from rfl, Nat.add_assoc] using pointers.incidence j)
    · intro j
      have hj : j.val < 6 := j.isLt
      have h := still (54 + 6 + j.val) (by omega) (.inr (by omega))
      simpa only [tableHead, show (L).shape.scalarFields = 54 from rfl, Nat.add_assoc]
        using h.trans (by simpa only [tableHead,
          show (L).shape.scalarFields = 54 from rfl, Nat.add_assoc] using pointers.tables j)
  let ctx : PortRefresh.LevelRecipe.Context w := ⟨pub, st, mid⟩
  have entry : LevelFields.Entry L (first) pub st mid := ⟨rfl, pitch₄⟩
  have rd := RefreshCore.Header.ofPublished hdr bank₄ rfl (show 0 < 6 by decide) (by omega)
  have src := RefreshCore.Header.describes (s := shape) (X := X) (C := ctx)
    (F := BlockProgram.geometry B) rfl (0 : Fin 6) rfl entry rd
  have termAt := (PortRefresh.LevelRecipe.addresses (s := shape)
    (RefreshBlockPlan.input (BlockProgram.geometry B) S.steps (0 : Fin 6)) ctx X arena
    (packedIncidence L w (cur) (level).oldSlots) src).term_eq
  have termRead (j : Fin 4) : post m (ps ++ qs) (head + 36 + j.val) =
      (termVals j).eval pub st mid := by
    rw [eqn]
    have kept := pair.dataGroup.source.outside (head + 36 + j.val)
      (Or.inl (by have := j.isLt; omega))
    exact kept.trans (pair.termGroup.source.stored j)
  have midPitch := (pair.termGroup.source.outside (pub 1 - 1).val
    (Or.inl (ctl.2.trans_le (by omega)))).trans pitch₄
  have termEntry : LevelFields.Entry L (first) pub st termMem := ⟨rfl, midPitch⟩
  have nextStored := pair.dataGroup.source.stored (0 : Fin 1)
  have nextWord : post m (ps ++ qs) (head + 40) = (nextHead : Word w) := by
    rw [eqn]
    exact nextStored.trans ((LevelFields.eval_atLevel termEntry (S.steps + 1)).trans
      (congrArg (fun n : ℕ => (levelStart L n : Word w)) (Nat.add_assoc ..).symm))
  refine ⟨ps ++ qs, ?_⟩
  constructor
  · apply old.group.append
    rw [ord]; exact group
  · rw [List.map_append, old.phases, labels]; rfl
  · rw [List.flatMap_append, RAMBuckets.cost_append, old.charge, logs,
      PublishedHeads.pair_charge pub st mid head termVals nextVals]
  · exact ⟨e, emBank⟩
  · exact (termRead 0).trans termAt
  · exact termRead 1
  · exact termRead 2
  · exact termRead 3
  · exact nextWord
  · exact (keep _ (.inl (by omega))).trans old.recordWords
  · intro n newRows hlen bankNext
    exact keep_geometry_heads (old.geometry n newRows hlen bankNext) span.2 keep
  · intro n hlen
    exact (old.child n hlen).keep (fun x _ hx => keep x (.inl (by omega)))
  · rw [List.flatMap_append, old.tapes, tapes, ← List.replicate_add]
  · exact fun x hx hx' => (keep x hx').trans (old.frame x hx)

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshEmitAfter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The canonical incidence and traversal output following a selected refresh -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshEmit

open BurstRAM BlockPlanner Compression DescriptorSpace PortRefresh PhaseRecipe Schedule
open SourceOnline SourceTransport
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t cap : ℕ)
variable (f : B.Entry → R) (hf : B.IsSolution f) (X : State S.portExponent (S.portExponent + g))
local notation "he" => Nat.two_pow_pos S.expanderExponent
local notation "hc" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "hd" => And.right S.degree_bounds
variable (c : Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "level" => RefreshPlacement.selectedLevel B f hf X c sel
local notation "Y" => Refresh.dyadicRefreshNext X S.graph he hc B.refresh S.port_order hd c
local notation "N" => State.positions Y * 2 ^ (S.degreeExponent 0)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => (first) + S.steps
local notation "nxt" => (first) + (S.steps + 1)
local notation "start" => arrayBase L (cur)
local notation "orig" => packedIncidence L w (cur) (SelectedLevel.oldSlots level)
local notation "W₂" => BlockGroups.refresh B 2
local notation "W₃" => BlockGroups.refresh B 3
local notation "off" => List.length (Script.initial scr) + t * List.length (Script.block scr)

private theorem published_keep {layout : Layout} {idx dH : ℕ} {v : SelectedLevel B f hf}
    {m m' : Memory w} (old : LevelFields.Published layout idx v dH m)
    (kept : ∀ n < 6, m' (levelStart layout idx + n) = m (levelStart layout idx + n)) :
    LevelFields.Published layout idx v dH m' :=
  ⟨old.room, (kept 0 (by decide)).trans old.vertices, (kept 1 (by decide)).trans old.degree,
    (kept 2 (by decide)).trans old.lanes, (kept 3 (by decide)).trans old.residual,
    (kept 4 (by decide)).trans old.nextDegree, (kept 5 (by decide)).trans old.expander⟩

private theorem copy_paths {a b : ℕ} (Z : State a b) (T U : IncidenceDirectory w) (m : Memory w) :
    let rs := CopyIncidence.reports Z T U CopyIncidence.allColumns m
    branchPaths rs = List.replicate rs.length [] := by
  intro rs
  have h := (CopyIncidence.reports_work Z T U CopyIncidence.allColumns m).2.2
  exact List.map_eq_replicate_iff.mpr (fun r hr => (h r hr).2.2)

open _root_.OAI.Computability.VPVNP.CompressorRecords.PublishedHeads (offset_length)

set_option maxHeartbeats 900000 in
private theorem after_of_groups (mid : Memory w) (qs ps : List (Packet scr w))
    (grp : SourceOnline.Group scr L base cap (off + (W₂).before.length) (directoryRows L) mid qs)
    (lab : qs.map (fun p => p.stage.phase) = (W₂).indices)
    (copied : RefreshCopyPackets.Copied B base positions blocks t X c mid (qs.flatMap SourceWalk.Packet.reports))
    (done : RefreshPlacement.TailResult B base positions blocks t cap f hf X c sel (post mid qs) ps) :
    After B base positions blocks t cap f hf X c sel mid qs ps := by
  have len : qs.length = 6 := by
    have h := congrArg List.length lab
    simp only [List.length_map, Window.indices, List.length_ofFn] at h
    exact h
  have nps : ps.length = 9 := by
    have h := congrArg List.length done.phases
    simp only [List.length_map, List.length_append, Window.indices, List.length_ofFn] at h
    exact h.trans (by rfl)
  have offNext : off + (W₂).before.length + qs.length = off + (W₃).before.length := by
    have step := offset_length (BlockGroups.refreshParts B) 2
      (by rw [BlockGroups.refreshParts_length]; decide)
    have six : ((BlockGroups.refreshParts B)[2]'(by rw [BlockGroups.refreshParts_length]; decide)).length = 6 :=
      List.length_ofFn ..
    rw [six] at step
    rw [len, BlockGroups.refresh_offset, BlockGroups.refresh_offset]
    change off + (_ + ((BlockGroups.refreshParts B).take 2).flatten.length) + 6 =
      off + (_ + ((BlockGroups.refreshParts B).take 3).flatten.length)
    rw [step]; omega
  have qbits := PublishedHeads.chronological_tapes mid qs grp.chronological
  rw [copied.reports_eq, copy_paths] at qbits
  have allSites := Refresh.dyadicRefreshNext_positions X S.graph he hc B.refresh S.port_order hd c
  have vertices : Fintype.card (Y).Base ≤ (Y).positions := by
    unfold State.positions
    rw [Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have calls := copied.calls
  have le := Nat.mul_le_mul_right (2 ^ S.degreeExponent 0) vertices
  rw [allSites] at calls le
  have nextGroup : SourceOnline.Group scr L base cap (off + (W₂).before.length + qs.length)
      (directoryRows L) (post mid qs) ps :=
    Eq.mp (congrArg (fun i => SourceOnline.Group scr L base cap i (directoryRows L) (post mid qs) ps) offNext.symm) done.group
  refine ⟨grp.append nextGroup, ?_, ?_, ?_, ?_, copied, done⟩
  · rw [List.map_append, lab, done.phases]
  · rw [List.length_append, len, nps]
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact ScheduledTrace.packet_quiet_of_flat qbits p h
    · exact ScheduledTrace.packet_quiet_of_flat done.tapes p h
  · rw [List.flatMap_append, RAMBuckets.cost_append, copied.charge, done.charge, Nat.mul_add]
    have h := Nat.mul_le_mul_left 3 le
    linarith only [calls, h]


set_option maxHeartbeats 950000 in
/-- Complete every post-core window from the actual core's stored temporary graph. -/
theorem after_core_oai (termCap : ℕ) (m : Memory w) (rs : List (Report w)) (live : t < blocks)
    (size : X.positions ≤ positions) (fit : endAddress L < 2 ^ w)
    (clock : scanCap scr 42 ≤ cap) (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory - 1).val = (levelWords L : Word w))
    (dH : ℕ) (old : LevelFields.Published L (cur) level dH m)
    (oldHeads : TraversalHeaders.HeadBank L (cur) (level).oldSlots m)
    (newHeads : TraversalHeaders.HeadBank L (nxt) N m)
    (built : RefreshCore.Built B base positions blocks t X c termCap m rs) :
    ∃ copies publications,
      After B base positions blocks t cap f hf X c sel (after m (eventLog rs)) copies publications := by
  let mid := after m (eventLog rs)
  have space := RefreshPayloadHistory.Space.ofLayout B base positions blocks t X live size fit
  have next : cur + 1 = nxt := Nat.add_assoc ..
  have headerLo := space.header_before
  have stop := space.scratch_next
  rw [next] at stop
  have lo (x : ℕ) (hx : x < start) : mid x = m x :=
    after_outside m built.writes (fun h => hx.not_ge h.1)
  have hi (x : ℕ) (hx : levelStart L (nxt) ≤ x) : mid x = m x :=
    after_outside m built.writes (fun h => h.2.not_ge (stop.trans hx))
  have bank₁ := newHeads.keep (fun n _ => hi _ (Nat.le_add_right ..))
  have hdrFit := PublishedHeads.level_room B base positions blocks t S.steps live le_rfl fit
  have header := RefreshCore.Header.ofPublished old oldHeads rfl (show 0 < 6 by decide) (by omega)
  have data₁ := header.keep (m' := mid) (fun n hn => lo _ (by omega))
  have ctl := Window.lowCells (A := scr) L base rfl rfl
    ((levelStart_mono L (Nat.zero_le (L).levels)).trans_lt fit)
  have low := space.header_first
  have rows₁ := (lo _ (ctl.1.trans_le (by omega))).trans rows
  have pitch₁ := (lo _ (ctl.2.trans_le (by omega))).trans pitch
  have cap12 : scanCap scr 12 ≤ cap := by unfold scanCap at clock ⊢; omega
  obtain ⟨qs, grp, lab, copied⟩ := RefreshCopyPackets.group B base positions blocks t X c cap
    mid orig live size fit rows₁ pitch₁ cap12 data₁ bank₁ built.represents
  let out := post mid qs
  have tableEarly := space.array_before
  rw [next] at tableEarly
  have keep (x : ℕ) (hx : x < start) : out x = m x := by
    apply (copied.frame x (.inl (hx.trans_le (tableEarly.trans (Nat.le_add_right ..))))).trans
    exact lo x hx
  have hnew := published_keep B f hf old
    (m' := out) (fun n hn => keep _ (by omega))
  have heads₂ := oldHeads.keep (m' := out) (fun n hn => keep _ (by change n < 66 at hn; omega))
  have rows₂ := (keep _ (ctl.1.trans_le (by omega))).trans rows
  have pitch₂ := (keep _ (ctl.2.trans_le (by omega))).trans pitch
  obtain ⟨ps, done⟩ := RefreshPlacement.install_tail B base positions blocks t cap f hf X c sel
    out live size fit rows₂ pitch₂ clock dH hnew heads₂
  exact ⟨qs, ps, after_of_groups B base positions blocks t cap f hf X c sel mid qs ps grp lab copied done⟩

end CompressorRecords.RefreshEmit

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.after_core_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.after_core_oai.{u_1, u_2}
