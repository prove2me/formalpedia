-- Prove2me | solution 1 for OAI.Computability.VPVNP.PairSimulation.ShrinkResidentHeaders.Words.of_tail
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:55:10.426301+00:00
-- url     : https://prove2.me/submissions/2f02d260-ddde-486d-9767-a6de751e5c71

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
import Definitions.hex_e2.hex_fa.Def_OAIQ684E037

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native row planners for the five shrinking slot passes

The template fixes the degree, consumed colors, tag count and subdivisions
for this substep. The planner reads the current base and residual lane counts,
the heads of the selected input tables, and the start of scratch space. It
computes each pass's exclusive stop and every address in its public bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotLevel.Recipe

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe
open scoped Fin.CommRing
open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotOwners

variable {w : ℕ}

theorem eval_counts (T : Template) (I : Inputs) {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}
    {bases lanes : ℕ} {h : Heads} (read : Reads I pub state m bases lanes h) :
    (counts T I).map (fun e ↦ e.eval pub state m) =
      (countValues (T.shape bases lanes) h).map (fun n : ℕ ↦ (n : Word w)) := by
  simp only [counts, Counts.map, countValues, Expr.mul, Expr.add, Expr.eval, BinaryOp.eval,
    read.bases_eq, read.lanes_eq, read.scratch_eq, ← Nat.cast_mul, ← Nat.cast_add]
  rfl

end CompressorRecords.SlotLevel.Recipe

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

private theorem bundle_heads (h : Inputs B i.val pub state mem original) :
    let st := i.val
    let d := a i
    let o := origin B i
    same pub state mem original (ShrinkBundlePlan.owner st d o) ∧
    same pub state mem original (ShrinkBundlePlan.ranks st d o) ∧
    same pub state mem original (ShrinkBundlePlan.ids st d o) ∧
    same pub state mem original (ShrinkBundlePlan.sorted st d o) ∧
    same pub state mem original (ShrinkBundlePlan.prefixStart st d o) ∧
    same pub state mem original (ShrinkBundlePlan.abStart st d o) ∧
    same pub state mem original (ShrinkBundlePlan.absoluteCD st d o) ∧
    same pub state mem original (ShrinkBundlePlan.blockSize st d) := by
  simp only [same,ShrinkBundlePlan.absoluteCD,ShrinkBundlePlan.prefixStart,ShrinkBundlePlan.abStart,
    ShrinkBundlePlan.totalStart,ShrinkBundlePlan.sorted,ShrinkBundlePlan.ranks,ShrinkBundlePlan.gathered,
    ShrinkBundlePlan.ids,ShrinkBundlePlan.counts,ShrinkBundlePlan.owner,ShrinkBundlePlan.preliminary,
    ShrinkBundlePlan.rectangle,ShrinkBundlePlan.bucketCount,ShrinkBundlePlan.blockSize,ShrinkBundlePlan.bundles,
    GreedyLevelPlan.greedyStop,GreedyLevelPlan.zeroAddress,GreedyLevelPlan.shiftBase,GreedyLevelPlan.offsetBase,
    recordsEnd,firstRecord,sites,slots,origin,eval_add,eval_mul,eval_lit,h.arena,h.vertex,h.deg,h.lane,h.residual,
    and_self]

private theorem selected_heads (h : Inputs B i.val pub state mem original) :
    let c := chosen B i
    let terms := ShrinkBundlePlan.termInputs i.val (a i) (origin B i)
    same pub state mem original c.termBase ∧ same pub state mem original (ShrinkTermRecipe.dense (a i) terms) ∧
    same pub state mem original (SelectedPlan.roleBase c) ∧ same pub state mem original (SelectedPlan.layoutCell c) := by
  have hab := (bundle_heads B i h).2.2.2.2.2.1
  simp only [same,chosen,ShrinkBlockInputs.selectedInputs,SelectedPlan.roleBase,SelectedPlan.placementBase,
    SelectedPlan.layoutCell,SelectedPlan.scoreBase,ShrinkTermRecipe.term,ShrinkTermRecipe.dense,ShrinkTermRecipe.count,
    ShrinkTermRecipe.bundles,ShrinkBundlePlan.termInputs,sites,eval_add,eval_mul,eval_lit,
    h.vertex,h.deg,h.lane,h.residual,hab,and_self]

private theorem slot_heads (h : Inputs B i.val pub state mem original) :
    let ar := BlockProgram.arena B i.val 3
    let c := SlotLevel.Recipe.counts (ShrinkBlockInputs.slotTemplate i)
      (ShrinkBlockInputs.slotInputs B (F B) i (origin B i) ar)
    same pub state mem original c.rows ∧ same pub state mem original c.inverse := by
  simp only [same,SlotLevel.Recipe.counts,ShrinkBlockInputs.slotInputs,ShrinkBlockInputs.newSites,
    eval_add,eval_mul,eval_lit,h.arena,h.vertex,h.residual,and_self]

variable {offset N : ℕ}

set_option maxHeartbeats 1200000 in
theorem shrink_data_stable (entry : Entry L first pub state original)
    (room : levelStart L (first+i.val)+66 ≤ 2^w) (pitch : (pub 1-1).val < levelStart L (first+i.val)+36)
    (lo : 36 ≤ offset) (hi : offset+N ≤ 54)
    (frame : Agree (PublishedHeads.Outside (levelStart L (first+i.val)+offset) N) mem original) (j : Fin 14) :
    let rhs := BlockDataHeads.values B (F B) i (origin B i) (BlockProgram.arena B i.val 1)
      (BlockProgram.arena B i.val 2) (BlockProgram.arena B i.val 3) j
    rhs.eval pub state mem = rhs.eval pub state original := by
  have h := readInputs B entry room pitch lo hi frame
  obtain ⟨owner,ranks,ids,sorted,pref,ab,_,size⟩ := bundle_heads B i h
  obtain ⟨_,dense,role,_⟩ := selected_heads B i h
  obtain ⟨rows,inverse⟩ := slot_heads B i h
  have inter : same pub state mem original (BlockSlices.intervals i (BlockProgram.arena B i.val 2)) := by
    simp only [same,BlockSlices.intervals,slots,sites,eval_add,eval_mul,eval_lit,h.arena,h.vertex,h.deg,h.lane]
  have abHead : same pub state mem original ((ShrinkBundlePlan.abParams i.val (a i) (origin B i)) 4) := by
    change same pub state mem original ((ShrinkBundlePlan.abStart i.val (a i) (origin B i)).add
      (ShrinkBundlePlan.blockSize i.val (a i)))
    simp only [same,eval_add,ab,size]
  fin_cases j
  · exact h.next
  · exact inverse
  · exact inter
  · exact h.arena 1
  · exact owner
  · exact ranks
  · exact ids
  · exact dense
  · exact sorted
  · exact pref
  · exact ab
  · exact abHead
  · exact role
  · exact rows

end CompressorRecords.BlockHeadStability

end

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

variable {k : Type*} [_root_.Field k] {S : Compression.BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t step offset : ℕ) (rhs : Fin N → Expr)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock prog * t
local notation "head" => levelStart L (first+step)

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

end CompressorRecords.PublishedHeads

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledTail
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three terminal DFS publication windows of a shrink

Starting at the actual memory after the slot construction, the metadata
writer emits its twelve old-header operands and two successor words. The
term and data writers then fill eighteen old-header words. Each report is
from the installed phase at its chronological ordinal.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledTail

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe Schedule Compression SourceOnline SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t cap : ℕ) (i : Fin S.steps)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock prog * t
local notation "oldHead" => levelStart L (first+i.val)
local notation "newHead" => levelStart L (first+(i.val+1))
local notation "Packet₀" => SourceOnline.Packet prog w

variable {g : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g)) (m : Memory w)

private theorem header_gap : oldHead+66 ≤ newHead := by
  have size : levelHeaderWords L = 66 := rfl
  rw [show first+(i.val+1)=(first+i.val)+1 by omega]
  simp only [levelStart,Nat.succ_mul,levelWords,size]
  omega

variable {B base positions blocks t cap i X m}

theorem Result.outside {ms ps : List Packet₀} (r : Result B base positions blocks t cap i X m ms ps) (x : ℕ)
    (metaOutside : x < oldHead+15 ∨ oldHead+27 ≤ x) (headOutside : x < oldHead+36 ∨ oldHead+54 ≤ x)
    (baseOutside : x ≠ newHead+14) (roleOutside : x ≠ newHead+27) :
    post m ps x = m x := by
  rw [r.image]
  have d := r.published.dataGroup.source.outside x (by unfold PublishedHeads.Outside; omega)
  have h := r.published.termGroup.source.outside x (by unfold PublishedHeads.Outside; omega)
  exact d.trans (h.trans (r.baseFields.outside x metaOutside baseOutside roleOutside))

theorem Result.next_data {ms ps : List Packet₀} (r : Result B base positions blocks t cap i X m ms ps)
    (x : ℕ) (lo : newHead+28 ≤ x) : post m ps x = m x := by
  have := header_gap B base positions blocks t i
  apply r.outside <;> omega

end CompressorRecords.ShrinkScheduledTail

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the fixed shrinking block's live slot operands

The cyclic successor table follows the eight role words. The four
subdivision words follow the cyclic table. These expressions agree with the
allocation supplied to the native preparation and ordered-slot workers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBlockInputs

open BurstRAM PhaseRecipe Compression SlotLevel ShrinkSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (F : DescriptorSpace.Shape) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (origin slotArena : Expr) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w)

local notation "ev" => Expr.eval pub state m
local notation "s" => levelShape (b := b i) X

/-- Every compiled slot head agrees with the native head used on the current selected branch. -/
theorem slotInputs_reads (role start : ℕ)
    (bases : ev (LevelFields.vertices i.val) = (Fintype.card X.Base : Word w))
    (lanes : ev (LevelFields.residualLanes i.val) = (2^g : ℕ))
    (oldArc : ev (SelectedPlan.roleBase (selectedInputs B F i origin)) = (role : Word w))
    (arena : ev slotArena = (start : Word w)) :
    SlotLevel.Recipe.Reads (slotInputs B F i origin slotArena) pub state m (Fintype.card X.Base) (2^g)
      (ShrinkOutput.heads s role start) := by
  have count : ev (newSites i) = (sites s : Word w) := by
    change ev (LevelFields.vertices i.val) * ((2^(Shrink.J (a i)) : ℕ) * ev (LevelFields.residualLanes i.val)) = _
    rw [bases,lanes,← Nat.cast_mul,← Nat.cast_mul]; rfl
  have cyclic : ev (slotArena.add (.lit 8)) = ((start+8 : ℕ) : Word w) := by
    change ev slotArena+8 = _; rw [arena,Nat.cast_add]; rfl
  have subdiv : ev ((slotArena.add (.lit 8)).add (newSites i)) = ((start+8+sites s : ℕ) : Word w) := by
    change ev (slotArena.add (.lit 8)) + ev (newSites i) = _
    rw [cyclic,count,← Nat.cast_add]
  refine ⟨bases,lanes,oldArc,arena,subdiv,cyclic,?_⟩
  change ev ((slotArena.add (.lit 8)).add (newSites i)) + 4 = ((start+8+sites s+4 : ℕ) : Word w)
  rw [subdiv]
  exact (Nat.cast_add (start+8+sites s) 4).symm

/-- These are the two persistent addresses published for subsequent endpoint lookup. -/
theorem endpoint_heads (role start : ℕ)
    (read : SlotLevel.Recipe.Reads (slotInputs B F i origin slotArena) pub state m (Fintype.card X.Base) (2^g)
      (ShrinkOutput.heads s role start)) :
    let counts := SlotLevel.Recipe.counts (slotTemplate i) (slotInputs B F i origin slotArena)
    ev counts.rows = (rowsHead s (ShrinkOutput.heads s role start) : Word w) ∧
      ev counts.inverse = (inverseHead s (ShrinkOutput.heads s role start) : Word w) := by
  intro c
  have eq := SlotLevel.Recipe.eval_counts (slotTemplate i) (slotInputs B F i origin slotArena) read
  exact ⟨congrArg SlotLevel.Recipe.Counts.rows eq,congrArg SlotLevel.Recipe.Counts.inverse eq⟩

end CompressorRecords.ShrinkBlockInputs

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCallABI
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register operands of a selected shrinking map

The locator keeps the old header and the popped node. After the hidden pass
the shared registers also hold the geometry pointer, histogram and the start
of the scratch beyond the leaf verifier stacks. The resident scan supplies
the selected motif ordinal. All descriptor expressions use these six live
words and the external level metadata.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCallABI

open BurstRAM BurstRAM.PrivateRAM CompressorRecords CompressorRecords.PhaseRecipe
open Compression Compression.ShrinkMotif MotifConversion
open scoped Fin.CommRing

variable {w p r : ℕ} (c : Config w p r) (common : Fin 24 ↪ Fin r)


variable {a g : ℕ} (X : State a (packingLaneBits a g)) (m : X.packingData.Motif)
  (degree n rowEnd labels : ℕ) (level : Word w) (mem : Memory w)

section Metadata

open DescriptorSpace BlockPlanner Schedule
variable {K : Type*} [_root_.Field K] {S : BlockSchedule K} (B : S.Templates)
  (base : Word w) (positions blocks t step : ℕ) (role : BlockMetadata.Role)
  (fields : BlockMetadata.Fields)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "first" => Script.levelsPerBlock scr * t
local notation "head" => levelStart L (first + step)

/-- The third DFS payload word copies the original problem length into
the old-level header actually selected by the locator. -/
theorem length_published {before : Memory w} {oldSites : ℕ} {rs : List (Report w)}
    (installed : BlockMetadata.Published B base positions blocks t step role fields before
      oldSites rs)
    (rows : before (pt).rows.val = (directoryRows L : Word w))
    (firstRoom : levelStart L 0 + 29 < 2 ^ w)
    (initial : before (levelStart L 0 + 29) = (n : Word w)) :
    after before (eventLog rs) (head + 17) = (n : Word w) := by
  have ptr : BlockHeaderPlan.firstHeader.eval (pt).data (levelStart L first : Word w) before =
      (levelStart L 0 : Word w) :=
    BlockHeaderPlan.firstHeader_eval L base before _ (Fin.cast_val_eq_self _).symm rows
  have h := installed.payload 2
  change after before (eventLog rs) (head + 15 + 2) =
    before ((BlockHeaderPlan.firstHeader.eval (pt).data (levelStart L first : Word w) before) +
      (29 : Word w)).val at h
  rw [ptr, ← show ((levelStart L 0 + 29 : ℕ) : Word w) = (levelStart L 0 : Word w) + 29 by simp,
    Fin.val_natCast, Nat.mod_eq_of_lt firstRoom, initial] at h
  simpa only [Nat.add_assoc] using h

end Metadata

end PairSimulation.ShrinkCallABI

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCallPublished
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A resident map's header after the native level publications

Four term words are written first, followed by fourteen data heads. Their
reports keep the old incidence and DFS metadata outside those intervals.
The bundle ranker and term recipe identify the addresses stored at the
actual offsets for AB slices and the selected term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCallHeader

open Compression Compression.PackingData CompressorRecords BurstRAM CompressorRecords.PhaseRecipe
open CompressorRecords.DescriptorSpace
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ}
local notation "a" => ShrinkBlockInputs.a i
variable (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (sel : X.ShrinkSelection B.shrink) (T : IncidenceDirectory w) (origin : ℕ)

local notation "term" => ShrinkInput.termHead (w := w) X origin
local notation "dense" => ShrinkInput.demandHead (w := w) X origin
local notation "side" => X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth sel
local notation "Z" => ShrinkInput.plan X origin
local notation "q" => ShrinkRankSpace.Shape.collectBank Z w
local notation "wb" => ShrinkInput.widthBase X origin
local notation "abStart" => ShrinkWidthArena.abBase X q wb
local notation "F" => BlockProgram.geometry B
local notation "initial" => BlockProgram.arena B i.val 0
local notation "tr" => BlockHeadStability.shrinkTerms B i
local notation "dr" => BlockDataHeads.values B F i initial (BlockProgram.arena B i.val 1)
  (BlockProgram.arena B i.val 2) (BlockProgram.arena B i.val 3)

private noncomputable local instance instDecidableEqBase_1_rf1706e_1 : DecidableEq X.Base := Classical.decEq _
variable (L : Layout) (first : ℕ) (pub : Fin 5 → Word w) (state : Word w) (before : Memory w)
local notation "here" => levelStart L (first + i.val)
local notation "mid" => PublishedHeads.image pub state before (here + 36) tr
local notation "out" => PublishedHeads.image pub state mid (here + 40) dr

private theorem recipe_heads {mem : Memory w}
    (h : ShrinkBundlePlan.Reads X F i.val initial pub state mem origin T)
    (space : (Z).stop < 2 ^ w) :
    (ShrinkTermRecipe.term a (ShrinkBundlePlan.termInputs i.val a initial)).eval pub state mem =
      term ∧
    (ShrinkTermRecipe.dense a (ShrinkBundlePlan.termInputs i.val a initial)).eval pub state mem =
      dense := by
  let pars := ShrinkBundlePlan.termInputs i.val a initial
  have described := ShrinkBundlePlan.term_input X h space
  have dt := ShrinkTermRecipe.eval_term pars X pub state mem described
  have dd := ShrinkTermRecipe.eval_dense pars X pub state mem described
  have size := (Z).values T (ShrinkInput.placementBank X T origin) Fintype.card_pos space
  have stride : (q 4).val = (Z).Q := size.stride
  have startEq : abStart + 2 * ShrinkTermRecipe.M X = ShrinkInput.stop X origin := by
    change (wb + 2 * ((Z).B * (q 4).val) + 2 * ((Z).B * (q 4).val) + 2 * (Z).B) +
      2 * ((Z).B * (Z).Q) = wb + 6 * ((Z).B * (Z).Q) + 2 * (Z).B
    rw [stride]; ring
  rw [startEq] at dt dd
  exact ⟨dt, dd⟩

set_option maxHeartbeats 1200000 in
-- Identify every selected field in the two dependent publication walks.
/-- The two chronological publication walks give the canonical resident
header. The chosen score cell and the two DFS pointers are read at their
own actual locations in the preceding memory. -/
theorem Level.of_publications (older stride bankBase : ℕ)
    (header : ShrinkHeaderReads.Header i X T origin L first before)
    (entry : LevelFields.Entry L first pub state before)
    (pitch : (pub 1 - 1).val < here + 36)
    (dfs : before (here + 14) = (older : Word w) ∧ before (here + 15) = (stride : Word w))
    (scoreWord : before (((ShrinkInput.termEnd X origin 10 + 2 : ℕ) : Word w)).val =
      ((side).toNat : Word w))
    (tableFit : here + 61 < 2 ^ w) (tableWord : before (here + 61) = (bankBase : Word w))
    (space : (Z).stop < 2 ^ w)
    (terms : PublishedHeads.Published L pub state before (here + 36)
      (fun j : Fin 4 ↦ LevelFields.address i.val (36 + j.val)) tr)
    (data : PublishedHeads.Published L pub state mid (here + 40)
      (fun j : Fin 14 ↦ LevelFields.address i.val (40 + j.val)) dr) :
    Level X B.shrink sel (here : Word w) out T origin older stride bankBase := by
  have unchanged (n : ℕ) (hn : n < 36 ∨ 54 ≤ n) : out (here + n) = before (here + n) := by
    exact (data.outside _ (by unfold PublishedHeads.Outside; omega)).trans
      (terms.outside _ (by unfold PublishedHeads.Outside; omega))
  have atTerm (j : Fin 4) : out (here + (36 + j.val)) = (tr j).eval pub state before := by
    rw [← Nat.add_assoc]
    exact (data.outside _ (.inl (by have := j.isLt; omega))).trans (terms.stored j)
  have atData (j : Fin 14) : out (here + (40 + j.val)) = (dr j).eval pub state mid := by
    rw [← Nat.add_assoc]; exact data.stored j
  have middle (n : ℕ) (hn : n < 36 ∨ 40 ≤ n) : mid (here + n) = before (here + n) :=
    terms.outside _ (by unfold PublishedHeads.Outside; omega)
  have readMid : ShrinkHeaderReads.Header i X T origin L first mid :=
    ⟨header.room, (middle _ (by decide)).trans header.vertices, (middle _ (by decide)).trans
      header.degree, (middle _ (by decide)).trans header.lanes,
      (middle _ (by decide)).trans header.residual, fun j ↦ (middle _ (Or.inr (by omega))).trans
      (header.incidence j), (middle _ (by decide)).trans header.scratch⟩
  have entered : LevelFields.Entry L first pub state mid :=
    ⟨entry.pointer, (terms.outside _ (.inl pitch)).trans entry.pitch⟩
  have read := header.reads B entry
  have read' := readMid.reads B entered
  have th := (recipe_heads B i X T origin pub state read space).1
  have dh := (recipe_heads B i X T origin pub state read' space).2
  have ranks := ShrinkBundlePlan.head_values X read'
  let pars := ShrinkBundlePlan.termInputs i.val a initial
  have n := ShrinkTermRecipe.eval_count pars X pub state before
    (ShrinkBundlePlan.term_input X read space)
  have score : (SelectedPlan.layout (ShrinkBlockInputs.selectedInputs B F i initial)).eval
      pub state before = ((side).toNat : Word w) := by
    change before (((ShrinkTermRecipe.term a pars).eval pub state before +
      (ShrinkTermRecipe.count a pars).eval pub state before * ((10 : ℕ) : Word w)) + 2).val = _
    rw [th, n]
    have address : (term + (ShrinkTermRecipe.M X : Word w) * ((10 : ℕ) : Word w)) + 2 =
        ((ShrinkInput.termEnd X origin 10 + 2 : ℕ) : Word w) := by
      change ((((ShrinkInput.stop X origin + 2 * ShrinkTermRecipe.M X : ℕ) : Word w) +
        (ShrinkTermRecipe.M X : Word w) * ((10 : ℕ) : Word w)) + 2) =
        ((ShrinkInput.stop X origin + 2 * ShrinkTermRecipe.M X + ShrinkTermRecipe.M X * 10 + 2 :
          ℕ) : Word w)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [address]
    exact scoreWord
  have abHead : (BlockProgram.arena B i.val 1).eval pub state mid = (bankBase : Word w) :=
    (LevelFields.eval_scalar entered i.val 61 tableFit).trans
      ((middle _ (by decide)).trans tableWord)
  have addr (n : ℕ) (hn : n ≤ 59) : (((here : Word w) + (n : Word w))).val = here + n := by
    rw [← Nat.cast_add, Fin.val_natCast, Nat.mod_eq_of_lt (by have := header.room; omega)]
  have ten : (tr 1).eval pub state before = ((10 : ℕ) : Word w) := rfl
  have co : T.column 3 = T.actualOut := rfl
  have ci : T.column 4 = T.actualIn := rfl
  have cw : T.column 5 = T.width := rfl
  constructor
  · simpa only [Nat.cast_zero] using (congrArg out (addr 0 (by decide))).trans
      ((unchanged _ (by decide)).trans header.vertices)
  · simpa only [Nat.cast_one] using (congrArg out (addr 1 (by decide))).trans
      ((unchanged _ (by decide)).trans header.degree)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 2 (by decide))).trans
      ((unchanged _ (by decide)).trans header.lanes)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 3 (by decide))).trans
      ((unchanged _ (by decide)).trans header.residual)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 14 (by decide))).trans
      ((unchanged _ (by decide)).trans dfs.1)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 15 (by decide))).trans
      ((unchanged _ (by decide)).trans dfs.2)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 36 (by decide))).trans
      ((atTerm 0).trans th)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 37 (by decide))).trans
      ((atTerm 1).trans ten)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 38 (by decide))).trans
      ((atTerm 2).trans score)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 43 (by decide))).trans
      ((atData 3).trans abHead)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 44 (by decide))).trans
      ((atData 4).trans ranks.owner)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 45 (by decide))).trans
      ((atData 5).trans ranks.ranks)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 46 (by decide))).trans
      ((atData 6).trans ranks.ids)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 47 (by decide))).trans
      ((atData 7).trans dh)
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 57 (by decide))).trans
      ((unchanged _ (by decide)).trans ((header.incidence 3).trans co))
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 58 (by decide))).trans
      ((unchanged _ (by decide)).trans ((header.incidence 4).trans ci))
  · simpa only [Nat.cast_ofNat] using (congrArg out (addr 59 (by decide))).trans
      ((unchanged _ (by decide)).trans ((header.incidence 5).trans cw))

end PairSimulation.ShrinkCallHeader

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkPublishedSupplyWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four published addresses used to read surviving shrink operands

The absolute motif directory is the last word of the term publication.
The next level, inverse-slot table and interval bank are the first three
words of the following data publication. The latter reads the memory
left by the term publisher.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkPublishedSupplyWords

open BurstRAM Compression CompressorRecords CompressorRecords.DescriptorSpace
open CompressorRecords.BlockPlanner CompressorRecords.PhaseRecipe CompressorRecords.Schedule
open CompressorRecords.ShrinkBlockInputs CompressorRecords.SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks t : ℕ)

local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pub" => Ports.data (Workspace.ports (arity (Script.catalog prog)) base)
local notation "first" => Script.levelsPerBlock prog * t
local notation "cur" => first + i.val
local notation "old" => levelStart L cur
local notation "next" => levelStart L (first + (i.val + 1))
local notation "st" => (levelStart L first : Word w)
local notation "tab" => (fun j : Fin 6 ↦ tableBase L cur j)
local notation "term" => ShrinkInput.termHead (w := w) X (tab 0)
local notation "sh" => ShrinkSlots.levelShape (b := b i) X
local notation "role" => SelectedArena.roleBase X term (10 : Word w)
local notation "alloc" => ShrinkSliceSweep.selectedAllocation B.shrink X sel term 10 (tab 2)
  (SlotLevel.Shape.subdivisions sh)
local notation "geometry" => BlockProgram.geometry B
local notation "arena" => BlockProgram.arena B i.val

private theorem gap : old + 66 ≤ next := by
  have size : levelHeaderWords L = 66 := rfl
  rw [show first + (i.val + 1) = cur + 1 by omega]
  simp only [levelStart, Nat.succ_mul, levelWords, size]
  omega

set_option maxHeartbeats 1500000 in
-- Reducing the three packet images unfolds the installed block and its fourteen data expressions.
/-- Recover the four published words from the three chronological packet groups
and the physical header and table pointers present at their entry. -/
theorem of_tail {cap : ℕ} {mem : Memory w} {ms ps : List (Packet prog w)}
    (T : IncidenceDirectory w) (header : ShrinkHeaderReads.Header i X T (tab 0) L first mem)
    (tables : ∀ j : Fin 6, mem (old + (60 + j.val)) = (tab j : Word w))
    (pitch : mem (pub 1 - 1).val = (levelWords L : Word w))
    (live : t < blocks) (sites : X.positions ≤ positions) (fit : endAddress L < 2 ^ w)
    (run : ShrinkScheduledTail.Result B base positions blocks t cap i X mem ms ps) :
    Stored B i X sel base positions blocks cur (post mem ps) := by
  let afterMeta := post mem ms
  have sep := gap B i base positions blocks t
  have room := PublishedHeads.level_room B base positions blocks t i.val live i.isLt.le fit
  have controls := Window.lowCells (A := prog) L base rfl rfl
    ((levelStart_mono L (Nat.zero_le _)).trans_lt fit)
  have early : (pub 1 - 1).val < old := controls.2.trans_le (levelStart_mono L (Nat.zero_le _))
  have entry : LevelFields.Entry L first pub st afterMeta :=
    ⟨rfl, (run.baseFields.outside _ (.inl (by omega)) (by omega) (by omega)).trans pitch⟩
  have saved (n : ℕ) (hn : n ≤ 65) (free : n < 15 ∨ 27 ≤ n) :
      afterMeta (old + n) = mem (old + n) :=
    run.baseFields.outside _ (by omega) (by omega) (by omega)
  have hdr : ShrinkHeaderReads.Header i X T (tab 0) L first afterMeta :=
    ⟨header.room, (saved 0 (by decide) (by decide)).trans header.vertices,
      (saved 1 (by decide) (by decide)).trans header.degree,
      (saved 2 (by decide) (by decide)).trans header.lanes,
      (saved 3 (by decide) (by decide)).trans header.residual,
      fun c ↦ (saved _ (by have := c.isLt; omega) (Or.inr (by omega))).trans (header.incidence c),
      (saved 60 (by decide) (by decide)).trans header.scratch⟩
  have table (j : Fin 6) : (arena j).eval pub st afterMeta = (tab j : Word w) := by
    have hj := j.isLt
    exact (LevelFields.eval_scalar entry i.val (60 + j.val) (by omega)).trans
      ((saved _ (by omega) (Or.inr (by omega))).trans (tables j))
  let chosen := selectedInputs B geometry i (arena 0)
  have space := ShrinkOutput.table_space B i X base positions blocks t live sites fit
  have vals := (SelectedTailPackets.header_values B i X T (tab 0) pub st afterMeta hdr entry
    space.termRoom (by omega) (fun _ ↦ True) trivial (fun _ _ ↦ trivial)).1
  have rd := hdr.reads B entry
  have roleAt := SelectedPlan.roles_head chosen X _ T term pub st afterMeta vals
  have slotAt := slotInputs_reads B geometry i X (arena 0) (arena 3) pub st afterMeta role (tab 3)
    rd.vertices rd.residual roleAt (table 3)
  have inv := (endpoint_heads B geometry i X (arena 0) (arena 3) pub st afterMeta role (tab 3)
    slotAt).2
  have intervals : (BlockSlices.intervals i (arena 2)).eval pub st afterMeta =
      ((alloc).widthEnd : Word w) := by
    change (arena 2).eval pub st afterMeta + (4 * chosen.oldSlots.eval pub st afterMeta) *
      (BlockSlices.subdivisionSum i : Word w) =
      ((tab 2 + (DemandRAM.absoluteCount X * 4) * BlockSlices.subdivisionSum i : ℕ) : Word w)
    rw [table, vals.slots, DemandRAM.count_eq X]
    push_cast
    ring
  have termRead := run.published.termGroup.source.stored (3 : Fin 4)
  have dataRead (j : Fin 14) : post mem ps (old + 40 + j.val) =
      (PublishedHeads.dataValues B i j).eval pub st afterMeta := by
    rw [run.image]
    apply (run.published.dataGroup.source.stored j).trans
    exact BlockHeadStability.shrink_data_stable B i entry room (by omega) (offset := 36) (N := 4)
      le_rfl (by decide) run.published.termGroup.source.outside j
  constructor
  · rw [run.image]
    apply (run.published.dataGroup.source.outside _ (.inl (by omega))).trans
    exact termRead.trans (ShrinkBundlePlan.head_values X rd).absoluteCD
  · rw [Nat.add_assoc first i.val 1]
    exact (dataRead 0).trans (LevelFields.eval_atLevel entry (i.val + 1))
  · exact (dataRead 1).trans inv
  · exact (dataRead 2).trans intervals

end PairSimulation.ShrinkPublishedSupplyWords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resident shrinking headers from the native publication groups

The old level's descriptor and term words are read in the memory reached
after the three terminal groups. The length word and directory pointers
are retained with that level through the subsequent selected passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkResidentHeaders

open BurstRAM Compression CompressorRecords DescriptorSpace BlockPlanner PhaseRecipe Schedule
open ShrinkBlockInputs ShrinkScheduledTail SourceOnline SourceTransport
open scoped Fin.CommRing

variable {K : Type*} [_root_.Field K] {S : BlockSchedule K} {B : S.Templates}
variable {w g : ℕ} {base : Word w} {positions blocks t cap : ℕ} {i : Fin S.steps}
variable {X : State (a i) (packingLaneBits (a i) g)} {sel : SelectedScore.Selection B X}
variable {m : Memory w} {T : IncidenceDirectory w}
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock prog * t
local notation "cur" => first + i.val
local notation "head" => levelStart L cur
local notation "nxt" => levelStart L (first + (i.val + 1))
local notation "tab" => (fun j : Fin 6 ↦ tableBase L cur j)
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Ports.data pt
local notation "st" => (levelStart L first : Word w)
local notation "term" => ShrinkInput.termHead (w := w) X (tab 0)
local notation "step" => (10 : Word w)
local notation "score" => SelectedArena.origin X term step + 2
local notation "layer" => Fin.val (m (head + 14))

variable {ms ps : List (SourceOnline.Packet (BlockProgram.script B) w)}
variable (tail : Result B base positions blocks t cap i X m ms ps)

private noncomputable local instance instDecidableEqBase_rf1706e_1 : DecidableEq X.Base := Classical.decEq _
private theorem header_gap : head + 66 ≤ nxt := by
  have sz : levelHeaderWords L = 66 := rfl
  rw [← Nat.add_assoc]
  simp only [levelStart, Nat.succ_mul, levelWords, sz]
  omega

include tail in
/-- All the old fields consumed by a party are recovered from the actual
metadata and head publications, including the selected score cell. -/
theorem oldLevel (live : t < blocks) (size : X.positions ≤ positions) (fit : endAddress L < 2 ^ w)
    (header : ShrinkHeaderReads.Header i X T (tab 0) L first m)
    (bank : PortRefresh.TraversalHeaders.HeadBank L cur (DemandRAM.oldCount X) m)
    (pitch : m (pub 1 - 1).val = (levelWords L : Word w))
    (read : ShrinkOutput.ScheduledReadbacks B i X sel base positions blocks t T m) :
    ShrinkCallHeader.Level X B.shrink sel (head : Word w) (post m ps) T (tab 0) layer
      (B.recordLimit + 2) (tab 1) := by
  have gap : head + 66 ≤ nxt := header_gap
  have hc : head + 66 ≤ 2 ^ w := PublishedHeads.level_room B base positions blocks t i.val live
    i.isLt.le fit
  have keep (j : ℕ) (hj : j ≤ 65) (outside : j < 15 ∨ 27 ≤ j) :
      post m ms (head + j) = m (head + j) :=
    tail.baseFields.outside _ (by omega) (by omega) (by omega)
  have hdr : ShrinkHeaderReads.Header i X T (tab 0) L first (post m ms) :=
    ⟨header.room, (keep 0 (by decide) (by decide)).trans header.vertices,
     (keep 1 (by decide) (by decide)).trans header.degree,
     (keep 2 (by decide) (by decide)).trans header.lanes,
     (keep 3 (by decide) (by decide)).trans header.residual,
     fun j ↦ (keep _ (by have := j.isLt; omega) (.inr (by omega))).trans (header.incidence j),
     (keep 60 (by decide) (by decide)).trans header.scratch⟩
  have firstRoom := (levelStart_mono L (Nat.zero_le cur)).trans_lt (by omega : head < 2 ^ w)
  have low := Window.lowCells (A := prog) L base rfl rfl firstRoom
  have prior : (pub 1 - 1).val < head :=
    low.2.trans_le (levelStart_mono L (Nat.zero_le cur))
  have entry : LevelFields.Entry L first pub st (post m ms) :=
    ⟨rfl, (tail.baseFields.outside _ (by omega) (by omega) (by omega)).trans pitch⟩
  have sp := ShrinkOutput.table_space B i X base positions blocks t live size fit
  have termRoom := sp.termRoom
  let N := ShrinkTermSelection.bundles X * ShrinkTermSelection.ranks (a i)
  change ShrinkInput.stop X (tab 0) + 2 * N + N * 10 < 2 ^ w at termRoom
  have word : (term).val = ShrinkInput.stop X (tab 0) + 2 * N := Nat.mod_eq_of_lt (by omega)
  have ten : (step).val = 10 := Nat.mod_eq_of_lt (by omega : (10 : ℕ) < 2 ^ w)
  have matchScore : score = ShrinkInput.termEnd X (tab 0) 10 + 2 := by
    change (term).val + ShrinkTermInputs.motifCount X * (step).val + 2 = _
    rw [word, ten, ShrinkTermSelection.motifCount_eq]
    rfl
  have afterHead : head + 66 ≤ tab 0 := by
    change head + 66 ≤ head + 66 + 6 * slotCapacity L + 0 * tableWords L
    omega
  have pastHead : head + 66 ≤ score := by
    have h := afterHead.trans (ScorePackets.start_le_term i X (tab 0) sp.termRoom)
    unfold SelectedArena.origin
    omega
  have beforeNext : score < nxt := by
    have bound := (ShrinkOutput.old_bounds i X term step).2.2.trans_le sp.selectedWithin
    have hi := tableEnd_le_nextLevel L cur (0 : Fin 6)
    rw [Nat.add_assoc] at hi
    exact bound.trans_le hi
  have sfit : score < 2 ^ w := by
    have h := PublishedHeads.level_room B base positions blocks t (i.val+1) live i.isLt fit
    omega
  have recorded : post m ms (((ShrinkInput.termEnd X (tab 0) 10 + 2 : ℕ) : Word w)).val =
      ((X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth sel).toNat :
        Word w) := by
    rw [← matchScore, Fin.val_natCast, Nat.mod_eq_of_lt sfit]
    exact (tail.baseFields.outside _ (by omega) (by omega) (by omega)).trans read.resident.chosen
  have stride : post m ms (head + 15) = ((B.recordLimit + 2 : ℕ) : Word w) :=
    tail.baseFields.payload 0
  have oldBase : post m ms (head + 14) = (layer : Word w) :=
    (keep 14 (by decide) (by decide)).trans (by simp)
  have table : post m ms (head + 61) = (tab 1 : Word w) :=
    (keep 61 (by decide) (by decide)).trans (bank.tables (1 : Fin 6))
  have planRoom : (ShrinkInput.plan X (tab 0)).stop < 2 ^ w := by
    change ShrinkInput.widthBase X (tab 0) + _ + _ + _ + _ < 2 ^ w at termRoom
    change ShrinkInput.widthBase X (tab 0) < _
    omega
  rw [tail.image]
  exact ShrinkCallHeader.Level.of_publications B i X sel T (tab 0) L first pub st (post m ms)
    layer (B.recordLimit + 2) (tab 1) hdr entry (by omega) ⟨oldBase, stride⟩ recorded (by omega)
    table planRoom tail.published.termGroup.source tail.published.dataGroup.source

include tail in
/-- The original length, copied into metadata cell 17, survives the term
and data publishers which follow that copy. -/
theorem lengthWord (n : ℕ) (rows : m (pt).rows.val = (directoryRows L : Word w))
    (firstRoom : levelStart L 0 + 29 < 2 ^ w) (initial : m (levelStart L 0 + 29) = (n : Word w)) :
    post m ps (head + 17) = (n : Word w) :=
  (tail.metaCell _ (.inl (by omega))).trans
    (ShrinkCallABI.length_published n B base positions blocks t i.val .shrink
      (BlockMetadata.shrinkFields B i) tail.baseFields rows firstRoom initial)

end PairSimulation.ShrinkResidentHeaders

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentHeaderWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Chronological retention of a shrinking level's resident header -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkResidentHeaders

open BurstRAM Compression CompressorRecords DescriptorSpace BlockPlanner SourceOnline ShrinkSlots
open SourceTransport ShrinkBlockInputs Schedule
open scoped Fin.CommRing

variable {K : Type*} [_root_.Field K] {S : BlockSchedule K} (B : S.Templates)
variable (i : Fin S.steps) {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (sel : SelectedScore.Selection B X) (base : Word w) (positions blocks cur n : ℕ)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "sh" => levelShape (b := b i) X

variable {B i X sel base positions blocks cur n}
variable {m out : Memory w}

open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.TraversalHeaders (HeadBank.keep_pointers)

section Production

variable {t cap : ℕ}
local notation "prog" => BlockProgram.script B
local notation "start" => Script.levelsPerBlock prog * t
local notation "atOld" => start + i.val
local notation "oldHead" => levelStart L atOld
local notation "newHead" => levelStart L (atOld + 1)
local notation "tableAt" => (fun j : Fin 6 ↦ tableBase L atOld j)
local notation "oldInc" => packedIncidence L w atOld (DemandRAM.oldCount X)
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Ports.data pt
variable {ms ps : List (SourceOnline.Packet (BlockProgram.script B) w)}

private noncomputable local instance instDecidableEqBase_rf1706e_2 : DecidableEq X.Base := Classical.decEq _
/-- Capture the old and successor pointer words from the actual three terminal
publication groups. The successor pitch is supplied by the next selected pass. -/
theorem Words.of_tail_oai (tail : ShrinkScheduledTail.Result B base positions blocks t cap i X m ms ps)
    (header : ShrinkHeaderReads.Header i X oldInc (tableAt 0) L start m)
    (oldBank : PortRefresh.TraversalHeaders.HeadBank L atOld (DemandRAM.oldCount X) m)
    (nextBank : PortRefresh.TraversalHeaders.HeadBank L (atOld + 1) (actualCount sh) m)
    (read : ShrinkOutput.ScheduledReadbacks B i X sel base positions blocks t oldInc m)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m (pub 1 - 1).val = (levelWords L : Word w))
    (initial : m (levelStart L 0 + 29) = (n : Word w))
    (live : t < blocks) (size : X.positions ≤ positions) (fit : endAddress L < 2 ^ w) :
    Words B i X sel base positions blocks atOld n (post m ps) := by
  have room := PublishedHeads.level_room B base positions blocks t i.val live i.isLt.le fit
  have newRoom := PublishedHeads.level_room B base positions blocks t (i.val + 1) live i.isLt fit
  have gap : oldHead + 66 ≤ newHead := before_next
  have low := levelStart_mono L (Nat.zero_le atOld)
  have eqn : start + (i.val + 1) = atOld + 1 := (Nat.add_assoc ..).symm
  rw [eqn] at newRoom
  have stable (j : ℕ) (small : j < 66) (metadata : j < 15 ∨ 27 ≤ j)
      (published : j < 36 ∨ 54 ≤ j) : post m ps (oldHead + j) = m (oldHead + j) := by
    apply tail.outside
    · omega
    · omega
    · rw [eqn]; omega
    · rw [eqn]; omega
  refine ⟨?_, lengthWord tail n rows (by omega) initial,
    fun j ↦ (stable _ (by have := j.isLt; omega) (.inr (by omega))
      (.inl (by have := j.isLt; omega))).trans (read.hidden.heads j),
    ShrinkPublishedSupplyWords.of_tail B i X sel base positions blocks t oldInc header
      (fun j ↦ by
        have h := oldBank.tables j
        change m (oldHead + 60 + j.val) = _ at h
        rw [← Nat.add_assoc]
        exact h)
      pitch live size fit tail, ?_, by omega, by omega⟩
  · rw [stable 14 (by decide) (by decide) (by decide)]
    exact oldLevel tail live size fit header oldBank pitch read
  · apply HeadBank.keep_pointers nextBank
    intro j lo _
    apply tail.next_data
    rw [eqn]
    change 54 ≤ j at lo
    omega

end Production

end PairSimulation.ShrinkResidentHeaders

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.PairSimulation.ShrinkResidentHeaders.Words.of_tail_oai.{u_1} := @OAI.Computability.VPVNP.PairSimulation.ShrinkResidentHeaders.Words.of_tail_oai.{u_1}
