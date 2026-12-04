-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan.Scheduled.width_footprints
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:28:51.615875+00:00
-- url     : https://prove2.me/submissions/baa6940c-6f9f-4936-ac67-368478288f55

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
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016
import Theorems.hex_24.hex_e1.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkBundlePlan_Scheduled_width_sources

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External accesses of the last five dense shrinking visits

The width scatter, both prefixes, the AB pass and the absolute-ID scatter
have increasing ordinal cursors. Their concrete read and write intervals
are derived from the shrinking run's allocated physical columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan.Scheduled

open BurstRAM Compression Compression.PackingData BundleWidthScatter ShrinkWidthFootprints
open SlotFillFootprint (InColumn)
open scoped Fin.CommRing Classical

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : ShrinkInput.Run X T start m)

local notation "Z" => ShrinkInput.plan X start
local notation "A" => ShrinkRankSpace.Shape.A (ShrinkInput.plan X start)
local notation "B" => ShrinkRankSpace.Shape.B (ShrinkInput.plan X start)
local notation "Q" => ShrinkRankSpace.Shape.Q (ShrinkInput.plan X start)
local notation "q" => ShrinkRankSpace.Shape.collectBank (ShrinkInput.plan X start) w
local notation "rankWord" => Fin.ofNat (2^w) (ShrinkRankSpace.Shape.ranks (ShrinkInput.plan X start))
local notation "W" => ShrinkInput.widthBase X start
local notation "s" => ShrinkWidthArena.scatterBank T q rankWord W
local notation "ab" => ShrinkWidthArena.abBank X T q rankWord W
local notation "acols" => MotifAbsolute.columns (absoluteBank Z w)

private theorem checked_mono {num : ℕ} {rd wr rd' wr' : ℕ → Prop} {rs : List (Report w)}
    (h : Checked num rd wr rs) (read : ∀ x, rd x → rd' x) (write : ∀ x, wr x → wr' x) :
    Checked num rd' wr' rs := ⟨h.1,fun a v he ↦ read a.val (h.2.1 a v he),fun a v he ↦ write a.val (h.2.2 a v he)⟩

/-- All five write ranges lie inside the fresh shrinking arena. The only
earlier read range is the original arc-width column. -/
theorem width_footprints_oai {abs : List (Report w)} (last : AbsoluteRun r abs)
    (lo : ℕ) (low : lo ≤ T.width.val) (room : ShrinkInput.stop X start < 2^w) :
    let rd := fun x ↦ lo ≤ x ∧ x < ShrinkInput.stop X start
    let wr := fun x ↦ start ≤ x ∧ x < ShrinkInput.stop X start
    Checked A rd wr r.scatter ∧ Checked (B*thickCount a) rd wr r.thickPrefixes ∧
    Checked (B*Q) rd wr r.cdPrefixes ∧ Checked (B*Q) rd wr r.abPieces ∧ Checked A rd wr abs := by
  let endAddr := ShrinkInput.stop X start
  let K := B*Q
  let ok (z len : ℕ) := start ≤ z ∧ z+len ≤ endAddr
  have rr := ShrinkInput.range_bounds X start
  have rankFit : (Z).stop < 2^w := rr.2.2.2.trans_lt room
  have hv := (Z).values T (ShrinkInput.placementBank X T start) Fintype.card_pos rankFit
  have wStart : start ≤ W := rr.1.trans (rr.2.1.trans rr.2.2.1)
  have wHead : (s 4).val = W := Nat.mod_eq_of_lt rankFit
  have wStride : (s 3).val = Q := hv.stride
  have endEq : endAddr = W+6*K+2*B := rfl
  have bound {z n x : ℕ} (hz : ok z n) (hx : InColumn z n x) : start ≤ x ∧ x < endAddr :=
    ⟨hz.1.trans hx.1,hx.2.trans_le hz.2⟩
  have head (z : ℕ) (hz : z ≤ endAddr) : (Fin.ofNat (2^w) z).val = z := Nat.mod_eq_of_lt (hz.trans_lt room)
  have ownerLe : start ≤ (Z).owner := rr.1.trans rr.2.1
  have own : (Z).owner+A ≤ (Z).gathered := by
    unfold ShrinkRankSpace.Shape.owner ShrinkRankSpace.Shape.gathered ShrinkRankSpace.Shape.ids ShrinkRankSpace.Shape.counts
    omega
  have key : (Z).key+A ≤ (Z).gathered := by
    unfold ShrinkRankSpace.Shape.key ShrinkRankSpace.Shape.gathered ShrinkRankSpace.Shape.ids ShrinkRankSpace.Shape.counts
    omega
  have ownKey : (Z).key = (Z).owner+A := rfl
  have rect : (Z).ranks = (Z).gathered+2*K := by
    change (Z).gathered+(2*B)*Q = (Z).gathered+2*(B*Q)
    rw [Nat.mul_assoc]
  have wEq : W = (Z).ranks+A := rfl
  have gHead : (acols 4).val = (Z).gathered := hv.gathered
  have aStride : (acols 3).val = Q := hv.stride
  have absoluteCols (i : Fin 3) : ok (acols (i.castAdd 2)).val A := by
    fin_cases i
    · change ok (Fin.ofNat (2^w) (Z).owner).val A; rw [head _ (by omega)]; change start ≤ _ ∧ (Z).owner+A ≤ endAddr; omega
    · change ok (Fin.ofNat (2^w) (Z).ranks).val A; rw [head _ (by omega)]; change start ≤ _ ∧ (Z).ranks+A ≤ endAddr; omega
    · change ok (Fin.ofNat (2^w) (Z).key).val A; rw [head _ (by omega)]; change start ≤ _ ∧ (Z).key+A ≤ endAddr; omega
  have widthOut : ok (s 4).val ((B+B)*(s 3).val) := by rw [wHead,wStride,Nat.add_mul]; change start ≤ W ∧ W+(K+K) ≤ endAddr; omega
  have absOut : ok (acols 4).val ((B+B)*(acols 3).val) := by rw [gHead,aStride,Nat.add_mul]; change start ≤ (Z).gathered ∧ (Z).gathered+(K+K) ≤ endAddr; omega
  have pb : ShrinkWidthArena.prefixBase X q W = W+2*K := by rw [ShrinkWidthArena.prefixBase,hv.stride]
  have abBase : ShrinkWidthArena.abBase X q W = W+2*K+2*K+2*B := by rw [ShrinkWidthArena.abBase,pb,hv.stride]
  have prefixHead (b : Bool) (i : Fin 3) :
      ((ShrinkWidthArena.prefixBank X T q rankWord W b) (i.natAdd 2)).val =
        (![if b then W+K else W,if b then W+2*K+K else W+2*K,
           if b then W+2*K+2*K+B else W+2*K+2*K] : Fin 3 → ℕ) i := by
    cases b <;> fin_cases i
    · change (Fin.ofNat (2^w) (s 4).val).val = W
      rw [wHead]; exact head _ (by omega)
    · change (Fin.ofNat (2^w) (ShrinkWidthArena.prefixBase X q W)).val = W+2*K
      rw [pb]; exact head _ (by omega)
    · change (Fin.ofNat (2^w) (ShrinkWidthArena.prefixBase X q W+2*(B*(s 3).val))).val = W+2*K+2*K
      rw [pb,wStride]; exact head _ (by change W+2*K+2*K ≤ endAddr; omega)
    · change (Fin.ofNat (2^w) ((s 4).val+B*(s 3).val)).val = W+K
      rw [wHead,wStride]; exact head _ (by change W+K ≤ endAddr; omega)
    · change (Fin.ofNat (2^w) (ShrinkWidthArena.prefixBase X q W+B*(s 3).val)).val = W+2*K+K
      rw [pb,wStride]; exact head _ (by change W+2*K+K ≤ endAddr; omega)
    · change (Fin.ofNat (2^w) (ShrinkWidthArena.prefixBase X q W+2*(B*(s 3).val)+B)).val = W+2*K+2*K+B
      rw [pb,wStride]; exact head _ (by change W+2*K+2*K+B ≤ endAddr; omega)
  have pr (b : Bool) (i : Fin 3) : ok ((ShrinkWidthArena.prefixBank X T q rankWord W b) (i.natAdd 2)).val
      (if i.val=2 then B else K) := by
    rw [prefixHead]; cases b <;> fin_cases i <;> simp [ok,endEq] <;> omega
  have abHd : (ab 3).val = W+2*K+2*K+2*B := by
    change (Fin.ofNat (2^w) (ShrinkWidthArena.abBase X q W)).val = _
    rw [abBase,head _ (by omega)]
  have abOff : (ab 4).val = W+2*K+2*K+2*B+K := by
    change (Fin.ofNat (2^w) (ShrinkWidthArena.abBase X q W+K)).val = _
    rw [abBase,head _ (by omega)]
  have abStride : (ab 1).val = Q := hv.stride
  have abOut (i : Fin 2) : ok (ab (i.natAdd 3)).val (B*(ab 1).val) := by
    rw [abStride]; fin_cases i
    · change ok (ab 3).val K; rw [abHd]; change start ≤ _ ∧ _ ≤ endAddr; omega
    · change ok (ab 4).val K; rw [abOff]; change start ≤ _ ∧ _ ≤ endAddr; omega
  have old := r.greedy.old 5
  change T.width.val+A ≤ start at old
  have read {x : ℕ} (h : start ≤ x ∧ x < endAddr) : lo ≤ x ∧ x < endAddr := ⟨by omega,h.2⟩
  have prefixCoverage (b : Bool) :
      let pp := ShrinkWidthArena.prefixBank X T q rankWord W b
      (∀ x, prefixReads pp B x → lo ≤ x ∧ x < endAddr) ∧
      ∀ x, prefixWrites pp B x → start ≤ x ∧ x < endAddr := by
    intro pp
    have stride : (pp 1).val = Q := hv.stride
    constructor
    · intro x hx; apply read; rcases hx with h | h
      · rw [stride] at h; exact bound (pr b 0) h
      · exact bound (pr b 2) h
    · intro x hx; rcases hx with h | h
      · rw [stride] at h; exact bound (pr b 1) h
      · exact bound (pr b 2) h
  obtain ⟨ws,ts,us,bs,as⟩ := width_sources r last room
  dsimp only
  refine ⟨checked_mono ws ?_ (fun _ h ↦ bound widthOut h),
    checked_mono ts (prefixCoverage false).1 (prefixCoverage false).2,
    checked_mono us (prefixCoverage true).1 (prefixCoverage true).2,
    checked_mono bs (fun _ h ↦ read (bound (pr false 2) h)) ?_,
    checked_mono as ?_ (fun _ h ↦ bound absOut h)⟩
  · rintro x ⟨i,h⟩; fin_cases i
    · exact read (bound (absoluteCols 0) h)
    · exact read (bound (absoluteCols 1) h)
    · change InColumn T.width.val A x at h
      exact ⟨low.trans h.1,h.2.trans_le (old.trans (wStart.trans rr.2.2.2))⟩
  · rintro x ⟨i,h⟩; exact bound (abOut i) h
  · rintro x ⟨i,h⟩; exact read (bound (absoluteCols i) h)

end CompressorRecords.ShrinkBundlePlan.Scheduled

end VPVNP
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan.Scheduled.width_footprints_oai := @OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan.Scheduled.width_footprints_oai
