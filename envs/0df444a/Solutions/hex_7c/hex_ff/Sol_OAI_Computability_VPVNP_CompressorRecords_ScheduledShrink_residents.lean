-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.residents
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:53:07.601982+00:00
-- url     : https://prove2.me/submissions/de2919b2-587a-4a19-9ac2-aae8691963cb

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
import Theorems.hex_ef.hex_71.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkResidentPackets_physical_group

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the sorted width and field-start rectangles

The dense demand array and term records can be allocated beyond the old
width tables. Any scan that preserves the preceding addresses then keeps
the six width and field-start columns required by the interval kernels.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandFrame

open Compression Compression.PackingData BurstRAM

variable {w B k q : ℕ}

private theorem cell_lt {base head stride : ℕ} (b : Fin B) (i : Fin k) (hs : k ≤ stride)
    (h : base+B*stride ≤ head) : base+b.val*stride+i.val < head := by
  have row := Nat.mul_le_mul_right stride b.isLt
  rw [Nat.succ_mul] at row
  have := i.isLt
  omega

variable {V H T L : Type} {d c n : ℕ} [AddCommGroup H] [AddCommGroup T] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype T] [Fintype L]
variable [DecidableEq V] [DecidableEq T] [DecidableEq L]
variable {P : PackingData V H T L d c} {site : Site V T L ≃ Fin n} {old : Arc V H T L d c → ℕ}
variable {dd : P.ThickNumbering} {cd : P.BundleNumbering} {thick cdRows ab : Fin 5 → BurstRAM.Word w}

/-- The six source columns still represent the same old widths and starts
after the dense demand and term phases. -/
theorem retain {mem out : Memory w} {head : ℕ}
    (stored : DemandWidths.Stored P site old dd cd thick cdRows ab mem)
    (earlier : Before (n*d) (2^c*d/4) (pieceCount d c) thick cdRows ab head)
    (keep : ∀ a < head, out a = mem a) :
    DemandWidths.Stored P site old dd cd thick cdRows ab out := by
  let idx := BundleLists.portIndex (d := d) site
  refine ⟨fun b i => ?_,fun b i => ?_,fun b x => ?_,fun b x => ?_,⟨fun b i => ?_,fun b i => ?_⟩⟩
  · rw [keep _ (cell_lt (idx b) i earlier.thickRanks earlier.thickWidths)]; exact stored.thickWidths b i
  · rw [keep _ (cell_lt (idx b) i earlier.cdRanks earlier.cdWidths)]; exact stored.cdWidths b i
  · rw [keep _ (cell_lt (idx b) (dd b x) earlier.thickRanks earlier.thickStarts)]; exact stored.thickStarts b x
  · rw [keep _ (cell_lt (idx b) (cd b x) earlier.cdRanks earlier.cdStarts)]; exact stored.cdStarts b x
  · rw [keep _ (cell_lt (idx b) i earlier.abRanks earlier.abWidths)]; exact stored.ab.widths b i
  · rw [keep _ (cell_lt (idx b) i earlier.abRanks earlier.abStarts)]; exact stored.ab.starts b i

end CompressorRecords.ShrinkDemandFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockABSliceFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "p" => ShrinkInput.piecesBank X T start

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

end CompressorRecords.BlockSlices

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval tables of an admitted shrinking branch

The surviving sweep reads the physical term rows emitted by the fused term
verifier in precisely its dense bundle order. The source bits and rounded
pieces needed for AB slicing come from the other columns of that same
post-memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM Compression MotifGrid MotifBlocks MotifConversion ShrinkMotif
open scoped Classical

variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "M" => ((Fintype.card X.Base*(2^(Shrink.J a)*2^g))*2^a)*PackingData.pieceCount (2^a) (Shrink.colors a)

/-- Extra calls between term selection and slicing may update the chosen-layout
cell and scores. Equality at the ten term words suffices for the width sweep. -/
theorem terms_after (term : Word w) (stride widthBase : ℕ) (subdiv : Fin 4 → ℕ)
    (s : X.ShrinkSelection F) (prior next : Memory w)
    (ht : Terms X.packingData X.shrinkNumber sites (selectedAllocation F X s term stride widthBase subdiv)
      F X.packingWidth s prior)
    (frame : ∀ i : Fin M, ∀ j < 10, let base := Fin.ofNat (2^w) (term.val+i.val*stride)
      next (base.val+j) = prior (base.val+j)) :
    Terms X.packingData X.shrinkNumber sites (selectedAllocation F X s term stride widthBase subdiv)
      F X.packingWidth s next := by
  intro i
  obtain ⟨grid,rep,payload⟩ := ht i
  let b := Fin.ofNat (2^w) (term.val+i.val*stride)
  have read (j : ℕ) (h : j < 10) : next (b.val+j) = prior (b.val+j) := frame i j h
  exact ⟨(read 0 (by decide)) ▸ grid,(read 1 (by decide)) ▸ rep,
    fun j => (show next (b.val+2+j.val) = prior (b.val+2+j.val) by
      simpa only [Nat.add_assoc] using read (2+j.val) (by have := j.isLt; omega)) ▸ payload j⟩

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentPhysicalFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Persistent inputs and succeeding level fields after the resident group

The six publications target offsets 30 through 35. The data workers
target only table five. The current scalar inputs, both sets of incidence
heads, all six old table heads, and all of table zero retain their values.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner DescriptorSpace SourceTransport
open ShrinkResidentLayout
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (base : Word w) (positions blocks : ℕ)
local notation "A" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks

/-- The finite header and table readbacks follow from the exact footprint of
the physical group and the capacity of table five. -/
theorem physical_frame (old : Fin (L).levels) (size : X.positions ≤ positions) (room : endAddress L < 2^w)
    (abs role : Word w) (side : Bool) (m out : Memory w)
    (keep : ∀ x, ¬ Mutable (values (plan B i) X (tableBase L old (5 : Fin 6)) (levelStart L old) abs role side) x →
      out x = m x) : PhysicalFrame B base positions blocks old m out := by
  let header := levelStart L old
  let start := tableBase L old (0 : Fin 6)
  let first := tableBase L old (5 : Fin 6)
  let D := values (plan B i) X first header abs role side
  have cap : X.positions*ShrinkLevelSpace.tableFactor S ≤ tableWords L := by
    change _ ≤ positions*(BlockProgram.allocationShape B).slots*(BlockProgram.allocationShape B).fields
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul size (BlockProgram.field_rates B base.val positions blocks).1
  have endData : (layout X first).endAddr ≤ levelStart L (old.val+1) :=
    (ShrinkLevelSpace.resident_table S i X start first w).2.trans
      ((Nat.add_le_add_left cap _).trans (tableEnd_le_nextLevel L old (5 : Fin 6)))
  have headLow : levelStart L 0 ≤ header := levelStart_mono L (Nat.zero_le _)
  have firstArray : header+66 ≤ start := by
    change header+66 ≤ header+66+6*slotCapacity L+0*tableWords L
    omega
  have order : start+tableWords L ≤ first := tableEnd_le_tableBase L old (a := (0 : Fin 6)) (b := (5 : Fin 6)) (by decide : (0 : Fin 6)<5)
  have dataNext := (layout X first).ranges false
  obtain ⟨b,c,r,e⟩ := dataNext
  change first ≤ (layout X first).owner false at b
  have cells := Window.lowCells («A» := BlockProgram.script B) L base (BlockProgram.layout_arity B ..).symm rfl
    ((levelStart_mono L (Nat.zero_le (L).levels)).trans_lt room)
  have early (x : ℕ) (h : x < first) (d : x < header+30 ∨ header+36 ≤ x) : out x = m x := by
    apply keep
    rintro (hw|hh)
    · exact (Nat.not_le_of_gt h) hw.1
    · change header+30 ≤ x ∧ x < header+36 at hh
      omega
  refine ⟨early _ (by have := cells.1; omega) (.inl (by have := cells.1; omega)),
    early _ (by have := cells.2; omega) (.inl (by have := cells.2; omega)),
    fun j hj => early _ (by omega) (.inl (by omega)),fun j lo hi => early _ (by omega) (.inr (by omega)),
    ?_,?_,fun x lo hi => early x (hi.trans_le order) (.inr (by omega)),?_⟩
  · intro c
    change out (header+54+c.val) = m (header+54+c.val)
    exact early _ (by have := c.isLt; omega) (.inr (by omega))
  · intro a
    change out (header+54+6+a.val) = m (header+54+6+a.val)
    exact early _ (by have := a.isLt; omega) (.inr (by omega))
  · intro x lo
    apply keep
    rintro (hw|hh)
    · change first ≤ x ∧ x < (layout X first).endAddr at hw
      omega
    · change header+30 ≤ x ∧ x < header+36 at hh
      omega

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputRetained
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the selected preimages below the output workspace

Each packed site's child ordinal is strictly below the common capacity
of a preimage row. Preserving memory through the end of the contiguous
count and row tables therefore preserves the full preimage directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression BurstRAM
open scoped Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (term stride : Word w)

theorem preimages_retained {layout : Bool} {before after : Memory w}
    (h : ShrinkPreimages.Directory X layout (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) before)
    (frame : ∀ j < SelectedFinish.stop X term stride, after j = before j) :
    ShrinkPreimages.Directory X layout (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) after := by
  have length (v : Shrink.Packed X.Base a g) : (ShrinkPreimages.children X layout v).length = ShrinkPreimages.capacity a := by
    change Fintype.card {x : Shrink.Old X.Base a g // v = X.packingData.placement layout x} = _
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => eq_comm))).trans
      (X.packingData.card_placement (by omega) layout v)
  have hcount : (SelectedFinish.counts X term stride).val ≤ SelectedFinish.countStart X term stride := Nat.mod_le ..
  have hrow : (SelectedFinish.rows X term stride).val ≤ SelectedFinish.rowStart X term stride := Nat.mod_le ..
  constructor
  · intro v
    have idx : (Shrink.packedIndex X.baseIndex v).val < ShrinkPreimages.newCount X := (Shrink.packedIndex X.baseIndex v).isLt
    rw [frame]; exact h.count v
    unfold SelectedFinish.stop SelectedFinish.rowStart; omega
  · intro v j
    have hj := j.isLt.trans_le (length v).le
    have hi := Nat.mul_le_mul_right (ShrinkPreimages.capacity a) (Shrink.packedIndex X.baseIndex v).isLt
    rw [Nat.succ_mul] at hi
    change _ ≤ ShrinkPreimages.newCount X * ShrinkPreimages.capacity a at hi
    rw [← ShrinkPreimages.oldCount_eq X] at hi
    rw [frame]; exact h.child v j
    unfold SelectedFinish.stop; omega

end CompressorRecords.ShrinkOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentTerms
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected shrinking rows in the allocated output pass

The post-selection readback uses the cardinal-length motif order. The
split worker uses the state numbering of the same ordered motifs. Their
ten-word rows and all eight supply coordinates coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif MotifBlocks MotifGrid MotifConversion
open BurstRAM ShrinkSliceSweep
open scoped Classical

variable {a b g w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k}
variable (B : S.Templates) (X : State a (packingLaneBits a g))
variable (term stride selectors : Word w) (role retained : ℕ)

set_option maxHeartbeats 1200000 in
theorem resident_terms (sel : SelectedScore.Selection B X) (mem : Memory w)
    (hs : SelectedScore.Stored B X sel (SelectedScore.headAt X (SelectedArena.scoreTables X term stride selectors)) mem) :
    let T := splitBank (b := b) X B.shrink sel term stride.val role retained
    Terms X.packingData X.shrinkNumber (Shrink.packedIndex X.baseIndex) T B.shrink X.packingWidth sel mem := by
  intro T i
  let m := (ShrinkMotifOrder.stateNumber X).symm i
  let j := (SelectedScore.motifOrder X).entries.symm m
  have hj : j.val = i.val := (ShrinkMotifOrder.entries_ordinal X m).trans (congrArg Fin.val ((ShrinkMotifOrder.stateNumber X).apply_symm_apply i))
  have h := hs j
  change TermRecordScan.Fields _ _ _ _ (sel ((SelectedScore.motifOrder X).entries j)).val _ _ at h
  rw [show (SelectedScore.motifOrder X).entries j = m from (SelectedScore.motifOrder X).entries.apply_symm_apply _] at h
  have addr : SelectedScore.headAt X (SelectedArena.scoreTables X term stride selectors) j = Fin.ofNat (2^w) (term.val+i.val*stride.val) := by
    apply Fin.ext
    simp only [SelectedScore.headAt, TermScores.rowBase, TermScores.word, SelectedArena.scoreTables, Fin.val_add, Fin.val_mul, Fin.val_ofNat, hj]
    simp [Nat.add_mod, Nat.mul_mod]
  rw [addr] at h
  exact h

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resident inputs for the block's AB calendar

The term scan preserves the six earlier demand columns. The selected
placement and preimage passes write above those columns. Any intervening
hidden-map passes that preserve the input prefix thus leave all source
records required by the two interval calendars in their original cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif MotifBlocks MotifGrid
open BurstRAM ShrinkSliceSweep ShrinkBlockInputs SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (sel : SelectedScore.Selection B X) (term stride abs : Word w) (T : IncidenceDirectory w) (start : ℕ)

local notation "role" => SelectedArena.roleBase X term stride
local notation "keepEnd" => SelectedFinish.stop X term stride
local notation "sh" => levelShape (b := b i) X

set_option maxHeartbeats 1600000 in
/-- Transport the rows written by the selected geometry across the subsequent
prefix-preserving passes, with the original demand and absolute-ID tables. -/
theorem resident_from_geometry (width : ℕ) (selectors : Word w) (p₀ : Fin 14 → Word w) (termMem input : Memory w)
    (p : SelectedStage.Passes w) (q : SelectedFinish.Passes w) (wide : 10 ≤ stride.val)
    (chosen : SelectedFinish.Built B X term stride selectors p₀ sel termMem p q)
    (hiddenFrame : ∀ x < keepEnd, input x = q.final (p.final termMem) x)
    (demand : DemandWidths.Stored X.packingData (Shrink.packedIndex X.baseIndex) X.packingWidth
      X.shrinkOrder X.shrinkNumber (ShrinkInput.thickBank X T start) (ShrinkInput.cdBank X T start)
      (ShrinkInput.piecesBank X T start) input)
    (directory : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber abs input) :
    Resident B i X sel term stride abs T start width input := by
  let placed := q.final (p.final termMem)
  have hbound := old_bounds i X term stride
  refine ⟨demand,directory,?_,?_,?_,?_⟩
  · have src := resident_terms (b := b i) B X term stride selectors role width sel placed chosen.terms
    apply terms_after B.shrink X term stride.val _ (sh).subdivisions sel placed input src
    intro j r hr base
    have startLe : base.val ≤ term.val+j.val*stride.val := Nat.mod_le ..
    have rowLe := Nat.mul_le_mul_right stride.val j.isLt
    rw [Nat.succ_mul] at rowLe
    change j.val*stride.val+stride.val ≤ motifCount X*stride.val at rowLe
    exact hiddenFrame _ ((show base.val+r < term.val+motifCount X*stride.val by omega).trans_le hbound.1)
  · have keep (arc) (j : ℕ) (hj : j < 4) : input (role+4*(DemandRAM.absoluteIndex X arc).val+j) = placed (role+4*(DemandRAM.absoluteIndex X arc).val+j) := by
      have hi : (DemandRAM.absoluteIndex X arc).val < absoluteCount X := (DemandRAM.absoluteIndex X arc).isLt
      exact hiddenFrame _ (by omega)
    constructor
    · intro arc; rw [keep arc 3 (by decide)]; exact chosen.roles.cd arc
    · intro arc r; rw [keep arc (SlotOwners.roleOffset r) (by cases r <;> decide)]; exact chosen.roles.packed arc r
  · exact (hiddenFrame _ hbound.2.2).trans chosen.chosenCell
  · exact preimages_retained X term stride chosen.raw.directory hiddenFrame

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing absolute motif identifiers after the width and AB scans

The old gathered-key rectangle is available after ranking. The final scan
reads the retained classifier keys, owners and ranks, and replaces the two
halves of this rectangle with the thick auxiliary words and dense CD arc IDs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM PrimedStackRAM Compression Compression.PackingData BundleKeys BundleWidthScatter
open scoped Classical Fin.CommRing

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : ShrinkInput.Run X T start m)

local notation "Z" => ShrinkInput.plan X start
local notation "A" => ShrinkRankSpace.Shape.A (ShrinkInput.plan X start)
local notation "B" => ShrinkRankSpace.Shape.B (ShrinkInput.plan X start)
local notation "Q" => ShrinkRankSpace.Shape.Q (ShrinkInput.plan X start)

/-- A later demand gather or term selector preserves the absolute IDs by
preserving memory below the shrinking input endpoint. -/
theorem AbsoluteRun.directory_after {rs : List (Report w)} (h : AbsoluteRun r rs) {out : Memory w}
    (frame : ∀ j < ShrinkInput.stop X start, out j = after r.post (eventLog rs) j) :
    MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber (absoluteHead Z w) out := by
  intro i
  have hi : i.val < B*Q := i.isLt
  have head : (absoluteHead Z w).val ≤ (Z).gathered+B*Q := Nat.mod_le ..
  have top : (Z).gathered+B*Q+B*Q = (Z).ranks := by
    change (Z).gathered+B*Q+B*Q = (Z).gathered+(2*B)*Q
    rw [two_mul,Nat.add_mul,Nat.add_assoc]
  have last : (Z).ranks ≤ ShrinkInput.stop X start := by
    change (Z).ranks ≤ (Z).ranks+A+6*(B*Q)+2*B
    omega
  rw [frame _ (by omega)]
  exact h.directory i

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBranchResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The resident shrink tables on a legal term branch

The absolute-ID gather, term selection and selected geometry use the same
compact motif order. Their memory frames preserve the original demand columns
through the branch and the subsequent hidden-map writes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression BurstRAM ShrinkBlockInputs
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (T : IncidenceDirectory w) (start : ℕ) (stride selectors : Word w) (cap : ℕ)
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X start) w
local notation "keepEnd" => SelectedFinish.stop X (ShrinkInput.termHead (w := w) X start) stride

set_option maxHeartbeats 1200000 in
/-- The legal native branch supplies every resident input for the allocated
AB, surviving-width and incidence-slot passes. -/
theorem resident_of_branch {m : Memory w} (p : ShrinkBranch.Prefix X T start cap m)
    (v : ShrinkBranch.Selected B X T start stride selectors cap m p sel)
    (fit : ShrinkBranch.PrefixFits B X T start stride cap) (width : ℕ) (input : Memory w)
    (hiddenFrame : ∀ x < keepEnd, input x = v.beforeOutput x) :
    Resident B i X sel term stride ids T start width input := by
  have room := fit.termRoom
  unfold ShrinkInput.termEnd at room
  have endRoom : ShrinkInput.stop X start < 2^w := by omega
  have stopTerm : ShrinkInput.stop X start ≤ (term).val := by
    change _ ≤ (_+_ : ℕ) % 2^w
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hbound := old_bounds i X term stride
  have stopEarly : ShrinkInput.stop X start ≤ keepEnd := by omega
  have frame (x : ℕ) (hx : x < ShrinkInput.stop X start) :
      input x = after p.input.post (eventLog p.absolute) x :=
    (hiddenFrame x (hx.trans_le stopEarly)).trans (v.lowerFrame x hx)
  have stored := p.input.keepAbsoluteFrame endRoom p.absoluteRun.frame
  have earlier := (ShrinkInput.termLayout X T start stride.val fit.termRoom).2.1
  have headLe : (ShrinkInput.demandHead (w := w) X start).val ≤ ShrinkInput.stop X start := Nat.mod_le ..
  apply resident_from_geometry B i X sel term stride ids T start width selectors
    (ShrinkInput.placementBank X T start) (after p.beforeTerm (eventLog v.terms)) input
    v.geometry.placed v.geometry.children fit.wide v.postTerm.geometry hiddenFrame
    (ShrinkDemandFrame.retain stored.stored earlier (fun x hx => frame x (hx.trans_le headLe)))
  exact p.absoluteRun.directory_after p.input frame

end CompressorRecords.ShrinkOutput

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentInterval
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Inputs retained in table zero across the hidden and map publications

Publishing six resident-directory heads changes cells in the old level header.
Every input of the two interval calendars is nevertheless in table zero,
from the sorted demand columns through the selected child-directory rows.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression BurstRAM ShrinkBlockInputs ShrinkSliceSweep TermScores SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockSlices (columns_after)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockSlices (before_width)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (T : IncidenceDirectory w) (start : ℕ)
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X start) w
local notation "keepEnd" => SelectedFinish.stop X term (10 : Word w)
local notation "role" => SelectedArena.roleBase X term (10 : Word w)
local notation "wb" => ShrinkInput.widthBase X start
local notation "z" => ShrinkInput.plan X start
local notation "cd" => ShrinkInput.cdBank X T start

set_option maxHeartbeats 1400000 in
theorem Resident.above {width : ℕ} {mem out : Memory w}
    (h : Resident B i X sel term 10 ids T start width mem)
    (room : ShrinkInput.termEnd X start 10 < 2^w) (selected : keepEnd ≤ 2^w)
    (same : ∀ x, start ≤ x → out x = mem x) :
    Resident B i X sel term 10 ids T start width out := by
  have termLow := ScorePackets.start_le_term i X start room
  have hwidth := before_width i X start
  have col := columns_after i X T start room
  have q := (z).values T (ShrinkInput.placementBank X T start) Fintype.card_pos
    (show (z).stop < 2^w by change wb < 2^w; change wb+_+_+_+_ < 2^w at room; omega)
  let block := (z).B*(ShrinkRankSpace.Shape.collectBank z w 4).val
  have blockEq : block = (z).B*(z).Q := by dsimp [block]; rw [q.stride]
  have inputFit : wb+6*((z).B*(z).Q)+2*(z).B < 2^w := by
    change wb+6*((z).B*(z).Q)+2*(z).B+_+_ < 2^w at room; omega
  have cd₂ : (cd 2).val = wb+block := by
    change (wb%(2^w)+block)%(2^w) = _
    rw [Nat.mod_eq_of_lt (show wb<2^w by omega),Nat.mod_eq_of_lt (by omega)]
  have cd₃ : (cd 3).val = wb+2*block+block := by
    change (wb+2*block+block)%(2^w) = _
    exact Nat.mod_eq_of_lt (by omega)
  have keep (p i j : ℕ) (hp : start ≤ p) : (out (p+i+j)).val = (mem (p+i+j)).val :=
    congrArg Fin.val (same _ (by omega))
  have rb := ShrinkInput.range_bounds X start
  have gathered : ShrinkInput.rankBase X start ≤ (z).gathered := by
    change ShrinkInput.rankBase X start ≤ ShrinkInput.rankBase X start+_+_+_; omega
  have aEnd : (z).gathered+(z).B*(z).Q ≤ wb := by
    change (z).gathered+(z).B*(z).Q ≤ (z).gathered+((2*(z).B)*(z).Q)+(z).A
    rw [Nat.mul_assoc,two_mul]; omega
  have absRoom : (z).gathered+(z).B*(z).Q < 2^w := by omega
  have absLow : start ≤ (ids).val := by change start ≤ (_:ℕ)%(2^w); rw [Nat.mod_eq_of_lt absRoom]; omega
  have hrole : start ≤ role := by unfold SelectedArena.roleBase SelectedArena.placementBase SelectedArena.origin; omega
  have hcell : start ≤ SelectedArena.origin X term (10 : Word w)+2 := by unfold SelectedArena.origin; omega
  refine ⟨⟨fun b j => (keep _ _ _ col.1).trans (h.demand.thickWidths b j),
    fun b j => (keep _ _ _ (by omega : start ≤ (cd 2).val)).trans (h.demand.cdWidths b j),
    fun b j => (keep _ _ _ col.2.1).trans (h.demand.thickStarts b j),
    fun b j => (keep _ _ _ (by omega : start ≤ (cd 3).val)).trans (h.demand.cdStarts b j),
    ⟨fun b j => (keep _ _ _ col.2.2.1).trans (h.demand.ab.widths b j),
    fun b j => (keep _ _ _ col.2.2.2).trans (h.demand.ab.starts b j)⟩⟩,
    fun j => (congrArg Fin.val (same _ (by omega))).trans (h.directory j),?_,
    ⟨fun arc => (congrArg Fin.val (same _ (by omega))).trans (h.roles.cd arc),
     fun arc r => (congrArg Fin.val (same _ (by omega))).trans (h.roles.packed arc r)⟩,
    (same _ hcell).trans h.chosen,?_⟩
  · apply terms_after B.shrink X term (10 : Word w).val _ (levelShape (b := b i) X).subdivisions sel mem out h.terms
    intro j k _ head
    have rowFit := (ShrinkInput.termLayout X T start 10 room).2.2.2
    have hj : j.val ≤ ShrinkTermInputs.motifCount X := by
      rw [← ShrinkTermRecipe.count_card X]; exact j.isLt.le
    have le : j.val*(10 : Word w).val ≤ ShrinkTermInputs.motifCount X*10 :=
      Nat.mul_le_mul hj (Nat.mod_le 10 (2^w))
    have exactHead : head.val = (term).val+j.val*(10 : Word w).val := Nat.mod_eq_of_lt (by omega)
    exact same _ (by omega)
  · have hl : start ≤ SelectedFinish.countStart X term 10 := by
      unfold SelectedFinish.countStart SelectedArena.endAddr; omega
    have hc : (SelectedFinish.counts X term 10).val = SelectedFinish.countStart X term 10 := by
      apply Nat.mod_eq_of_lt
      have positive : 0 < ShrinkPreimages.newCount X := Nat.mul_pos Fintype.card_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
      unfold SelectedFinish.stop SelectedFinish.rowStart at selected; omega
    have hr : (SelectedFinish.rows X term 10).val = SelectedFinish.rowStart X term 10 := by
      apply Nat.mod_eq_of_lt
      have positive : 0 < ShrinkPreimages.oldCount X := Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _)
      unfold SelectedFinish.stop at selected; omega
    have rowLow : start ≤ (SelectedFinish.rows X term 10).val := by rw [hr]; unfold SelectedFinish.rowStart; omega
    exact ⟨fun v => (congrArg Fin.val (same _ (by omega))).trans (h.preimages.count v),
      fun v j => (congrArg Fin.val (same _ (by omega))).trans (h.preimages.child v j)⟩

/-- Intervening publications may update the header while preserving every
earlier field within the physical scratch table. -/
theorem resident_of_branch_interval (selectors : Word w) (cap : ℕ) {m : Memory w}
    (p : ShrinkBranch.Prefix X T start cap m)
    (v : ShrinkBranch.Selected B X T start 10 selectors cap m p sel)
    (fit : ShrinkBranch.PrefixFits B X T start 10 cap) (room : ShrinkInput.termEnd X start 10 < 2^w)
    (selected : keepEnd ≤ 2^w) (width : ℕ) (input : Memory w)
    (frame : ∀ x, start ≤ x → x < keepEnd → input x = v.beforeOutput x) :
    Resident B i X sel term 10 ids T start width input := by
  let staged : Memory w := fun x => if x < start then v.beforeOutput x else input x
  have keep (x : ℕ) (hx : x < keepEnd) : staged x = v.beforeOutput x := by
    by_cases early : x < start
    · exact ite_eq_left early
    · exact (ite_eq_right early).trans (frame x (Nat.le_of_not_gt early) hx)
  have initial := resident_of_branch B i X sel T start 10 selectors cap p v fit width staged keep
  exact initial.above B i X sel T start room selected (fun x hx => (ite_eq_right (Nat.not_lt.mpr hx)).symm)

end CompressorRecords.ShrinkOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledResidents
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hidden and map directories on a selected shrinking branch

The twelve resident visits consume the score bit, role columns and compact
absolute-ID table on the same branch that chose the terms. The six header
writes precede the two slice calendars, with all their scratch inputs intact.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScheduledShrink

open BurstRAM Compression ShrinkBlockInputs DescriptorSpace SourceOnline BlockPlanner
open ShrinkResidentRun ShrinkResidentLayout ShrinkOutput SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks round : ℕ)
local notation "prog" => BlockProgram.script B
local notation "space" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (Schedule.arity (Script.catalog prog)) base
local notation "first₀" => Script.levelsPerBlock prog * round
local notation "old₀" => first₀+i.val
local notation "next₀" => old₀+1
local notation "tab" => tableBase space old₀
local notation "start₀" => tableBase space old₀ (0 : Fin 6)
local notation "term" => ShrinkInput.termHead (w := w) X start₀
local notation "abs₀" => ShrinkResidentPackets.absoluteWord (w := w) X start₀
local notation "T" => packedIncidence space w old₀ (DemandRAM.oldCount X)
local notation "side₀" => SelectedFinish.chosen B X sel
local notation "sh" => levelShape (b := b i) X
local notation "heads₀" => PortRefresh.TraversalHeaders.HeadBank space old₀ (DemandRAM.oldCount X)
local notation "heads₁" => PortRefresh.TraversalHeaders.HeadBank space next₀ (actualCount sh)

set_option maxHeartbeats 1600000 in
theorem residents_oai (fuel cap : ℕ) {initial : Memory w} (p : ShrinkBranch.Prefix X T start₀ fuel initial)
    (v : ShrinkBranch.Selected B X T start₀ 10 (B.shrink.selectorBits : Word w) fuel initial p sel)
    (hp : ShrinkBranch.PrefixFits B X T start₀ 10 fuel)
    (header : ShrinkHeaderReads.Header i X T start₀ space first₀ v.beforeOutput)
    (oldHeads : heads₀ v.beforeOutput) (nextHeads : heads₁ v.beforeOutput)
    (rows : v.beforeOutput (pt).rows.val = (directoryRows space : Word w))
    (pitch : v.beforeOutput ((pt).directory-1).val = (levelWords space : Word w))
    (sites : X.positions ≤ positions) (room : endAddress space < 2^w)
    (live : round < blocks) (clock : ShrinkResidentPackets.clock B ≤ cap) :
    ∃ ps, Residents B i X sel base positions blocks round cap v.beforeOutput ps := by
  have liveOld : old₀ < (space).levels := by
    change (S.steps+1)*round+i.val < 1+(S.steps+1)*blocks
    have bound := Nat.mul_le_mul_left (S.steps+1) live
    rw [Nat.mul_succ] at bound; have := i.isLt; omega
  let old : Fin (space).levels := ⟨_,liveOld⟩
  have amount : X.positions*ShrinkLevelSpace.tableFactor S ≤ tableWords space := by
    change _ ≤ positions*(BlockProgram.allocationShape B).slots*(BlockProgram.allocationShape B).fields
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul sites (BlockProgram.field_rates B base.val positions blocks).1
  have bounds := ShrinkLevelSpace.packed_ends S i X start₀ (tab (1 : Fin 6)) (tab (2 : Fin 6)) (tab (3 : Fin 6)) w
  have word₀ := tableStop_lt space old (0 : Fin 6) amount room
  have termRoom : ShrinkInput.termEnd X start₀ 10 < 2^w := bounds.2.1.trans_lt word₀
  have selectedRoom : SelectedFinish.stop X term (10 : Word w) < 2^w := bounds.2.2.1.trans_lt word₀
  have within₀ : SelectedFinish.stop X term (10 : Word w) ≤ start₀+tableWords space :=
    bounds.2.2.1.trans (Nat.add_le_add_left amount _)
  have src := resident_of_branch B i X sel T start₀ 10 (B.shrink.selectorBits : Word w) fuel p v hp
    (tab (2 : Fin 6)) v.beforeOutput (fun _ _ => rfl)
  obtain ⟨ps,group,ids,heads,frame,dirs,charge,len,tapes⟩ := ShrinkResidentPackets.physical_group
    B i X base positions blocks round v.beforeOutput T side₀ header (oldHeads.tables (5 : Fin 6)) src.chosen
    src.directory src.roles sites room rows pitch live cap clock
  have fr := ShrinkResidentPackets.physical_frame B i X base positions blocks old sites room abs₀
    (ShrinkResidentPackets.roleWord X start₀) side₀ v.beforeOutput (post v.beforeOutput ps) frame
  have fields : ShrinkHeaderReads.Header i X T start₀ space first₀ (post v.beforeOutput ps) :=
    ⟨header.room,(fr.scalar 0 (by decide)).trans header.vertices,(fr.scalar 1 (by decide)).trans header.degree,
      (fr.scalar 2 (by decide)).trans header.lanes,(fr.scalar 3 (by decide)).trans header.residual,
      fun c => (fr.higher (54+c.val) (by omega) (by have := c.isLt; omega)).trans (header.incidence c),(fr.tables 0).trans header.scratch⟩
  have oldWords : heads₀ (post v.beforeOutput ps) :=
    ⟨fun c => (fr.incidence c).trans (oldHeads.incidence c),fun c => (fr.tables c).trans (oldHeads.tables c)⟩
  have newWords := nextHeads.keep (fun n _ => fr.next _ (Nat.le_add_right ..))
  have retained := resident_of_branch_interval B i X sel T start₀ (B.shrink.selectorBits : Word w) fuel p v hp
    termRoom selectedRoom.le (tab (2 : Fin 6)) (post v.beforeOutput ps)
    (fun x low high => fr.tableZero x low (high.trans_le within₀))
  exact ⟨ps,group,ids,len,tapes,charge,heads,frame,dirs,fr.rows.trans rows,fr.pitch.trans pitch,fields,oldWords,newWords,retained⟩

end CompressorRecords.ScheduledShrink

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.residents_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.residents_oai.{u_1}
