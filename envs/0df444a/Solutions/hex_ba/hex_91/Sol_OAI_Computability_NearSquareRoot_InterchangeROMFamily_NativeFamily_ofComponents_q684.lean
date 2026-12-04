-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.InterchangeROMFamily.NativeFamily.ofComponents_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:20.277719+00:00
-- url     : https://prove2.me/submissions/9e32d741-9767-4f24-a3a4-8975ff3cee65

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedBranch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact space certificates for root constructors and branches

The cap is measured on the encoded per-register stacks, including parked data.
Inspecting and popping a constructor preserves that cap. Only the pending
return from the single-instruction pop requires an additional return address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Code

namespace BoundedFits

theorem pass {env : Env} {r : Deck} {cap depth : ℕ} (hc : DeckCap cap r) :
    BoundedFits env .pass r r 1 cap depth := ⟨1, le_rfl, .pass hc⟩

end BoundedFits

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBQuestClock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integer clocks for a recursive real-valued fare

Rounding each scaled fare down pays for the full docket of child requests
without introducing a rounding error proportional to the number of children.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpace

variable {X : Type*}

/-- Scaled, rounded child fares sum to at most the scaled real fare of the docket. -/
theorem sum_floor_fare_le (D : ℕ) (fare : X → ℝ) (hfare : ∀ x, 0 ≤ fare x)
    (children : List X) :
    (((children.map (fun y => ⌊(D : ℝ) * fare y⌋₊)).sum : ℕ) : ℝ) ≤
      D * (children.map fare).sum := by
  induction children with
  | nil => simp
  | cons y children ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hfare y))) ih

/-- A fixed integral scale absorbs a linear local cost using the fractional
slack in the total fare. The recurrence counts each child at unit coefficient. -/
theorem exists_floor_clock (w : X → ℕ) (children : X → List X) (fare : X → ℝ)
    (hfare : ∀ x, 0 ≤ fare x) (C ε : ℝ) (hε : 0 < ε)
    (localCost : ∀ x, (w x : ℝ) + 1 ≤ C * fare x)
    (slack : ∀ x, ((children x).map fare).sum + ε * fare x ≤ fare x) :
    ∃ D : ℕ, ∀ x, w x + 1 + ((children x).map (fun y => ⌊(D : ℝ) * fare y⌋₊)).sum ≤
      ⌊(D : ℝ) * fare x⌋₊ := by
  obtain ⟨D, hD⟩ := exists_nat_gt (C / ε)
  have hscale : C ≤ (D : ℝ) * ε := ((div_lt_iff₀ hε).mp hD).le
  refine ⟨D, fun x => (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg D) (hfare x))).mpr ?_⟩
  simp only [Nat.cast_add, Nat.cast_one]
  have work := (localCost x).trans (mul_le_mul_of_nonneg_right hscale (hfare x))
  have cap := mul_le_mul_of_nonneg_left (slack x) (Nat.cast_nonneg D)
  rw [mul_add, ← mul_assoc] at cap
  exact (add_le_add work (sum_floor_fare_le D fare hfare (children x))).trans (by
    simpa only [add_comm] using cap)

/-- The rounded clock is bounded uniformly by the integer ceiling of the fare. -/
theorem floor_clock_le_mul_ceil (D : ℕ) {fare : ℝ} (hfare : 0 ≤ fare) :
    ⌊(D : ℝ) * fare⌋₊ ≤ D * ⌈fare⌉₊ := by
  exact_mod_cast (Nat.floor_le (mul_nonneg (Nat.cast_nonneg D) hfare)).trans
    (mul_le_mul_of_nonneg_left (Nat.le_ceil fare) (Nat.cast_nonneg D))

end InterchangeSpace

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTailBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Batching successive full-stream recursive interchanges

A single control loop consumes a forest of physical headers, one per call.
It keeps the remaining headers on register one and hands the only copy of the
current payload to the child. Each header crosses between registers twice
over the entire batch. The right-hand jump reuses the loop's continuation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeBatch

open IntegerMultiplication IntegerMultiplication.Code Space

private theorem run_loop {X : Type*} (header payload reply : X → Tree)
    (time : X → ℕ) (invoke : Cmd) (env : Env) (V H S D : ℕ)
    {x y : Tree} {qs : List X} (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (hsize : (headers header qs).count ≤ H)
    (child : ∀ q ∈ qs, ∀ d base, DeckCap base d →
      BoundedFits (loop invoke :: env) invoke
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q) (base + S) D)
    (r : Code.Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits (loop invoke :: env) (loop invoke)
      (pile 1 (headers header qs) (pile 0 x r)) (pile 0 y r)
      ((qs.map time).sum + 60*(headers header qs).count)
      (base + dataSpace V H S) (returnSpace H D) := by
  have hw : V + 100*(H+1) ≤ dataSpace V H S := le_max_left ..
  have hc : H + S ≤ dataSpace V H S := le_max_right ..
  have rd : 100*(H+1) ≤ returnSpace H D := le_max_left ..
  have cd : D+1 ≤ returnSpace H D := le_max_right ..
  induction chain with
  | nil x =>
    have raw := hr.pile 0 x
    have tag := raw.pile 1 (.atom false)
    refine (BoundedFits.bit (c := fun _ => .pass) (b := false)
      (BoundedFits.pass (raw.mono (by omega)))
      (tag.mono (by simp only [Tree.count]; omega)) (by omega)).mono ?_ le_rfl le_rfl
    simp [headers,Tree.count]
  | @cons q qs y rest ih =>
    let tail := headers header qs
    let Γ := loop invoke :: env
    let cap := base + dataSpace V H S
    have ht : (header q).count + tail.count + 1 ≤ H := by
      simpa only [headers, Task.forest_cons, Tree.count, tail] using hsize
    have hv := hx q List.mem_cons_self
    have Htail : (headers header qs).count ≤ H := by change tail.count ≤ H; omega
    have next := ih (fun k hk => hx k (List.mem_cons_of_mem _ hk)) hy Htail
      (fun k hk => child k (List.mem_cons_of_mem _ hk))
    have saved := hr.pile 1 tail
    have call := child q List.mem_cons_self _ _ saved
    have call' := call.mono le_rfl (show base + tail.count + S ≤ cap by dsimp [cap]; omega) le_rfl
    have rr := (hr.pile 0 (payload q)).pile 1 tail
    have loaded := rr.pile 1 (header q)
    have shell := (hr.pile 0 (payload q)).pile 1 (.fork (header q) tail)
    have trans : Fits Γ prepare (pile 1 (header q) (pile 1 tail (pile 0 (payload q) r)))
        (pile 0 (.fork (header q) (payload q)) (pile 1 tail r)) (42*(header q).count+3) := by
      have mv := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
        (header q) Γ (pile 1 tail (pile 0 (payload q) r))
      have close := fits_pack (header q) (payload q) (pile 1 tail r) 0 Γ
      rw [pile_comm 0 (payload q) r 1 tail (by decide)] at close
      exact mv.join close
    have prep := BoundedFits.of_fits trans (cap := cap) (depth := 42*(header q).count+3)
      (fun j => by have u := loaded j; dsimp only [cap]; omega) le_rfl
    rw [← pile_comm 0 (reply q) r 1 tail (by decide)] at next
    have ret := next.again0
    have calls := call'.join ret cd
    have body := prep.join calls (by omega)
    refine (BoundedFits.pair (c := fun _ => .pass) body
      (shell.mono (by simp only [Tree.count]; dsimp only [cap]; omega)) (by omega)).mono ?_
      le_rfl le_rfl
    simp only [headers, Task.forest_cons, Tree.count, List.map_cons, List.sum_cons, tail] at *
    omega

/-- A fixed batch command, for an arbitrary runtime-length header list.
The non-child time is linear in the total serialized header length. Peak
space takes a maximum between local processing and the child with its
pending headers. It is independent of the number of preceding calls. -/
theorem run_batch {X : Type*} (header payload reply : X → Tree)
    (time : X → ℕ) (invoke : Cmd) (env : Env) (V S D : ℕ)
    {x y : Tree} {qs : List X} (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (child : ∀ q ∈ qs, ∀ d base, DeckCap base d →
      BoundedFits (loop invoke :: env) invoke
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q) (base + S) D)
    (r : Code.Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (batch invoke) (pile 0 (.fork (headers header qs) x) r) (pile 0 y r)
      ((qs.map time).sum + 110*((headers header qs).count+1))
      (base + dataSpace V (headers header qs).count S)
      (returnSpace (headers header qs).count D) := by
  let h := headers header qs
  have hV : x.count ≤ V := by cases chain with
    | nil => exact hy
    | cons q => exact hx q List.mem_cons_self
  have opened : Fits env openBatch (pile 0 (.fork h x) r) (pile 1 h (pile 0 x r))
      (42*h.count+4) :=
    fits_pair (fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide) h env (pile 0 x r))
  have work : V + 100*(h.count+1) ≤ dataSpace V h.count S := le_max_left ..
  have depth : 100*(h.count+1) ≤ returnSpace h.count D := le_max_left ..
  have pre := BoundedFits.of_fits opened (cap := base+dataSpace V h.count S)
    (depth := 42*h.count+4) (fun i => by
      have := hr.pile 0 (.fork h x) i
      simp only [Tree.count] at this
      omega) le_rfl
  have execute := run_loop header payload reply time invoke env V h.count S D
    chain hx hy le_rfl child r base hr
  exact (pre.join execute.tie (by omega)).mono (by dsimp only [h] at *; omega) le_rfl le_rfl

end InterchangeBatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBQuestResolve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing recursive calls on the bounded P192 stack machine

One fixed command serves all requests of a recursive family. The step proof
may call its body on lower-height requests with arbitrary parked decks.
The outer tie adds one transition and reuses the body's stack bounds.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpace

open IntegerMultiplication IntegerMultiplication.Code Space

variable {X : Type*}

/-- Close an open recursion body with exact per-instance time, data height,
and return-depth allowances. The local step pays for the recursive jumps and
for each frame still live during a child run. -/
theorem resolve_tie_exact (body : Cmd) (query reply : X → Tree)
    (time data depth height : X → ℕ) (children : X → List X)
    (order : ∀ x y, y ∈ children x → height y < height x)
    (step : ∀ x env,
      (∀ y ∈ children x, ∀ deck base, DeckCap base deck →
        BoundedFits (body :: env) body (pile 0 (query y) deck) (pile 0 (reply y) deck)
          (time y) (base + data y) (depth y)) →
      ∀ deck base, DeckCap base deck →
        BoundedFits (body :: env) body (pile 0 (query x) deck) (pile 0 (reply x) deck)
          (time x) (base + data x) (depth x)) :
    ∀ x env deck base, DeckCap base deck →
      BoundedFits env (.tie body) (pile 0 (query x) deck) (pile 0 (reply x) deck)
        (time x + 1) (base + data x) (depth x) := by
  intro x env deck base hcap
  apply BoundedFits.tie
  suffices run : ∀ z : X, ∀ d k, DeckCap k d →
      BoundedFits (body :: env) body (pile 0 (query z) d) (pile 0 (reply z) d)
        (time z) (k + data z) (depth z) from run x deck base hcap
  intro z
  induction z using (measure height).wf.induction with
  | h z ih => exact step z env fun y hy => ih y (order z y hy)

open IntegerMultiplication.Loom

theorem le_childPeak (budget : X → ℕ) {y : X} {children : List X}
    (hy : y ∈ children) : budget y ≤ childPeak budget children := by
  induction children with
  | nil => simp at hy
  | cons z rest ih =>
    change budget y ≤ max (budget z) (childPeak budget rest)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left ..
    · exact (ih hy).trans (le_max_right ..)

theorem childPeak_le (budget : X → ℕ) (children : List X) (bound : ℕ)
    (h : ∀ y ∈ children, budget y ≤ bound) : childPeak budget children ≤ bound := by
  induction children with
  | nil => exact Nat.zero_le _
  | cons z rest ih =>
    exact max_le (h z List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem z hy))

open InterchangeBatch

/-- A full-stream batch calls the surrounding recursive body from underneath
its private loop. The pending headers and the single continuation are the
only local items charged on top of each child's occupied stacks. -/
theorem run_recursive_batch (header payload reply : X → Tree) (time data depth : X → ℕ)
    (parent : Cmd) (env : Env) (V cap ret : ℕ) {x y : Tree} {qs : List X}
    (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (localCap : V + 100 * ((headers header qs).count + 1) ≤ cap)
    (localRet : 100 * ((headers header qs).count + 1) ≤ ret)
    (childCap : ∀ q ∈ qs, (headers header qs).count + data q ≤ cap)
    (childRet : ∀ q ∈ qs, depth q + 1 ≤ ret)
    (child : ∀ q ∈ qs, ∀ d base, DeckCap base d →
      BoundedFits (parent :: env) parent
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q) (base + data q) (depth q))
    (deck : Deck) (base : ℕ) (hc : DeckCap base deck) :
    BoundedFits (parent :: env) (batch (.again 1))
      (pile 0 (.fork (headers header qs) x) deck) (pile 0 y deck)
      (((qs.map time).sum + qs.length) + 110 * ((headers header qs).count + 1))
      (base + cap) ret := by
  let H := (headers header qs).count
  have jump (q : X) (hq : q ∈ qs) (d : Deck) (b : ℕ) (hb : DeckCap b d) :
      BoundedFits (loop (.again 1) :: parent :: env) (.again 1)
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q + 1) (b + childPeak data qs) (childPeak depth qs) := by
    obtain ⟨n, hn, run⟩ := (child q hq d b hb).mono le_rfl
      (Nat.add_le_add_left (le_childPeak data hq) b) (le_childPeak depth hq)
    exact ⟨1 + n, by omega, .again rfl run⟩
  have boundCap : childPeak data qs ≤ cap - H :=
    childPeak_le data qs _ fun q hq => by have := childCap q hq; dsimp only [H]; omega
  have boundRet : childPeak depth qs ≤ ret - 1 :=
    childPeak_le depth qs _ fun q hq => by have := childRet q hq; omega
  have price (l : List X) : (l.map fun q => time q + 1).sum = (l.map time).sum + l.length := by
    induction l with
    | nil => simp
    | cons z rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have run := run_batch header payload reply (fun q => time q + 1) (.again 1) (parent :: env)
    V (childPeak data qs) (childPeak depth qs) chain hx hy jump deck base hc
  apply run.mono (by rw [price])
  · apply Nat.add_le_add_left
    exact max_le localCap (by dsimp only [H] at boundCap; omega)
  · exact max_le localRet (by omega)

open IntegerMultiplication.Strip

end InterchangeSpace

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Space accounting on the active interchange path

The top frame holds its current array. A parked frame may keep arrays if the
child's stream has at most two thirds of the parent's volume; the reserve calls
on the full stream keep only a descriptor. Every descent reduces field width.
These facts suffice even with arbitrarily many full-volume calls on a path.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

theorem interchange_log_square_le (V : ℕ) (hV : V ≠ 0) :
    (Nat.log 2 V + 1) ^ 2 ≤ 4 * V := by
  suffices h : ∀ k : ℕ, (k + 1) ^ 2 ≤ 4 * 2 ^ k from
    (h _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hV))
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · rw [pow_succ 2]
      calc
        _ ≤ (k + 4) ^ 2 + (k ^ 2 + 4 * k + 2) := Nat.le_add_right _ _
        _ = 2 * (k + 3) ^ 2 := by ring
        _ ≤ 2 * (4 * 2 ^ (k + 2)) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpacePotential
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A local space allowance for recursive interchange

One unit of width descent pays for the parked descriptor, including on
full-volume calls. Parking an additional array is allowed on a descent
whose physical child volume shrinks by one third.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

/-- Either kind of descent fits the child together with all parent data kept
live during the call. The bound uses the logarithm of this parent volume. -/
theorem interchange_space_potential_descend {A B w f V U park : ℕ}
    (hw : f < w) (hV : U ≤ V)
    (hpark : park ≤ B * (Nat.log 2 V + 1) ∨
      park ≤ A * V + B * (Nat.log 2 V + 1) ∧ 3 * U ≤ 2 * V) :
    park + interchangeSpacePotential A B f U ≤ interchangeSpacePotential A B w V := by
  let n := Nat.log 2 V + 1
  have hr : Nat.log 2 U + 1 ≤ n := Nat.succ_le_succ (Nat.log_mono_right hV)
  have hd : B * n + B * (f + 1) * (Nat.log 2 U + 1) ≤ B * (w + 1) * n := calc
    _ ≤ B * n + B * (f + 1) * n := Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _
    _ = B * (f + 2) * n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  unfold interchangeSpacePotential
  change park + (3 * A * U + _) ≤ 3 * A * V + B * (w + 1) * n
  rcases hpark with h | ⟨h, shrink⟩
  · change park ≤ B * n at h
    have := Nat.mul_le_mul_left (3 * A) hV
    omega
  · change park ≤ A * V + B * n at h
    have ha : A * V + 3 * A * U ≤ 3 * A * V := calc
      _ = A * V + A * (3 * U) := by ring
      _ ≤ A * V + A * (2 * V) := Nat.add_le_add_left (Nat.mul_le_mul_left _ shrink) _
      _ = _ := by ring
    omega

/-- At every request the allowance is linear in actual tape volume, even
when the number of active bits changes at run time. -/
theorem interchange_space_potential_linear (A B w V : ℕ) (hV : 2 ^ w ≤ V) :
    interchangeSpacePotential A B w V ≤ (3 * A + 4 * B) * V := by
  have hv : V ≠ 0 := Nat.ne_of_gt ((Nat.pow_pos (by decide : 0 < 2)).trans_le hV)
  have hw := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hv).mpr hV
  have hd : B * (w + 1) * (Nat.log 2 V + 1) ≤ 4 * B * V := calc
    _ ≤ B * (Nat.log 2 V + 1) * (Nat.log 2 V + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hw))
    _ = B * (Nat.log 2 V + 1) ^ 2 := by ring
    _ ≤ B * (4 * V) := Nat.mul_le_mul_left _ (interchange_log_square_le _ hv)
    _ = _ := by ring
  unfold interchangeSpacePotential
  rw [Nat.add_mul]
  exact Nat.add_le_add_left hd _

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBQuestMixedResolve
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closing mixed-volume recursive interchange commands

The combined space potential pays for the live parent row on contracted calls
and for the retained descriptor on full-volume calls. A single tied command
then runs with this potential on both its data and return stacks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpace

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom Space

variable {X : Type} {job : Job X} {small full : X → List X} {V : X → ℕ}

private theorem park_peak_le (budget : X → ℕ) (ys : List X) (park cap : ℕ)
    (hp : park ≤ cap) (hc : ∀ y ∈ ys, park + budget y ≤ cap) :
    park + childPeak budget ys ≤ cap := by
  have bound := childPeak_le budget ys (cap - park) fun y hy => by have := hc y hy; omega
  omega

/-- A volume term and a logarithmic term can be charged to different classes
of children even when one of the classes is empty. -/
theorem mixed_space_bound (C H : ℕ) (height : X → ℕ)
    (order : ∀ x y, y ∈ small x ++ full x → height y < height x)
    (shrink : ∀ x y, y ∈ small x → 3 * V y ≤ 2 * V x)
    (contract : ∀ x y, y ∈ full x → V y ≤ V x) (x : X) :
    let cap := fun y => interchangeSpacePotential C H (height y) (V y)
    max (C * V x + childPeak cap (small x))
      (H * (Nat.log 2 (V x) + 1) + childPeak cap (full x)) ≤ cap x := by
  dsimp only
  let u := Nat.log 2 (V x) + 1
  have smallBase : C * V x ≤ interchangeSpacePotential C H (height x) (V x) := by
    have h : C * V x ≤ 3 * C * V x :=
      Nat.mul_le_mul_right _ (by omega)
    exact h.trans (Nat.le_add_right ..)
  have fullBase : H * u ≤ interchangeSpacePotential C H (height x) (V x) := by
    have h : H ≤ H * (height x + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact (Nat.mul_le_mul_right u h).trans (Nat.le_add_left ..)
  apply max_le
  · apply park_peak_le _ _ _ _ smallBase
    intro y hy
    have sh := shrink x y hy
    exact interchange_space_potential_descend (order x y (List.mem_append_left _ hy))
      (by omega) (Or.inr ⟨Nat.le_add_right .., sh⟩)
  · apply park_peak_le _ _ _ _ fullBase
    intro y hy
    exact interchange_space_potential_descend (order x y (List.mem_append_right _ hy))
      (contract x y hy) (Or.inl le_rfl)

end InterchangeSpace

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBatchIndices
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting a radix digit into a batch index and an independent row

Arrange a radix-`b` digit in groups of `W` consecutive values. Complete the last
partial group by repeating digit values cyclically from zero. After independent
row processing, the quotient and remainder select each genuine digit uniquely.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BatchRows

variable {b W : ℕ}

theorem groups_volume_le_twice (hW : 0 < W) (hWb : W ≤ b) :
    W * groups b W ≤ 2 * b := by
  have := groups_volume_lt (b := b) hW
  omega

/-- `P` arbitrary prefixes and `R` arbitrary suffix positions are spectators.
Every one of the `W` rows has volume `P * groups b W * R`. -/
theorem row_volume_le (hW : 0 < W) (hWb : W ≤ b) (P R : ℕ) :
    W * (P * groups b W * R) ≤ 2 * (P * b * R) := by
  calc
    _ = P * (W * groups b W) * R := by ac_rfl
    _ ≤ P * (2 * b) * R := Nat.mul_le_mul_right R
      (Nat.mul_le_mul_left P (groups_volume_le_twice hW hWb))
    _ = _ := by ac_rfl

end BatchRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBatchRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical batching by the leading radix digit of an interchange

The input is flat in prefix, digit, suffix order. A row is flat in prefix,
batch, suffix order. P192's sequential stack programs carve out suffix blocks
and transpose a fixed digit index, with no random reads of the stream. The
incomplete final batch reuses earlier digits in that fibre. The reverse scan
copies only the genuine slots.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BatchRows
open IntegerMultiplication.Code IntegerMultiplication.Strip

variable {I : Type} {P T : I → Type} (p : (i : I) → Series (P i)) (t : (i : I) → Series (T i))
variable {w : I → ℝ} {input : I → Tree}

/-- Measuring cells on the actual flat streams gives the space shrinkage used
for a smaller recursive call, including the padded last batch. -/
theorem row_layout_volume {b W : ℕ} (hW : 0 < W) (hWb : W ≤ b) (i : I) :
    W * (layout p t (groups b W) i).count ≤ 2 * (layout p t b i).count := by
  simpa only [layout, Series.count_cart, Series.count_natural] using
    row_volume_le hW hWb (p i).count (t i).count

end BatchRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cutting a variable-width interchange address into equal recursive fields

A leading group and trailing remainder fit around the ordered recursive
fields on each wing. All views tabulate the same bytes. In particular the
spectators in the gap may have arbitrary dimensions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeFrame

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom IntegerMultiplication.Spindle

variable {J : Type} {n : ℕ} (ord : J ≃ Fin n) (b h f t : ℕ)

variable (P G B : Dims.Tape)

private theorem wings_swapped {X Y : Type} {x : Series X} {y : Series Y} {D E : Dims.Tape}
    (side : Slot x D y E) (z : SpanKey P G B X) :
    (wings P G B side).view.cast
      (z.1,side.alter z.2.1 (side.read z.2.2.2.1),z.2.2.1,
        side.alter z.2.2.2.1 (side.read z.2.1),z.2.2.2.2) =
      swapper _ _ _ ((wings P G B side).view.cast z) := by
  let a := wings P G B side
  have e := a.changed z ((a.pair z).2,(a.pair z).1)
  change _ = swapper _ _ _ (a.view.cast z)
  rw [← show a.bridge z ((a.pair z).2,(a.pair z).1) =
      (z.1,side.alter z.2.1 (side.read z.2.2.2.1),z.2.2.1,
        side.alter z.2.2.2.1 (side.read z.2.1),z.2.2.2.2) by
    rcases z with ⟨u, v, g, w, k⟩
    simp [a,wings]]
  exact e

theorem leading_cast (z : address (J:=J) b h f t P G B) :
    (leadingAxis ord b h f t P G B).view.cast (leading b h f t P G B z) =
      swapper _ _ _ ((leadingAxis ord b h f t P G B).view.cast z) := by
  rcases z with ⟨p, ⟨lh, lc, lt⟩, g, ⟨rh, rc, rt⟩, s⟩
  simpa [leadingAxis,firstSlot,leading] using wings_swapped P G B (firstSlot ord b h f t)
    (p,(lh,lc,lt),g,(rh,rc,rt),s)

theorem trailing_cast (z : address (J:=J) b h f t P G B) :
    (trailingAxis ord b h f t P G B).view.cast (trailing b h f t P G B z) =
      swapper _ _ _ ((trailingAxis ord b h f t P G B).view.cast z) := by
  rcases z with ⟨p, ⟨lh, lc, lt⟩, g, ⟨rh, rc, rt⟩, s⟩
  simpa [trailingAxis,lastSlot,trailing] using wings_swapped P G B (lastSlot ord b h f t)
    (p,(lh,lc,lt),g,(rh,rc,rt),s)

theorem center_cast (z : address (J:=J) b h f t P G B) :
    (axis ord b h f t P G B).view.cast (center b h f t P G B z) =
      swapper _ _ _ ((axis ord b h f t P G B).view.cast z) := rfl

theorem parent_cast (z : address (J:=J) b h f t P G B) :
    (parent ord b h f t P G B).cast
      (leading b h f t P G B (center b h f t P G B (trailing b h f t P G B z))) =
      swapper P G B ((parent ord b h f t P G B).cast z) := rfl

end InterchangeFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBatchFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Batching a central interchange in the native spectator layout

The first digit of the earlier field lives at the end of the prefix tape.
Each child has the same coordinate order, with this digit replaced by a
quotient spectator. Prefix dimensions, the gap, and the suffix may all vary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BatchFrame

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom NearSquareRoot.InterchangeAddress

variable {I J : Type} {n b : ℕ} (ord : J ≃ Fin n) (P G B : I → Tape) (f : I → ℕ)

variable {r : Regime I} {l : I → ℕ} {input : I → Tree}

/-- The same domain cardinality used by the native recursive calls satisfies
the required shrinkage, for any number of spectator prefixes. -/
theorem row_volume {W : ℕ} (hW : 0 < W) (hWb : W ≤ b) (i : I) :
    W * (rows (b:=b) ord P G B f (BatchRows.groups b W) i).count ≤
      2 * (rows (b:=b) ord P G B f b i).count := by
  rw [← (view (b:=b) ord P G B f (BatchRows.groups b W) i).cost,
    ← (view (b:=b) ord P G B f b i).cost]
  exact BatchRows.row_layout_volume _ _ hW hWb i

/-- Exact rational volume ratio for every individual native row, including
its padded final group and all spectator coordinates. -/
theorem row_volume_exact (W : ℕ) (i : I) :
    b * (rows (b:=b) ord P G B f (BatchRows.groups b W) i).count =
      BatchRows.groups b W * (rows (b:=b) ord P G B f b i).count := by
  rw [← (view (b:=b) ord P G B f (BatchRows.groups b W) i).cost,
    ← (view (b:=b) ord P G B f b i).cost]
  simp only [BatchRows.layout, Series.count_cart, Series.count_natural]
  ac_rfl

end BatchFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing fixed-stage interchange programs on the P192 stack machine

The intermediate arrays can contain different record layouts at different stages.
A stage certificate is a P192 `Tunnel`, which charges a concrete command for
local stack instructions and charges each recursive call at the child's fare.
The only recursive command is P192's fixed `again 0`; the solver ties it once.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication.Code

/-- The total volume bound and the common width contraction leave a fixed
positive fraction of the parent fare for local work. -/
theorem interchange_fare_slack {X : Type*} (width volume : X → ℕ) (calls : X → List X)
    (m : ℕ) (α θ : ℝ) (hm : 1 < m) (hα : 0 ≤ α) (hcontract : θ < (m : ℝ) ^ α)
    (hchild : ∀ x y, y ∈ calls x → width y * m ≤ width x)
    (htotal : ∀ x, ((calls x).map (fun y => (volume y : ℝ))).sum ≤ θ * volume x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x,
      ((calls x).map (fun y => (volume y : ℝ) * (width y : ℝ) ^ α)).sum +
        ε * ((volume x : ℝ) * (width x : ℝ) ^ α) ≤ (volume x : ℝ) * (width x : ℝ) ^ α := by
  let M := (m : ℝ) ^ α
  have hM : 0 < M := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m)) _
  have hsmall (x y : X) (h : y ∈ calls x) :
      (width y : ℝ) ^ α ≤ (width x : ℝ) ^ α / M := by
    apply (le_div_iff₀ hM).mpr
    dsimp [M]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hchild x y h) hα
  refine ⟨1 - θ / M, sub_pos.mpr ((div_lt_one hM).mpr hcontract), fun x => ?_⟩
  have hsum (l : List X) (h : ∀ y ∈ l, y ∈ calls x) :
      (l.map (fun y => (volume y : ℝ) * (width y : ℝ) ^ α)).sum ≤
      (l.map (fun y => (volume y : ℝ))).sum * ((width x : ℝ) ^ α / M) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hsmall _ _ (h _ (by simp))) (by positivity))
        (ih (by simp_all))
  have hreserved := (hsum (calls x) (fun _ => id)).trans
    (mul_le_mul_of_nonneg_right (htotal x) (div_nonneg (by positivity) hM.le))
  calc
    _ ≤ θ * volume x * ((width x : ℝ) ^ α / M) +
        (1 - θ / M) * (volume x * (width x : ℝ) ^ α) := add_le_add hreserved le_rfl
    _ = _ := by ring

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRequestHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading and bounding the recursive interchange descriptor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom IntegerMultiplication.Staff

variable {I : Type} {b : ℕ}

/-- Cutting the fields of one request to expose its center stage preserves
the modulus bounds required to read its children's headers. -/
theorem admissible_center {a : Request b} (h t : ℕ) (hb : 2 ≤ b) (ok : Admissible a) :
    ∀ d ∈ InterchangeFrame.pre b h a.before ++ InterchangeFrame.gap b h t a.between ++
      InterchangeFrame.post b t a.after_, 2 ≤ d ∧ d ≤ b := by
  intro d hd
  simp only [InterchangeFrame.pre, InterchangeFrame.gap, InterchangeFrame.post, List.mem_append] at hd
  have spec : d ∈ a.before ∨ d ∈ a.between ∨ d ∈ a.after_ → 2 ≤ d ∧ d ≤ b :=
    fun e => ok d (by simpa only [List.mem_append, or_assoc] using e)
  have hf : d ∈ field b h → 2 ≤ d ∧ d ≤ b := ivory hb _
  have ht : d ∈ field b t → 2 ≤ d ∧ d ≤ b := ivory hb _
  tauto

theorem lanes_mul_le (n w : ℕ) : lanes n w * n ≤ w :=
  (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)

variable (xs : I → Request b)

theorem lanes_pos {n w : ℕ} (hn : 0 < n) (hw : n < w) : 0 < lanes n w :=
  Nat.div_pos (by omega) hn

theorem header_count_log (a : Request b) (hb : 2 ≤ b) (ok : Admissible a) :
    a.header.count ≤ (2*b+8) * (Nat.log 2 a.rows.count + 1) :=
  (header_count_le a ok).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.le_log_of_pow_le (by decide) (pow_digits_le a hb ok)) _))

theorem rows_le_recordVolume (a : Request b) : a.rows.count ≤ a.recordVolume :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFatRecursion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing the literal recursive interchange on sufficiently wide records

The local program is first compiled on *all* admissible internal requests.
Only after it supplies its polynomial degree do we restrict the recursive
job to a domain closed under the actual children in that program's ledger.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom

variable {b : ℕ}

theorem thick_child {a y : Request b} {k : ℕ} (h : Thick k a)
    (hw : y.recordWidth = a.recordWidth) (hc : y.rows.count ≤ a.rows.count) : Thick k y := by
  unfold Thick at *
  rw [hw]
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right hc)) _).trans h

private theorem thick_mass {I : Type} (xs : I → Request b) (hb : 2 ≤ b) (k : ℕ)
    (ok : ∀ i, Admissible (xs i)) (fat : ∀ i, Thick k (xs i)) (i : I) :
    mass (regime xs) (fun i => (xs i).rows.count) (fun i => (xs i).recordWidth) k i ≤
      (((2*b+9)^k + 1 : ℕ) : ℝ) * (xs i).recordVolume := by
  let x := xs i
  have head := x.header_count_log hb (ok i)
  have hsize : x.header.count + 1 ≤ (2*b+9)*(Nat.log 2 x.rows.count+1) := by
    rw [show 2*b+9=2*b+8+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  have hk := Nat.pow_le_pow_left hsize k
  rw [mul_pow] at hk
  have d := hk.trans (Nat.mul_le_mul_left _ (fat i))
  change (x.header.count+1)^k ≤ (2*b+9)^k * (x.recordWidth+1) at d
  change (x.rows.count : ℝ) * ((x.recordWidth : ℝ) + (x.header.count + 1 : ℝ)^k) ≤ _
  exact_mod_cast (show x.rows.count * (x.recordWidth + (x.header.count+1)^k) ≤
      ((2*b+9)^k + 1) * x.recordVolume by
    change _ ≤ _ * (x.rows.count * (x.recordWidth+1))
    calc
      _ ≤ x.rows.count * ((2*b+9)^k * (x.recordWidth+1) + (x.recordWidth+1)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring)

private theorem sum_volume (valid : Request b → Prop) {n : ℕ} {θ : ℝ} {x : Request b}
    {l : List (Request b)} (h : stepAccount valid n θ x l) :
    (l.map (fun y => (y.recordVolume : ℝ))).sum ≤ θ * x.recordVolume := by
  have eq : l.map (fun y => (y.recordVolume : ℝ)) =
      l.map (fun y => (y.rows.count : ℝ) * (x.recordWidth+1 : ℕ)) := by
    apply List.map_congr_left
    intro y hy
    simp only [recordVolume, Nat.cast_mul, (h.1 y hy).2.2.1]
  rw [eq, List.sum_map_mul_right]
  change _ ≤ θ * ((x.rows.count * (x.recordWidth+1) : ℕ) : ℝ)
  rw [Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.2 (by positivity)

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeMixed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Combining the small-row and full-volume child ledgers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeFrame

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom NearSquareRoot.InterchangeAddress

variable {I J : Type} {b n : ℕ} {r : Regime I} {l : I → ℕ}

private theorem rows_sum {a : ℕ} (xs : List (Request b)) (h : ∀ y ∈ xs, y.rows.count = a) :
    (xs.map fun y => (y.rows.count : ℝ)).sum = xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add_one,add_mul,one_mul,
      h _ List.mem_cons_self,ih (fun y hmem => h _ (List.mem_cons_of_mem _ hmem))]
    ring

/-- Merge the two phase charges at the exact padded-volume ratio `group/b`. -/
theorem merge_ledgers {small N : I → ℕ} {s g c : ℕ} {valid : I → Request b → Prop}
    (hb : 0 < b) (hs : ∀ i, small i ≤ N i) (ratio : ∀ i, b * small i ≤ g * N i)
    (i : I) (x y : List (Request b)) (hx : Phase valid small c i x) (hy : Phase valid N s i y) :
    Mixed valid N (((c*g : ℕ):ℝ)/b + s) i (x++y) := by
  refine ⟨fun a h => (List.mem_append.mp h).elim
    (fun t => ⟨(hx.2 _ t).1,(hx.2 _ t).2.le.trans (hs i)⟩)
    (fun t => ⟨(hy.2 _ t).1,(hy.2 _ t).2.le⟩),?_⟩
  rw [List.map_append,List.sum_append,rows_sum x (fun a h => (hx.2 a h).2),
    rows_sum y (fun a h => (hy.2 a h).2),add_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hy.1) (by positivity))
  have scale : (b:ℝ)*small i ≤ g*N i := by exact_mod_cast ratio i
  calc
    _ ≤ (c:ℝ)*small i := mul_le_mul_of_nonneg_right (by exact_mod_cast hx.1) (by positivity)
    _ ≤ (↑(c*g : ℕ):ℝ)/b * N i := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hb),Nat.cast_mul]
      calc
        _ = c * ((b:ℝ)*small i) := by ring
        _ ≤ c * ((g:ℝ)*N i) := mul_le_mul_of_nonneg_left scale (by positivity)
        _ = _ := by ring

end InterchangeFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangePivotBatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing a full-volume pivot schedule

The schedule stored beside the one live stream consists only of child headers.
The same stream is the child's physical input before a pivot and is already in
the required enclosing order on return.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom NearSquareRoot.InterchangeBatch

namespace Request

/-- Physical size of a list of header trees, including its list constructors. -/
theorem headers_count_bound {b : ℕ} (qs : List (Request b)) (N : ℕ)
    (bound : ∀ a ∈ qs, a.header.count ≤ N) :
    (headers header qs).count ≤ qs.length * (N+1) + 1 := by
  induction qs with
  | nil => simp [headers, Tree.count]
  | cons q qs ih =>
    have h := bound q List.mem_cons_self
    have ht := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    simp only [headers, Task.forest_cons, Tree.count, List.length_cons, Nat.add_mul, Nat.one_mul] at *
    omega

theorem headers_count_log {b : ℕ} (qs : List (Request b)) (n : ℕ)
    (hb : 2 ≤ b) (valid : ∀ x ∈ qs, Admissible x ∧ x.rows.count = n) :
    (headers header qs).count ≤ qs.length * ((2*b+8)*(Nat.log 2 n + 1)+1) + 1 := by
  refine headers_count_bound qs _ fun a ha => ?_
  obtain ⟨ok,eq⟩ := valid a ha
  simpa only [eq] using a.header_count_log hb ok

end Request

end InterchangeAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOuterReserves
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two full-volume reserve strips surrounding the main spectral swap

For each of the first and last `a` ranks, exchange that rank between the two
wings. All `m` middle ranks stay fixed. Combined with the batched spectral
swap on precisely those middle ranks, this exchanges both complete wings.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OuterReserves

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom InterchangeSlots InterchangeAddress InterchangeSpectralRequest

theorem mem_main {a m : ℕ} (j : Slots a m) :
    j ∈ Set.range (main a m) ↔ a ≤ j.val ∧ j.val < a+m := by
  constructor
  · rintro ⟨k,rfl⟩
    change a ≤ a+k.val ∧ a+k.val < a+m
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨⟨j.val-a,by omega⟩, Fin.ext (by change a+(j.val-a) = _; omega)⟩

theorem mem_ranks {a m : ℕ} (j : Slots a m) :
    j ∈ ranks a m ↔ j.val < a ∨ a+m ≤ j.val := by
  simp only [ranks,List.mem_append,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro (⟨k,rfl⟩ | ⟨k,rfl⟩)
    · exact .inl k.isLt
    · exact .inr (Nat.le_add_right ..)
  · rintro (lo | hi)
    · exact .inl ⟨⟨j.val,lo⟩, rfl⟩
    · exact .inr ⟨⟨j.val-(a+m),by have := j.isLt; omega⟩,
        Fin.ext (by change a+m+(j.val-(a+m)) = _; omega)⟩

theorem ranks_nodup (a m : ℕ) : (ranks a m).Nodup := by
  apply List.Nodup.append ((List.nodup_finRange _).map (first a m).injective)
    ((List.nodup_finRange _).map (last a m).injective)
  intro j ha hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨k,_,eq⟩ := List.mem_map.mp hb
  have h := congrArg Fin.val eq
  change a+m+k.val=i.val at h
  omega

/-- The two maps can be evaluated in either order. -/
theorem complete {a m b f : ℕ} {P G B : Dims.Tape} (x : Keys P G B (Slots a m) (Block b f)) :
    InterchangeSpectralFibre.swapMain (main a m) (swapOuter x) = swapper P G B x ∧
    swapOuter (InterchangeSpectralFibre.swapMain (main a m) x) = swapper P G B x := by
  classical
  simp only [InterchangeSpectralFibre.swapMain,swapOuter,mask,swapper,Prod.mk.injEq,true_and,and_true]
  constructor <;> constructor <;> funext k
  all_goals
    by_cases hm : k ∈ Set.range (main a m)
    · have hr : k ∉ ranks a m := by rw [mem_main] at hm; rw [mem_ranks]; omega
      simp [hm,hr]
    · have hr : k ∈ ranks a m := by rw [mem_main] at hm; rw [mem_ranks]; omega
      simp [hm,hr]

private theorem reflect_swap {J : Type} [DecidableEq J] [Fintype J] {n b f : ℕ} [NeZero b]
    (ord : J ≃ Fin n) (j : J) (P G B : Dims.Tape) (x : Keys P G B J (Block b f)) :
    (reflect ord (.pivot j j) trivial P G B f).symm x = swapAt j x := by
  let σ := reflect ord (Lag.pivot (p:=b) j j) trivial P G B f
  have out (u : Keys P G B J (Block b f)) : σ u = swapAt j u := by
    apply square.injective
    have hw := walk ord (Lag.pivot (p:=b) j j) trivial u
    have eq : Lag.fire f (chase u) (.pivot j j) = chase (swapAt j u) := by
      apply hear_all
      rintro ⟨_ | _, k⟩ <;> by_cases h : k=j <;> simp [Lag.fire,hear,place,chase,swapAt,h]
    exact Prod.ext (hw.2.trans eq) hw.1
  change σ.symm x = _
  apply σ.injective
  rw [Equiv.apply_symm_apply,out]
  rcases x with ⟨p,u,g,v,s⟩
  simp [swapAt]

private theorem mask_cons {J T : Type} [DecidableEq J] {P G B : Dims.Tape}
    (j : J) (js : List J) (h : j ∉ js) (x : Keys P G B J T) :
    swapAt j (mask js x) = mask (j :: js) x := by
  simp only [swapAt,mask,Prod.mk.injEq,true_and,and_true]
  constructor <;> funext k <;> by_cases hj : k = j
  all_goals first
    | subst k; simp [h]
    | simp [hj,Function.update_of_ne]

theorem recreation_diagonal {J : Type} [DecidableEq J] [Fintype J] {n b f : ℕ} [NeZero b]
    (ord : J ≃ Fin n) (js : List J) (h : js.Nodup) (P G B : Dims.Tape)
    (x : Keys P G B J (Block b f)) :
    (recreation ord P G B f (pivotOps b (js.map fun j => (j,j))) (pivotOps_legal _ _ _)).symm x = mask js x := by
  induction js with
  | nil => simp [mask,pivotOps,recreation]
  | cons j js ih =>
    change (reflect ord (.pivot j j) trivial P G B f).symm
      ((recreation ord P G B f (pivotOps b (js.map fun j => (j,j))) (pivotOps_legal _ _ _)).symm x) = _
    obtain ⟨hd,hs⟩ := List.nodup_cons.mp h
    rw [ih hs,reflect_swap,mask_cons _ _ hd]

theorem recreation_outer (a m b f : ℕ) [NeZero b] (P G B : Dims.Tape)
    (x : Keys P G B (Slots a m) (Block b f)) :
    (recreation (Equiv.refl _) P G B f (pivotOps b (pairs a m)) (pivotOps_legal _ _ _)).symm x =
      swapOuter x :=
  recreation_diagonal _ _ (ranks_nodup a m) P G B x

end OuterReserves

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling pivot descriptors from finite positional data

All radices, field positions and parent dimensions are inputs of the same
polynomial header program. A finite sequence of pivots changes only the
literal installed ahead of this program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeBatch

variable {I J : Type} [DecidableEq J] {b n : ℕ} [NeZero b]
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ)

/-- For a fixed finite pivot program, the actual header generator, the exact
list of calls, and the stream equalities used by the physical batch command.
Each record in every call is one of the original records. -/
theorem pivot_schedule (good : I → Tree → Prop) (pairs : List (J × J))
    (v : (i : I) → domain (J:=J) (b:=b) P G B f i → Tree)
    (hgood : ∀ i k, good i (v i k)) :
    ∃ uses : I → List (Request b),
      (∀ i, (uses i).length = pairs.length) ∧
      (∀ i a, a ∈ uses i → (allowed f (countRows (b:=b) ord P G B f) l i a ∧
        ∀ k, good i (a.contents k)) ∧ inherited b (P i) (G i) (B i) a) ∧
      (∀ i, send (plan (metadata b ord pairs,header (f i) (P i) (G i) (B i))) =
        headers Request.header (uses i)) ∧
      ∀ i, Chain Request.payload (Request.job b).reply (stripe (layoutRows ord P G B f i) (v i))
        (uses i) (stripe (layoutRows ord P G B f i) (v i ∘
          (recreation ord (P i) (G i) (B i) (f i) (pivotOps b pairs)
            (pivotOps_legal ord b pairs)).symm)) := by
  induction pairs generalizing v with
  | nil =>
    refine ⟨fun _ => [], fun _ => rfl, by simp, fun _ => rfl, fun i => .nil _⟩
  | cons pair pairs ih =>
    obtain ⟨x,y⟩ := pair
    let D i := field b (f i)
    let L i := preamble ord (P i) (G i) (D i) (false,x)
    let M i := silence ord (G i) (D i) (false,x) (true,y)
    let S i := appendix ord (G i) (B i) (D i) (true,y)
    let ax (i : I) := twoStops ord (false,x) (true,y) (Or.inl ⟨rfl,rfl⟩)
      (p:=b) (j:=f i) (P:=P i) (G:=G i) (B:=B i)
    let child (i : I) : Request b := ⟨L i, M i, S i, f i, l i, v i ∘ (ax i).view.cast.symm⟩
    let after (i : I) := v i ∘ (reflect ord (.pivot x y) trivial (P i) (G i) (B i) (f i)).symm
    obtain ⟨rest,card,valid,tags,linked⟩ := ih after (fun i _ => hgood i _)
    refine ⟨fun i => child i :: rest i, fun i => congrArg Nat.succ (card i), ?_,
      ?_, ?_⟩
    · intro i a ha
      rcases List.mem_cons.mp ha with rfl | later
      · refine ⟨⟨⟨rfl, (ax i).view.cost.symm, rfl⟩, fun k => hgood i _⟩, ?_⟩
        intro k hk
        change k ∈ (L i ++ M i) ++ S i at hk
        simp only [L,M,S,preamble_false,silence_false_true,appendix_true,List.mem_append] at hk
        simp only [List.mem_append]
        rcases hk with (((hp | h₁) | h₂ | hg | h₃) | h₄ | hs)
        · exact .inr (.inl (.inl hp))
        · exact .inl (source_radix k _ b _ h₁)
        · exact .inl (source_radix k _ b _ h₂)
        · exact .inr (.inl (.inr hg))
        · exact .inl (source_radix k _ b _ h₃)
        · exact .inl (source_radix k _ b _ h₄)
        · exact .inr (.inr hs)
      · exact valid i a later
    · intro i
      change Tree.fork _ (send (plan (metadata b ord pairs,header (f i) (P i) (G i) (B i)))) =
        Tree.fork (child i).header (headers Request.header (rest i))
      rw [tags i]
      exact congrArg (fun h => Tree.fork (send h) (headers Request.header (rest i)))
        (one_header ord (P i) (G i) (B i) b (f i) x y)
    · intro i
      have pre : Request.payload (child i) = stripe (layoutRows ord P G B f i) (v i) := by
        unfold Request.payload
        rw [(ax i).view.packet]
        exact congrArg (stripe _) (funext fun k => congrArg (v i) ((ax i).view.cast.symm_apply_apply k))
      have post : (Request.job b).reply (child i) = stripe (layoutRows ord P G B f i) (after i) := by
        unfold Request.job
        dsimp only
        rw [(ax i).view.packet]
        rfl
      rw [← pre]
      apply Chain.cons
      rw [post]
      exact linked i

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressCommand
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single pivot descriptor kernel and its recursive command

The literal carrying the radix and the cuts varies with the finite template.
The register cutoff, the descriptor kernel and the exponents in its clock
are common to all templates. Neither the descriptor kernel nor the call loop
duplicates the live payload.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims NearSquareRoot.InterchangeBatch Space
  CommonRegisters RegisterWitness InterchangeSpace
open Filter

variable {X : Type*}

/-- Child time is charged once per element of the linked schedule. Header
construction contributes no term depending on the number of payload cells. -/
theorem run (core : Cmd) (K d : ℕ)
    (ok : ∀ spec h (stream : Tree) env deck,
      Fits env (prepare core spec) (pile 0 (.fork (send h) stream) deck)
        (pile 0 (.fork (send (plan (spec,h))) stream) deck) (headerTime spec h K d))
    (spec : Spec) (h : Header) (hdr payload reply : X → Tree)
    (time data depth : X → ℕ) (parent : Cmd) (env : Env) (V : ℕ)
    {x y : Tree} {qs : List X} (tags : send (plan (spec,h)) = headers hdr qs)
    (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (child : ∀ q ∈ qs, ∀ deck base, DeckCap base deck →
      BoundedFits (parent :: env) parent (pile 0 (.fork (hdr q) (payload q)) deck)
        (pile 0 (reply q) deck) (time q) (base + data q) (depth q))
    (deck : Deck) (base : ℕ) (hc : DeckCap base deck) :
    let T := headerTime spec h K d
    let H := (headers hdr qs).count
    let input := Tree.fork (send h) x
    BoundedFits (parent :: env) (command core spec)
      (pile 0 input deck) (pile 0 y deck)
      (T + (((qs.map time).sum + qs.length) + 110 * (H + 1)) + 2)
      (base + max (input.count + T) (dataSpace V H (childPeak data qs)))
      (max (T+1) (returnSpace H (childPeak depth qs))) := by
  let T := headerTime spec h K d
  let H := (headers hdr qs).count
  let input := Tree.fork (send h) x
  let cap := max (input.count + T) (dataSpace V H (childPeak data qs))
  let ret := max (T+1) (returnSpace H (childPeak depth qs))
  have pre := ok spec h x (parent :: env) deck
  rw [tags] at pre
  have ready := BoundedFits.of_fits pre (cap:=base+cap) (depth:=T) (fun j => ?_) le_rfl
  · have calls := run_recursive_batch hdr payload reply time data depth parent env V
      (dataSpace V H (childPeak data qs)) (returnSpace H (childPeak depth qs))
      chain hx hy (le_max_left ..) (le_max_left ..)
      (fun q hq => (Nat.add_le_add_left (le_childPeak data hq) H).trans (le_max_right ..))
      (fun q hq => (Nat.succ_le_succ (le_childPeak depth hq)).trans (le_max_right ..))
      child deck base hc
    exact ready.join (calls.mono le_rfl (Nat.add_le_add_left (le_max_right ..) base)
      (le_max_right ..)) (le_max_left ..)
  · have sz := hc.pile 0 input j
    have lo : input.count + T ≤ cap := le_max_left ..
    change (letters (pile 0 input deck) j).length + T ≤ base + cap
    omega

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoom
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-register selection in a P192 finite series

The selected rank changes the control sequence. Each step consumes and discards
one preceding tree, and the final step copies the selected tree across the
remaining suffix. The three registers and the linear clock are independent
of the rank, number of fields, and field shapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem discard_within {R i : ℕ} (hi : i < R) : Within R (discard i) :=
  forward_within hi (by simp)

theorem clone_within {R i j u : ℕ} (hi : i < R) (hj : j < R) (hu : u < R) :
    Within R (clone i j u) := by
  refine ⟨forward_within hi (by simpa using hu), forward_within hu ?_⟩
  simpa using And.intro hi hj

theorem cell_within (n : ℕ) : Within 3 (cellCommand n) := by
  induction n with
  | zero =>
    exact split_within (by decide) (fun _ => trivial)
      ⟨move_within (by decide) (by decide) (by decide),
       discard_within (by decide), move_within (by decide) (by decide) (by decide)⟩
  | succ n ih =>
    exact split_within (by decide) (fun _ => trivial) ⟨discard_within (by decide), ih⟩

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomColumn
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed-register column of a serialized matrix of P192 trees -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem column_within (n : ℕ) : Within 3 (columnCommand n) :=
  split_within (by decide) (fun _ => (by decide : 0 < 3))
    ⟨cell_within n, move_within (by decide) (by decide) (by decide),
     trivial, move_within (by decide) (by decide) (by decide), (by decide : 0 < 3)⟩

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomSeries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed-register builder for varying finite P192 series

Register one holds a single reusable copy of the source. The program visits
the selected fields in reverse order and accumulates their forest on register
zero. Scratch storage is reused after each field; only the final result,
source and largest single-field allowance enter its space bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

variable {K : Type}

private theorem build_within {R : ℕ} (hR : 3 ≤ R) (op : K → Cmd) (l : List K)
    (ho : ∀ a, Within R (op a)) : Within R (build op l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨⟨clone_within (by omega) (by omega) (by omega), ho a, (by omega : 0 < R)⟩, ih⟩

theorem series_within {R : ℕ} (hR : 3 ≤ R) (op : K → Cmd) (l : List K)
    (ho : ∀ a, Within R (op a)) : Within R (seriesCommand op l) :=
  ⟨move_within (by omega) (by omega) (by omega), (by omega : 0 < R),
   build_within hR op _ ho, discard_within (by omega)⟩

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the numbered source rows of an interchange route -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters

variable {M : Type}

theorem underHeader_within {R : ℕ} (hR : 3 ≤ R) {op : Cmd} (h : Within R op) :
    Within R (underHeader op) :=
  split_within (by omega) (fun _ => trivial)
    ⟨move_within (by omega) (by omega) (by omega),h,
     move_within (by omega) (by omega) (by omega),(by omega : 0 < R)⟩

private theorem within_mono {A : Type} {c : Prog A} {R D : ℕ} (h : Within R c) (hr : R ≤ D) :
    Within D c := by
  induction c with
  | pass | again => trivial
  | push | pop => exact lt_of_lt_of_le h hr
  | look i branches ih => exact ⟨lt_of_lt_of_le h.1 hr,fun v => ih v (h.2 v)⟩
  | join a b aih bih => exact ⟨aih h.1,bih h.2⟩
  | tie a ih => exact ih h

theorem route_within {R : ℕ} (hR : 3 ≤ R) (moveRow : M → Cmd) (hm : ∀ m, Within R (moveRow m))
    (steps : List (ℕ × M)) : Within R (routeCommand moveRow steps) := by
  apply series_within hR
  rintro (_ | ⟨j,m⟩)
  · exact within_mono (cell_within 0) hR
  · exact ⟨underHeader_within hR (within_mono (cell_within j) hR),hm m⟩

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

private theorem build_map {A B : Type} (c : B → Cmd) (f : A → B) (xs : List A) :
    build c (xs.map f) = build (c ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,build,Function.comp_apply,ih]

theorem series_map {A B : Type} (c : B → Cmd) (f : A → B) (xs : List A) :
    seriesCommand c (xs.map f) = seriesCommand (c ∘ f) xs := by
  simp only [seriesCommand,← List.map_reverse,build_map]

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntax
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric syntax and compiler sites for structured P192 programs

A look instruction stores its complete finite branch table. A site stores the
codes for the enclosing ties as well as the code for the current instruction.
The constructor rules below build these data directly from a program family.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication

variable {A : Type} [Fintype A] (letter : A ↪ ℕ)

theorem file_push (i : ℕ) (a : A) : file letter (.push i a) = root [1,i,letter a] [] := by
  rw [file, Prog.sites.eq_def]; rfl

theorem file_pop (i : ℕ) : file letter (.pop i) = root [2,i] [] := by
  rw [file, Prog.sites.eq_def]; rfl

variable {X : Type} [Primcodable X]

theorem effective_push {i : X → ℕ} {a : X → A} (hi : Computable i)
    (ha : Computable fun x => letter (a x)) : Effective letter (fun x => .push (i x) (a x)) := by
  simp only [Effective, file_push]
  exact primrec_root.to_comp.comp (Computable.list_cons.comp (Computable.const 1)
    (Computable.list_cons.comp hi (Computable.list_cons.comp ha (Computable.const []))))
    (Computable.const [])

theorem effective_pop {i : X → ℕ} (hi : Computable i) :
    Effective letter (fun x => .pop (i x)) := by
  simp only [Effective, file_pop]
  exact primrec_root.to_comp.comp (Computable.list_cons.comp (Computable.const 2)
    (Computable.list_cons.comp hi (Computable.const []))) (Computable.const [])

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMEffectiveCell
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable source-row selection and compilation of a literal movement bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM
open IntegerMultiplication IntegerMultiplication.Code LoomRegisters GeneratorSyntax

variable {X M K : Type} [Primcodable X] [Primcodable M] [Primcodable K]

theorem nodeFile_file (c : Cmd) :
    nodeFile (file ltr c) = file ltr (splitRoot 0 (fun _ => .pass) c) := by
  rw [splitRoot,← lookFile_file]
  change lookFile 0 _ = lookFile 0 _
  congr 1
  apply List.map_congr_left
  rintro (_ | (b | _ | _)) _
  all_goals simp [joinFile_file]

theorem computable_nodeFile : Computable nodeFile := by
  apply primrec_lookFile.to_comp.comp (Computable.const 0)
  apply computable_options_map Prog.options
  intro a _
  by_cases h : a = some Ltr.node
  · simp only [ite_eq_left h]
    exact primrec_joinFile.to_comp.comp
      (Computable.const (file ltr (.pop 0))) (Computable.id (α:=File))
  · simp only [ite_eq_right h]
    exact Computable.const _

theorem effective_cell {n : X → ℕ} (hn : Computable n) :
    Effective ltr (fun x => cellCommand (n x)) := by
  let step (xs : ℕ × File) := nodeFile (joinFile (file ltr (discard 0)) xs.2)
  have hs : Computable step := computable_nodeFile.comp
    (primrec_joinFile.to_comp.comp (Computable.const _) Computable.snd)
  have run := Computable.nat_rec hn (Computable.const (file ltr (cellCommand 0)))
    (hs.comp (Computable.snd (α:=X))).to₂
  apply run.of_eq
  intro x
  change Nat.rec _ (fun j acc => step (j,acc)) (n x) = file ltr (cellCommand (n x))
  induction n x with
  | zero => rfl
  | succ i ih =>
    simp only [step,ih,joinFile_file,nodeFile_file]
    rfl

theorem effective_underHeader {c : X → Cmd} (hc : Effective ltr c) :
    Effective ltr (fun x => underHeader (c x)) :=
  (computable_nodeFile.comp ((effective_const ltr (move 0 1 2)).join
    (hc.join (effective_const ltr ((move 1 0 2).join (pack 0)))))).of_eq
      (fun _ => nodeFile_file _)

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective list folds for parameterized P192 program generation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication

variable {X B S : Type} [Primcodable X] [Primcodable B] [Primcodable S]

/-- Right-fold a computably generated sequence, allowing the accumulator update
to depend on the family parameter and to perform an arbitrary total computation. -/
theorem computable_foldr {l : X → List B} {z : X → S} {f : X → B × S → S}
    (hl : Computable l) (hz : Computable z) (hf : Computable₂ f) :
    Computable fun x => (l x).foldr (fun b s => f x (b,s)) (z x) := by
  let step (x : X) (ns : ℕ × S) : S :=
    Option.casesOn ((l x)[(l x).length - (ns.1+1)]?) ns.2 (fun b => f x (b,ns.2))
  have len := Computable.list_length.comp hl
  have hs : Computable₂ step := by
    let j : X × ℕ × S → ℕ := fun v => (l v.1).length - (v.2.1+1)
    have hj : Computable j := Primrec.nat_sub.to_comp.comp (len.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd))
    apply Computable.option_casesOn (Computable.list_getElem?.comp (hl.comp Computable.fst) hj)
      (Computable.snd.comp Computable.snd)
    exact hf.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have run := Computable.nat_rec len hz hs
  apply run.of_eq
  intro x
  have partialRun (n : ℕ) (h : n ≤ (l x).length) :
      Nat.rec (z x) (fun j acc => step x (j,acc)) n =
        ((l x).drop ((l x).length-n)).foldr (fun b s => f x (b,s)) (z x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hj : (l x).length - (n+1) < (l x).length := by omega
      have eq : (l x).length - (n+1) + 1 = (l x).length - n := by omega
      rw [List.drop_eq_getElem_cons hj, eq]
      simp [step, List.getElem?_eq_getElem hj, ih (by omega)]
  simpa only [Nat.sub_self, List.drop_zero] using partialRun (l x).length le_rfl

theorem computable_map {l : X → List B} {f : X → B → S}
    (hl : Computable l) (hf : Computable₂ f) :
    Computable fun x => (l x).map (f x) := by
  have step : Computable₂ (fun x (v : B × List S) => f x v.1 :: v.2) :=
    Computable.list_cons.comp (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  apply (computable_foldr (z := fun _ => []) hl (Computable.const []) step).of_eq
  intro x
  induction l x <;> simp_all

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective generation of variable pivot code

The compiler enumerates the serialized control file of a pivot batch from the
radix, number of slots and ordinary list of pairs of natural ranks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code GeneratorSyntax

variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]

theorem emit_pair {u v : X → Tree}
    (hu : Effective ltr fun x => Task.prepare 0 (u x))
    (hv : Effective ltr fun x => Task.prepare 0 (v x)) :
    Effective ltr fun x => Task.prepare 0 (.fork (u x) (v x)) :=
  hv.join (hu.join (effective_const ltr (pack 0)))

theorem emit_list [Codec A] {l : X → List A}
    (hl : Computable l) (he : Effective ltr fun a : A => Task.prepare 0 (send a)) :
    Effective ltr fun x => Task.prepare 0 (send (l x)) := by
  let step (_ : X) (s : A × File) :=
    joinFile s.2 (joinFile (file ltr (Task.prepare 0 (send s.1))) (file ltr (pack 0)))
  have hs : Computable₂ step :=
    (primrec_joinFile.to_comp.comp (Computable.snd.comp Computable.snd)
      (primrec_joinFile.to_comp.comp (he.comp (Computable.fst.comp Computable.snd))
        (Computable.const _))).to₂
  have gen := computable_foldr (z:=fun _ => file ltr (Task.prepare 0 (send ([] : List A)))) hl
    (Computable.const _) hs
  apply gen.of_eq
  intro x
  dsimp only
  induction l x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldr_cons,ih]
    simp only [step,joinFile_file,send_cons,Task.prepare]

theorem emit_tally : Effective ltr fun t : Tally => Task.prepare 0 (send t) :=
  emit_list Computable.id ((effective_const ltr (Task.prepare 0 (send ()))).of_eq
    (fun ⟨⟩ => rfl))

theorem emit_cuts : Effective ltr fun c : Cuts => Task.prepare 0 (send c) := by
  apply emit_pair (emit_tally.comp Computable.fst)
  apply emit_pair (emit_tally.comp (Computable.fst.comp Computable.snd))
  exact emit_pair (emit_tally.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
    (emit_tally.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))

theorem effective_command (core : Cmd) {sp : X → Spec} (hs : Computable sp) :
    Effective ltr fun x => command core (sp x) := by
  have h := emit_pair (emit_tally.comp (Computable.fst.comp hs))
    (emit_list (Computable.snd.comp hs) emit_cuts)
  have body := (h.join ((effective_const ltr (pack 0)).join (effective_const ltr core))).join
    (effective_const ltr (pack 0))
  have branch : Effective ltr (fun x => prepare core (sp x)) := (InterchangeROM.computable_nodeFile.comp body).of_eq
    (fun x => InterchangeROM.nodeFile_file _)
  exact branch.join (effective_const ltr (InterchangeBatch.batch (.again 1)))

theorem metadata_eq {J : Type} {n : ℕ} (b : ℕ) (ord : J ≃ Fin n) (pairs : List (J × J)) :
    metadata b ord pairs = numericSpec b n (pairs.map fun p => ((ord p.1).val,(ord p.2).val)) := by
  simp [metadata,numericSpec,List.map_map]

theorem computable_tally : Computable tally := by
  apply (Primrec.list_map Primrec.list_range ((Primrec.const ()).to₂)).to_comp.of_eq
  intro n
  simp [tally]

theorem computable_numericSpec {p n : X → ℕ} {pairs : X → List (ℕ × ℕ)}
    (hp : Computable p) (hn : Computable n) (hxy : Computable pairs) :
    Computable fun x => numericSpec (p x) (n x) (pairs x) := by
  have a : Computable fun v : X × ℕ × ℕ => v.2.1 := Computable.fst.comp Computable.snd
  have b : Computable fun v : X × ℕ × ℕ => v.2.2 := Computable.snd.comp Computable.snd
  have afterRank (r : X × ℕ × ℕ → ℕ) (hr : Computable r) :
      Computable fun v => tally (n v.1 - r v - 1) :=
    computable_tally.comp (Primrec.nat_sub.to_comp.comp
      (Primrec.nat_sub.to_comp.comp (hn.comp Computable.fst) hr) (Computable.const 1))
  exact (computable_tally.comp hp).pair (computable_map hxy ((computable_tally.comp a).pair
    ((afterRank _ a).pair ((computable_tally.comp b).pair (afterRank _ b)))).to₂)

theorem effective_pivots (core : Cmd) {p n : X → ℕ} {pairs : X → List (ℕ × ℕ)}
    (hp : Computable p) (hn : Computable n) (hpairs : Computable pairs) :
    Effective ltr fun x => command core (numericSpec (p x) (n x) (pairs x)) :=
  effective_command core (computable_numericSpec hp hn hpairs)

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMirrorCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective specialization of a physical native field reversal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMirror

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic NearSquareRoot.Space
  NearSquareRoot.InterchangeROMAddress CommonRegisters RegisterWitness GeneratorSyntax

theorem uniform_registers : ∃ R : ℕ, ∀ place, Within R (compiled place) := by
  obtain ⟨R,hR,hp,hm⟩ : ∃ R : ℕ, 0 < R ∧ Within R projector ∧ Within R command := by
    exact ((Filter.eventually_gt_atTop (0 : ℕ)).and ((RegisterSelect.within_eventually projector).and
      (RegisterSelect.within_eventually command))).exists
  exact ⟨R, fun place => ⟨splitRoot_within.mpr ⟨hR,trivial,trivial,
    ⟨⟨(prepare_within _).mpr hR,⟨hR,hp⟩⟩,hR⟩⟩,hm⟩⟩


theorem effective_select {X : Type} [Primcodable X] {l : X → Location} (hl : Computable l)
    (core kernel : Cmd) : Effective ltr (fun x => selectAndRun core kernel (l x)) := by
  have atom : Effective ltr (fun a : Bool => Task.prepare 0 (send a)) := by
    apply (Computable.cond Computable.id (Computable.const (file ltr (Task.prepare 0 (send true))))
      (Computable.const (file ltr (Task.prepare 0 (send false))))).of_eq
    intro x
    cases x <;> rfl
  have lit := emit_pair (atom.comp (Computable.fst.comp hl)) (emit_cuts.comp (Computable.snd.comp hl))
  have body := (lit.join ((effective_const ltr (pack 0)).join (effective_const ltr core))).join
    (effective_const ltr (pack 0))
  have node : Effective ltr (fun x => selectHeader core (l x)) :=
    (InterchangeROM.computable_nodeFile.comp body).of_eq (fun x => InterchangeROM.nodeFile_file _)
  exact node.join (effective_const ltr kernel)

theorem computable_location {X : Type} [Primcodable X] {p n : X → ℕ} {s : X → Bool × ℕ}
    (hp : Computable p) (hn : Computable n) (hs : Computable s) :
    Computable (fun x => numericLocation (p x) (n x) (s x)) := by
  let k := fun x => (s x).2
  have loc : Computable k := Computable.snd.comp hs
  exact (Computable.fst.comp hs).pair ((computable_tally.comp hp).pair
    ((computable_tally.comp hn).pair ((computable_tally.comp loc).pair
      (computable_tally.comp (Primrec.nat_sub.to_comp.comp (Primrec.nat_sub.to_comp.comp hn loc)
        (Computable.const 1))))))

theorem effective_compiled {X : Type} [Primcodable X] {p n : X → ℕ} {s : X → Bool × ℕ}
    (hp : Computable p) (hn : Computable n) (hs : Computable s) :
    Effective ltr fun x => compiled (numericLocation (p x) (n x) (s x)) :=
  effective_select (computable_location hp hn hs) projector command

end InterchangeROMMirror

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAffineStatic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective ROM generation of affine coefficients and carry classes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAffineMask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  GeneratorSyntax InterchangeROMAddress

/-- Binary numeral formation is effective even when the schedule and its
alphabet size vary. -/
theorem primrec_born : Primrec born := by
  let expand (_ : Unit) (l : List Word) : Option Word :=
    some (if l.length=0 then [] else parity l.length :: l.getD (l.length/2) [])
  have h : Primrec₂ expand := by
    have len : Primrec (fun p : Unit × List Word => p.2.length) := Primrec.list_length.comp .snd
    have dig : Primrec (fun p : Unit × List Word => parity p.2.length) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp len (Primrec.const 2)) (Primrec.const 1)).decide
    exact (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp len (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp dig ((Primrec.list_getD []).comp .snd
        (Primrec.nat_div.comp len (Primrec.const 2)))))).to₂
  have hb := Primrec.nat_strong_rec (fun (_ : Unit) => born) h (by
    intro a n
    simp only [expand,List.length_map,List.length_range]
    by_cases hn : n=0
    · simp [hn]
    have hn' : 0<n := by omega
    have ht : n/2<n := Nat.div_lt_self hn' (by decide)
    rw [ite_eq_right hn,birth hn']
    simp [List.getD_eq_getElem?_getD, ht])
  exact hb.comp (Primrec.const ()) Primrec.id

private theorem primrec_row : Primrec encoded :=
  (primrec_born.comp Primrec.fst).pair ((primrec_born.comp (Primrec.fst.comp Primrec.snd)).pair
    (primrec_born.comp (Primrec.snd.comp Primrec.snd)))

private theorem primrec_edge : Primrec edge :=
  Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd))

theorem primrec_colors : Primrec₂ colors := by
  let X := Row ℕ × Row ℕ
  have initial : Primrec (fun v : X => List.range (edge v.1)) := Primrec.list_range.comp (primrec_edge.comp .fst)
  have other : Primrec (fun v : X × ℕ => List.range (edge v.1.2)) :=
    Primrec.list_range.comp (primrec_edge.comp (Primrec.snd.comp .fst))
  have each : Primrec₂ (fun v : X => fun (k : ℕ) => (List.range (edge v.2)).map fun l => (k,l)) :=
    (Primrec.list_map other (((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂)).to₂
  exact (Primrec.list_flatMap initial each).to₂

set_option maxHeartbeats 900000 in
theorem primrec_template : Primrec₂ template := by
  let f := fun v : (Row ℕ × Row ℕ) × Class ℕ => (born v.2.1,born v.2.2)
  have each : Primrec f := (primrec_born.comp (Primrec.fst.comp Primrec.snd)).pair
    (primrec_born.comp (Primrec.snd.comp Primrec.snd))
  exact (((primrec_row.comp Primrec.fst).pair (primrec_row.comp Primrec.snd)).pair
    (Primrec.list_map (primrec_colors.comp Primrec.fst Primrec.snd) each.to₂)).to₂

theorem primrec_widthRows : Primrec (fun p : Bool × ℕ × ℕ => widthRows p.1 p.2.1 p.2.2) := by
  have top : Primrec (fun p : Bool × ℕ × ℕ => p.2.1) := Primrec.fst.comp .snd
  have den : Primrec (fun p : Bool × ℕ × ℕ => p.2.2) := Primrec.snd.comp .snd
  simpa only [widthRows,Bool.cond_eq_ite] using (top.pair ((Primrec.const 0).pair (Primrec.cond Primrec.fst top (Primrec.const 0)))).pair
    (den.pair (Primrec.const (0,0)))

theorem primrec_gatherRows : Primrec (fun p : Bool × ℕ × ℕ => gatherRows p.1 p.2.1 p.2.2) := by
  have top : Primrec (fun p : Bool × ℕ × ℕ => p.2.1) := Primrec.fst.comp .snd
  have den : Primrec (fun p : Bool × ℕ × ℕ => p.2.2) := Primrec.snd.comp .snd
  simpa only [gatherRows,Bool.cond_eq_ite] using (den.pair ((Primrec.cond Primrec.fst (Primrec.const 0) top).pair (Primrec.const 0))).pair
    (den.pair ((Primrec.cond Primrec.fst top (Primrec.const 0)).pair (Primrec.const 0)))

private theorem emit_word : Effective ltr fun w : Word => Task.prepare 0 (send w) := by
  apply emit_list Computable.id
  apply (Computable.cond (Computable.id (α:=Bool)) (Computable.const (file ltr (Task.prepare 0 (send true))))
    (Computable.const (file ltr (Task.prepare 0 (send false))))).of_eq
  intro b
  cases b <;> rfl

private theorem emit_binary_row : Effective ltr fun r : Row Word => Task.prepare 0 (send r) :=
  emit_pair (emit_word.comp Computable.fst)
    (emit_pair (emit_word.comp (Computable.fst.comp Computable.snd)) (emit_word.comp (Computable.snd.comp Computable.snd)))

theorem effective_static : Effective ltr fun s : Static => Task.prepare 0 (send s) := by
  apply emit_pair
  · exact emit_pair (emit_binary_row.comp (Computable.fst.comp Computable.fst))
      (emit_binary_row.comp (Computable.snd.comp Computable.fst))
  · exact emit_list Computable.snd (emit_pair (emit_word.comp Computable.fst) (emit_word.comp Computable.snd))

theorem effective_literal {X : Type} [Primcodable X] {A B : X → Row ℕ} (ha : Computable A) (hb : Computable B) :
    Effective ltr fun x => Task.prepare 0 (send (template (A x) (B x))) :=
  effective_static.comp (primrec_template.to_comp.comp ha hb)

end InterchangeAffineMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective affine controls on one native interchange layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic CommonRegisters RegisterWitness GeneratorSyntax
  Space AffineAddress InterchangeROMAddress

theorem uniform_registers : ∃ R, ∀ s, Within R (compile core s) := by
  obtain ⟨R,hR,hc⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and (RegisterSelect.within_eventually core)).exists
  exact ⟨R,fun s => ⟨(prepare_within (R:=R) (i:=0) (send s)).mpr hR,hR,hc⟩⟩

private theorem emit_location {X : Type} [Primcodable X] {l : X → Location} (hl : Computable l) :
    Effective ltr fun x => Task.prepare 0 (send (l x)) := by
  have atom : Effective ltr (fun a : Bool => Task.prepare 0 (send a)) := by
    apply (Computable.cond Computable.id (Computable.const (file ltr (Task.prepare 0 (send true))))
      (Computable.const (file ltr (Task.prepare 0 (send false))))).of_eq
    intro b
    cases b <;> rfl
  exact emit_pair (atom.comp (Computable.fst.comp hl)) (emit_cuts.comp (Computable.snd.comp hl))

theorem effective {X : Type} [Primcodable X] {p n : X → ℕ} {x y : X → Bool × ℕ}
    {A B : X → InterchangeAffineMask.Row ℕ} (hp : Computable p) (hn : Computable n) (hx : Computable x) (hy : Computable y)
    (ha : Computable A) (hb : Computable B) :
    Effective ltr fun i => compile core
      ((InterchangeROMMirror.numericLocation (p i) (n i) (x i),InterchangeROMMirror.numericLocation (p i) (n i) (y i)),
        InterchangeAffineMask.template (A i) (B i)) := by
  have locs := emit_pair (emit_location (InterchangeROMMirror.computable_location hp hn hx))
    (emit_location (InterchangeROMMirror.computable_location hp hn hy))
  exact (emit_pair locs (InterchangeAffineMask.effective_literal ha hb)).join
    ((effective_const ltr (pack 0)).join (effective_const ltr core))

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineWidth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The standalone signed affine width command on native packed records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic CommonRegisters RegisterWitness GeneratorSyntax
  Space AffineAddress InterchangeROMAddress

theorem width_registers : ∃ R, ∀ neg l s, Within R (widthCommand neg l s) := by
  obtain ⟨a,ha⟩ := uniform_registers
  obtain ⟨b,hb⟩ := InterchangeROMMirror.uniform_registers
  obtain ⟨c,hp,hr⟩ := ((RegisterSelect.within_eventually parkHeader).and
    (RegisterSelect.within_eventually returnHeader)).exists
  let R := max a (max b c)
  have h₁ := RegisterSelect.within_mono (A:=Ltr) (R:=a) (S:=R) (le_max_left ..)
  have h₂ := RegisterSelect.within_mono (A:=Ltr) (R:=b) (S:=R) ((le_max_left ..).trans (le_max_right ..))
  have h₃ := RegisterSelect.within_mono (A:=Ltr) (R:=c) (S:=R) ((le_max_right ..).trans (le_max_right ..))
  refine ⟨R,fun n loc static => ?_⟩
  cases n with
  | false => exact h₁ _ (ha static)
  | true => exact ⟨⟨h₃ _ hp,h₂ _ (hb loc),h₃ _ hr⟩,h₁ _ (ha static)⟩

theorem width_effective {X : Type} [Primcodable X] {p n : X → ℕ} {s : X → Bool × ℕ}
    {neg : X → Bool} {top down : X → ℕ} (hp : Computable p) (hn : Computable n)
    (hs : Computable s) (hneg : Computable neg) (ht : Computable top) (hd : Computable down) :
    Effective ltr fun x => numericWidth (p x) (n x) (s x) (neg x) (top x) (down x) := by
  have rows := InterchangeAffineMask.primrec_widthRows.to_comp.comp (hneg.pair (ht.pair hd))
  have lanes := effective hp hn hs hs (Computable.fst.comp rows) (Computable.snd.comp rows)
  have pre := effective_restoring (InterchangeROMMirror.effective_compiled hp hn hs)
  apply (Computable.cond hneg (pre.join lanes) lanes).of_eq
  intro x
  cases h : neg x <;> simp only [numericWidth,widthCommand,h,Bool.cond_false,Bool.cond_true]

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressOpcode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dispatch for each operation in a numerical movement program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom CommonRegisters RegisterWitness GeneratorSyntax
  InterchangeROMAddress
open InterchangeAffineMask (gatherRows)

theorem pivot_core : ∃ R K d, (∀ sp, Within R (InterchangeROMAddress.command pivotCore sp)) ∧
    ∀ spec h (stream : Tree) env deck,
      Fits env (InterchangeROMAddress.prepare pivotCore spec) (pile 0 (.fork (send h) stream) deck)
        (pile 0 (.fork (send (plan (spec,h))) stream) deck) (headerTime spec h K d) :=
  exists_core.choose_spec

theorem within : ∃ R, ∀ b n o, Within R (dispatch b n o) := by
  obtain ⟨R,hr⟩ := Affine.width_registers
  obtain ⟨S,hs⟩ := Affine.uniform_registers
  obtain ⟨T,_,_,ht,_⟩ := pivot_core
  refine ⟨max R (max S T),fun b n o => ?_⟩
  unfold dispatch
  split
  · exact RegisterSelect.within_mono (le_max_left ..) _ (hr ..)
  split
  · exact RegisterSelect.within_mono ((le_max_left ..).trans (le_max_right ..)) _ (hs _)
  · exact RegisterSelect.within_mono ((le_max_right ..).trans (le_max_right ..)) _ (ht _)

theorem effective {X : Type} [Primcodable X] {b n : X → ℕ} {op : X → Opcode.Op}
    (hb : Computable b) (hn : Computable n) (ho : Computable op) :
    Effective ltr fun x => dispatch (b x) (n x) (op x) := by
  have tag : Computable fun x => Opcode.tag (op x) := Computable.fst.comp ho
  have tgt : Computable fun x => Opcode.target (op x) := Computable.fst.comp (Computable.snd.comp ho)
  have tail_ := Computable.snd.comp (Computable.snd.comp ho)
  have src : Computable fun x => Opcode.source (op x) := Computable.fst.comp tail_
  have coeff := Computable.snd.comp tail_
  have neg : Computable fun x => Opcode.negative (op x) := Computable.fst.comp coeff
  have top : Computable fun x => Opcode.numerator (op x) := Computable.fst.comp (Computable.snd.comp coeff)
  have down : Computable fun x => Opcode.denominator (op x) := Computable.snd.comp (Computable.snd.comp coeff)
  have hg := InterchangeAffineMask.primrec_gatherRows.to_comp.comp (neg.pair (top.pair down))
  have gather := Affine.effective hb hn src tgt (Computable.fst.comp hg) (Computable.snd.comp hg)
  have width := Affine.width_effective hb hn tgt neg top down
  have piv := effective_pivots pivotCore hb hn (Computable.list_cons.comp
    ((Computable.snd.comp tgt).pair (Computable.snd.comp src)) (Computable.const []))
  have h0 := Primrec.eq.decide.to_comp.comp tag (Computable.const 0)
  have h1 := Primrec.eq.decide.to_comp.comp tag (Computable.const 1)
  apply (Computable.cond h0 width (Computable.cond h1 gather piv)).of_eq
  intro x
  by_cases z : Opcode.tag (op x)=0
  · simp only [dispatch,z,ite_true, if_true,decide_true,Bool.cond_true]
  by_cases o : Opcode.tag (op x)=1
  · simp [dispatch,o,numericGather]
  simp [dispatch,z,o]

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxFoldJoin
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective concatenation of P192 programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication
variable {X B : Type} [Primcodable X] [Primcodable B]

variable {A : Type} [Fintype A] (letter : A ↪ ℕ)

set_option maxHeartbeats 800000 in
/-- Concatenation of a computably generated list of physical program fragments. -/
theorem effective_foldr_join {l : X → List B} {p : X → B → Prog A} {z : X → Prog A}
    (hl : Computable l) (hp : Effective letter (fun v : X × B => p v.1 v.2))
    (hz : Effective letter z) :
    Effective letter (fun x => (l x).foldr (fun b s => (p x b).join s) (z x)) := by
  change Computable (fun v : X × B => file letter (p v.1 v.2)) at hp
  change Computable (fun x => file letter (z x)) at hz
  have step : Computable₂ (fun (x : X) (v : B × File) => joinFile (file letter (p x v.1)) v.2) :=
    primrec_joinFile.to_comp.comp
      (hp.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  have run := computable_foldr (l := l) (z := fun x => file letter (z x))
    (f := fun x (v : B × File) => joinFile (file letter (p x v.1)) v.2) hl hz step
  unfold Effective
  apply run.of_eq
  intro x
  change (l x).foldr (fun b s => joinFile (file letter (p x b)) s) (file letter (z x)) =
    file letter ((l x).foldr (fun b s => (p x b).join s) (z x))
  induction l x with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, joinFile_file]

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMEffectiveSeries
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective bank routing -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM
open IntegerMultiplication IntegerMultiplication.Code LoomRegisters GeneratorSyntax

variable {X M K : Type} [Primcodable X] [Primcodable M] [Primcodable K]

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

omit [Primcodable K] in
private theorem build_fold (p : K → Cmd) (l : List K) :
    build p l = l.foldr (fun a rest => ((clone 1 0 2).join ((p a).join (pack 0))).join rest) .pass := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [build,List.foldr_cons,ih]

theorem effective_series {p : X → K → Cmd} {l : X → List K}
    (hp : Effective ltr (fun v : X × K => p v.1 v.2)) (hl : Computable l) :
    Effective ltr (fun x => seriesCommand (p x) (l x)) := by
  let field := fun x k => (clone 1 0 2).join ((p x k).join (pack 0))
  have gen := effective_foldr_join ltr (l:=fun x => (l x).reverse) (p:=field)
    (z:=fun _ => .pass) (Primrec.list_reverse.to_comp.comp hl)
    ((effective_const ltr (clone 1 0 2)).join (hp.join (effective_const ltr (pack 0))))
    (effective_const ltr .pass)
  have b : Effective ltr (fun x => build (p x) (l x).reverse) :=
    gen.of_eq (fun x => congrArg (file ltr) (build_fold _ _).symm)
  exact (effective_const ltr (move 0 1 2)).join
    ((effective_const ltr (give 0 false)).join (b.join (effective_const ltr (discard 1))))

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMSequence
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A generated affine and recursive instruction sequence on one row

The shape header stays on register one. Each instruction receives a fresh
copy beside the current payload and must return the next payload on register
zero. The payload crosses no register during dispatch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMSequence

open IntegerMultiplication IntegerMultiplication.Code CommonRegisters LoomRegisters Space GeneratorSyntax
  NearSquareRoot.InterchangeBatch

theorem within {M : Type} {R : ℕ} (hR : 3≤R) (cmd : M → Cmd) (hcmd : ∀ m, Within R (cmd m))
    (ms : List M) : Within R (command cmd ms) := by
  refine ⟨split_within (by omega) (fun _ => trivial) (move_within (by omega) (by omega) (by omega)),?_⟩
  induction ms with
  | nil => exact discard_within (by omega)
  | cons m ms ih => exact ⟨⟨clone_within (by omega) (by omega) (by omega), (by omega : 0<R)⟩,hcmd m,ih⟩

theorem body_map {M N : Type} (cmd : M → Cmd) (g : N → M) (ms : List N) :
    body cmd (ms.map g) = body (cmd ∘ g) ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [List.map_cons,body,ih,Function.comp_apply]

/-- An effective opcode compiler gives an effective whole-word compiler
for every computable generated word. -/
theorem effective_command {X M : Type} [Primcodable X] [Primcodable M] (cmd : M → Cmd)
    (hc : Effective ltr cmd) {ms : X → List M} (hm : Computable ms) :
    Effective ltr fun x => command cmd (ms x) := by
  let append (_ : X) (x : M × File) := joinFile (file ltr frame) (joinFile (file ltr (cmd x.1)) x.2)
  have hf : Computable₂ append := (primrec_joinFile.to_comp.comp (Computable.const _)
    (primrec_joinFile.to_comp.comp (hc.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd))).to₂
  have act := computable_foldr (z:=fun _ => file ltr (discard 1)) hm (Computable.const _) hf
  have work : Effective ltr (fun x => body cmd (ms x)) := by
    apply act.of_eq
    intro x
    dsimp only
    induction ms x with
    | nil => rfl
    | cons m ms ih => simp only [List.foldr_cons,append,ih,body,joinFile_file]
  exact (effective_const ltr start).join work

/-- The individual instruction compiler can depend on the common stage
index as well as on its entry in the word. -/
theorem effective_family {X M : Type} [Primcodable X] [Primcodable M] (cmd : X → M → Cmd)
    (hc : Effective ltr (fun z : X × M => cmd z.1 z.2)) {ms : X → List M} (hm : Computable ms) :
    Effective ltr fun x => command (cmd x) (ms x) := by
  have tagged : Computable (fun x => (ms x).map (fun m => (x,m))) :=
    computable_map hm (Computable.fst.pair Computable.snd).to₂
  apply (effective_command (fun z : X × M => cmd z.1 z.2) hc tagged).of_eq
  intro x
  simp only [command,body_map,Function.comp_def]

end InterchangeROMSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One effective physical program for a finite word of movements -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMAddress InterchangeAddress
  InterchangeSpace GeneratorSyntax

theorem word_effective {X : Type} [Primcodable X] {b n : X → ℕ} {ops : X → Opcode.Word}
    (hb : Computable b) (hn : Computable n) (ho : Computable ops) :
    Effective ltr fun x => word (b x) (n x) (ops x) :=
  InterchangeROMSequence.effective_family (fun x => dispatch (b x) (n x))
    (effective (hb.comp Computable.fst) (hn.comp Computable.fst) Computable.snd) ho

theorem word_within : ∃ R, ∀ b n o, CommonRegisters.Within R (word b n o) := by
  obtain ⟨R,hr⟩ := within
  exact ⟨max 3 R, fun b n ops => InterchangeROMSequence.within (le_max_left ..)
    (dispatch b n) (fun m => RegisterSelect.within_mono (le_max_right ..) _ (hr b n m)) ops⟩

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single finite-control kernel for splitting a recursive request header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFrame

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic IntegerMultiplication.Staff
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMAddress

attribute [local fun_prop] Easy.append

attribute [local fun_prop] glue

/-- The encoded split uses the exact three P192 native request layouts. -/
theorem split_header (b n : ℕ) (a : Request b) :
    split ((tally b,tally n),header a.width a.before a.between a.after_) =
      (header 1 a.before (Request.headAfter n a ++ a.between) (Request.headAfter n a ++ a.after_),
       header (Request.tail n a.width) (a.before ++ Request.tailBefore n a)
         (a.between ++ Request.tailBefore n a) a.after_,
       header (Request.lanes n a.width) (a.before ++ [b])
         (InterchangeFrame.gap b 1 (Request.tail n a.width) a.between)
         (InterchangeFrame.post b (Request.tail n a.width) a.after_)) := by
  have remain : remaining ((tally b,tally n),header a.width a.before a.between a.after_) =
      tally (a.width-1) := by simp [remaining,header,cutLists,tally,List.drop_replicate]
  let x : Input := ((tally b,tally n),header a.width a.before a.between a.after_)
  have div : division x = (tally (Request.lanes n a.width),tally (Request.tail n a.width)) := by
    change quot (remaining x,tally n) = _
    rw [show remaining x = tally (a.width-1) from remain]
    apply quot_r
  have mid : middle x = shape (Rack (field b (Request.lanes n a.width)) n) := by
    change copies (tally n,(division x).1.map fun _ => tally b) = _
    rw [div,shape_field,copy_shape]
  have last : lastWord x = shape (field b (Request.tail n a.width)) := by
    change (division x).2.map (fun _ => tally b) = _
    rw [div,shape_field]
  change split x = _
  simp only [split, mid, last, div]
  dsimp only [x,header]
  simp [Request.headAfter,Request.tailBefore,InterchangeFrame.gap,InterchangeFrame.post,shape,field]

end InterchangeROMFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMDriver
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The effective outer command of the recursive interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFrame

open IntegerMultiplication IntegerMultiplication.Code Space CommonRegisters GeneratorSyntax

/-- The prelude_ finishes before passing its single value to the stage. Thus
its full local footprint can be reused by every later recursive descent.
Only one pending join must be accounted for during this prelude_. -/
theorem node_run (b n : ℕ) (prelude_ stage : Cmd) (env : Env) (deck : Deck) (base : ℕ)
    (hd : DeckCap base deck) (input middle output : Tree) (select : Bool)
    (t u cap depth : ℕ)
    (pre : Fits env prelude_ (pile 0 (.fork (literal b n) input) deck)
      (pile 0 (.fork (.atom select) middle) deck) t)
    (chosen : BoundedFits env (bif select then stage else .pass) (pile 0 middle deck)
      (pile 0 output deck) u cap depth) :
    let localTime := 5*(literal b n).count + t + 10
    BoundedFits env (node prelude_ stage b n) (pile 0 input deck) (pile 0 output deck)
      (localTime + u + 10)
      (max cap (base + max (input.count+localTime) (middle.count+2)))
      (max depth (localTime+1)) := by
  intro localTime
  let data := max cap (base + max (input.count+localTime) (middle.count+2))
  let stack := max depth (localTime+1)
  have code := ((Task.fits_prepare 0 (literal b n) env (pile 0 input deck)).join
    (fits_pack (literal b n) input deck 0 env)).join pre
  have head := BoundedFits.of_fits (code.mono (show _ ≤ localTime by dsimp [localTime]; omega))
    (cap:=data) (depth:=localTime) (fun i => by
      have h := (hd.pile 0 input) i
      dsimp only [data]
      omega) le_rfl
  have tailRun := chosen.mono (cap':=data) (depth':=stack) le_rfl (le_max_left ..) (le_max_left ..)
  have decoded := BoundedFits.decodeBit tailRun
    (cap:=data) (depth:=stack) ((hd.pile 0 (.fork (.atom select) middle)).mono (by
      dsimp only [data,Tree.count]; omega)) (by dsimp only [stack]; omega)
  exact (head.join decoded (by dsimp [stack]; omega)).mono (by omega) le_rfl le_rfl

end InterchangeROMFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective finite movement lists -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM
open IntegerMultiplication IntegerMultiplication.Code LoomRegisters GeneratorSyntax

variable {X M : Type} [Primcodable X] [Primcodable M]

/-- One numeric generation algorithm handles all finite movement lists even
when both the selected ranks and the move implementations vary. -/
theorem effective_route {entries : X → List (ℕ × M)} {op : X → M → Cmd}
    (he : Computable entries) (ho : Effective ltr (fun v : X × M => op v.1 v.2)) :
    Effective ltr (fun x => routeCommand (op x) (entries x)) := by
  apply effective_series (p:=fun x a => routePart (op x) a)
    (l:=fun x => none :: (entries x).map some)
  · let A := X × Option (ℕ × M)
    have hm : Computable (fun v : A × (ℕ × M) => (v.1.1,v.2.2)) :=
      (Computable.fst.comp Computable.fst).pair (Computable.snd.comp Computable.snd)
    change Computable (fun v : X × M => file ltr (op v.1 v.2)) at ho
    have hd : Effective ltr (fun v : A × (ℕ × M) => op v.1.1 v.2.2) :=
      Computable.comp (f:=fun v : X × M => file ltr (op v.1 v.2))
        (g:=fun v : A × (ℕ × M) => (v.1.1,v.2.2)) ho hm
    have hc : Effective ltr (fun v : A × (ℕ × M) => underHeader (cellCommand v.2.1)) :=
      effective_underHeader (effective_cell (Computable.fst.comp Computable.snd))
    have options := Computable.option_casesOn (Computable.snd (α:=X) (β:=Option (ℕ × M)))
      (Computable.const (file ltr (cellCommand 0))) (hc.join hd).to₂
    exact options.of_eq (by rintro ⟨x,_ | ⟨a,m⟩⟩ <;> rfl)
  · exact Computable.list_cons.comp (Computable.const none)
      ((Primrec.list_map Primrec.id (Primrec.option_some.comp Primrec.snd).to₂).to_comp.comp he)

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRequestBody
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A recursion step on the literal interchange request -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom NearSquareRoot.InterchangeFrame

variable {I X J : Type} {b n : ℕ} [NeZero b]

omit [NeZero b] in
theorem widthView_swap (P G B : Dims.Tape) {u v : ℕ} (eq : u = v)
    (z : SpanKey P G B (Block b u)) :
    (widthView P G B eq).cast (swapper _ _ _ z) = swapper _ _ _ ((widthView P G B eq).cast z) := by
  subst v
  rfl

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMExpose
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Leading and trailing endpoint requests for the parameter-uniform frame prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMExpose

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeFrame

variable (i : Input)

theorem header_tree :
    (leadRequest i).header = send (InterchangeROMFrame.split (template i)).1 ∧
    (tailRequest i).header = send (InterchangeROMFrame.split (template i)).2.1 ∧
    centerHeader i = (InterchangeROMFrame.split (template i)).2.2 := by
  rw [template, InterchangeROMFrame.split_header]
  simp [centerHeader,leadRequest,tailRequest,Request.header,InterchangeROMAddress.header,f,rem,pre,field]

private theorem transfer {X Y : Type} {s : Series X} {d : Series Y}
    (e : Adopt s d) (v : X → Tree) : stripe d (v ∘ e.cast.symm) = stripe s v :=
  (e.back.packet v).symm

theorem lead_payload : (leadRequest i).payload = i.req.payload :=
  (transfer (leadView i) (initial i)).trans ((home i).packet i.req.contents).symm

private theorem axis_reply {X : Type} {b j : ℕ} {P G B : Tape} {s : Series X}
    (e : Adopt s (stock b P G B j)) (changeKey : X → X)
    (holds : ∀ k, e.cast (changeKey k) = swapper _ _ _ (e.cast k)) (v : X → Tree) :
    stripe (stock b P G B j) ((v ∘ e.cast.symm) ∘ swapper _ _ _) = stripe s (v ∘ changeKey) := by
  rw [e.packet]
  apply congrArg (stripe s)
  funext k
  simp only [Function.comp_apply, ← holds, Equiv.symm_apply_apply]

theorem lead_reply : (Request.job i.b).reply (leadRequest i) =
    stripe (mesh i) (initial i ∘ leadMap i) :=
  axis_reply (leadView i) _ (leading_cast (ord i) i.b 1 (f i) (rem i) _ _ _) (initial i)

theorem tail_payload : (tailRequest i).payload = (Request.job i.b).reply (leadRequest i) :=
  (transfer (tailView i) (initial i ∘ leadMap i)).trans (lead_reply i).symm

theorem tail_reply : (Request.job i.b).reply (tailRequest i) = centerPayload i :=
  (axis_reply (tailView i) _ (trailing_cast (ord i) i.b 1 (f i) (rem i) _ _ _) (initial i ∘ leadMap i)).trans
    (transfer (centerView i) (initial i ∘ leadMap i ∘ tailMap i)).symm

theorem center_reply :
    stripe (centerRows i) (centerValues i ∘ swapper _ _ _) = (Request.job i.b).reply i.req := by
  change stripe _ _ = stripe _ _
  rw [(centerView i).packet,(home i).packet]
  apply congrArg (stripe _)
  funext k
  apply congrArg i.req.contents
  change (home i).cast (leadMap i (tailMap i ((centerView i).cast.symm
    (swapper _ _ _ ((centerView i).cast k))))) = swapper _ _ _ ((home i).cast k)
  rw [← center_cast (ord i) i.b 1 (f i) (rem i) _ _ _ k, Equiv.symm_apply_apply]
  have all := parent_cast (ord i) i.b 1 (f i) (rem i) i.req.before i.req.between i.req.after_ k
  let canon := Request.widthView (b:=i.b) i.req.before i.req.between i.req.after_ (width_split i).symm
  exact (congrArg canon.cast all).trans (Request.widthView_swap _ _ _ _ _)

theorem request_reply_count {b : ℕ} (r : Request b) : ((Request.job b).reply r).count = r.payload.count := by
  let sw : Equiv.Perm (SpanKey r.before r.between r.after_ (Block b r.width)) :=
    ⟨swapper _ _ _,swapper _ _ _,fun _ => rfl,fun _ => rfl⟩
  exact Controlled.stripe_count_perm r.rows sw r.contents

theorem data_counts :
    (leadRequest i).payload.count = i.req.payload.count ∧
    ((Request.job i.b).reply (leadRequest i)).count = i.req.payload.count ∧
    (tailRequest i).payload.count = i.req.payload.count ∧
    ((Request.job i.b).reply (tailRequest i)).count = i.req.payload.count ∧
    (centerPayload i).count = i.req.payload.count ∧
    (stripe (centerRows i) (centerValues i ∘ swapper _ _ _)).count = i.req.payload.count := by
  have a := congrArg Tree.count (lead_payload i)
  have b := (request_reply_count (leadRequest i)).trans a
  have c := (congrArg Tree.count (tail_payload i)).trans b
  have d := (request_reply_count (tailRequest i)).trans c
  have e := (congrArg Tree.count (tail_reply i).symm).trans d
  exact ⟨a,b,c,d,e,(congrArg Tree.count (center_reply i)).trans (request_reply_count i.req)⟩

private theorem shape_le_room (s : Tape) (valid : solid s) : size (shape s) ≤ 4 * room s := by
  induction s with
  | nil => decide
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := (solid_cons a t).mp valid
    rw [shape_cons, size_cons, size_tally, tally_length, room_cons]
    cases t with
    | nil => simp; omega
    | cons d t =>
      have hd := (solid_cons d t).mp ht
      have big : 2 ≤ room (d::t) := hd.1.trans (Nat.le_mul_of_pos_right d (wide _ hd.2))
      have p := Nat.mul_le_mul_left a big
      have q := Nat.mul_le_mul_right (room (d::t)) ha
      have e := ih ht
      nlinarith

/-- A uniform header-size bound, including when the template radix varies.
Each nontrivial spectator range contributes fewer unary header nodes than
four times the size of its cartesian range. -/
theorem uniform_header_count {b : ℕ} (a : Request b) (hb : 2 ≤ b) (ok : a.Admissible) :
    a.header.count ≤ 18 * a.rows.count := by
  have sp : solid a.before := fun d h => (ok _ (by simp [h])).1
  have sg : solid a.between := fun d h => (ok _ (by simp [h])).1
  have sb : solid a.after_ := fun d h => (ok _ (by simp [h])).1
  let blocks := [room a.before, b ^ a.width, room a.between, b ^ a.width, room a.after_]
  have cells : a.rows.count = blocks.prod := by
    have line_room : room (field b a.width) = b ^ a.width :=
      (space (field b a.width)).symm.trans (lineSize b a.width)
    change ((layout a.before).cart ((line b a.width).cart
      ((layout a.between).cart ((line b a.width).cart (layout a.after_))))).count = _
    simp only [blocks,Series.count_cart,space,line_room,List.prod_cons,List.prod_nil,mul_one]
  have pos : 0 < blocks.prod := by
    have p := wide _ sp
    have g := wide _ sg
    have s := wide _ sb
    dsimp [blocks]
    positivity
  have part (x : ℕ) (mem : x ∈ blocks) : x ≤ a.rows.count := by
    rw [cells]
    exact Nat.le_of_dvd pos (List.dvd_prod mem)
  have p := (shape_le_room _ sp).trans (Nat.mul_le_mul_left 4 (part _ (by simp [blocks])))
  have g := (shape_le_room _ sg).trans (Nat.mul_le_mul_left 4 (part _ (by simp [blocks])))
  have s := (shape_le_room _ sb).trans (Nat.mul_le_mul_left 4 (part _ (by simp [blocks])))
  have w : a.width ≤ a.rows.count := (Nat.lt_two_pow_self (n:=a.width)).le.trans
    ((Nat.pow_le_pow_left hb _).trans (part _ (by simp [blocks])))
  have p0 : 0 < a.rows.count := cells ▸ pos
  change size (_,_,_,_) ≤ _
  simp only [size_prod,size_tally,tally_length]
  omega

theorem header_budget : ∃ e C : ℕ, ∀ i : Input,
    size (descriptor (leadRequest i)) + size (descriptor (tailRequest i)) + size (centerHeader i) ≤
      C * (size (template i) + 1) ^ e := by
  let x (i : Input) := size (template i)
  have radixBound : Dom x (fun i => size (tally i.b)) := by
    apply (Dom.base x).mono
    intro i
    dsimp only [x, template, size_prod]
    omega
  have splitBound : Dom x (fun i => size (InterchangeROMFrame.split (template i))) :=
    InterchangeROMFrame.split_poly.length.map template
  apply ((radixBound.add radixBound).add splitBound).mono
  intro i
  obtain ⟨h1,h2,h3⟩ := header_tree i
  have a := congrArg Tree.count h1
  have b := congrArg Tree.count h2
  let z := InterchangeROMFrame.split (template i)
  change (leadRequest i).header.count = size z.1 at a
  change (tailRequest i).header.count = size z.2.1 at b
  change centerHeader i = z.2.2 at h3
  change size (tally i.b) + (leadRequest i).header.count + 1 +
    (size (tally i.b) + (tailRequest i).header.count + 1) + size (centerHeader i) ≤
    size (tally i.b) + size (tally i.b) + (size z.1 + (size z.2.1 + size z.2.2 + 1) + 1)
  rw [a,b,h3]
  omega

end InterchangeROMExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRecursion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing a selected recursive interchange controller

The open contract refers to the literal recursive parent. Its call clock sums
each occurrence in the child ledger once. A small child may retain a whole
parent row, while a full-volume child retains only its logarithmic header.
The fixed-point theorem certifies the very command whose code is generated.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRecursion

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.Space NearSquareRoot.InterchangeSpace NearSquareRoot.InterchangeROMFrame

variable {I X : Type}

/-- An externally supplied fare can include other polynomial factors. The
same fixed tied command has a single volume coefficient on both its stacks. -/
theorem resolve_controller {job : Job X} {small full : X → List X} {V : X → ℕ}
    {C H : ℕ} (b n : ℕ) (prelude_ stage : Cmd)
    (step : Sharp (node prelude_ stage b n) (fun _ => node prelude_ stage b n) job small full V C H job.issue job.reply)
    (height : X → ℕ) (fare : X → ℝ) (ε : ℝ) (hε : 0 < ε)
    (power : ∀ x, 2^height x ≤ V x) (localCost : ∀ x, (V x : ℝ) ≤ fare x)
    (slack : ∀ x, ((small x ++ full x).map fare).sum + ε*fare x ≤ fare x)
    (order : ∀ x y, y ∈ small x ++ full x → height y < height x)
    (shrink : ∀ x y, y ∈ small x → 3*V y ≤ 2*V x)
    (contract : ∀ x y, y ∈ full x → V y ≤ V x) :
    Certified (controller prelude_ stage b n) (fun x => ⌈fare x⌉₊) V job.issue job.reply := by
  have pos (x : X) : 1 ≤ V x := (Nat.pow_pos (by decide : 0 < 2)).trans_le (power x)
  have one (x : X) : (1:ℝ) ≤ fare x := (by exact_mod_cast pos x : (1:ℝ) ≤ V x).trans (localCost x)
  have nonneg x := zero_le_one.trans (one x)
  have scaled (x : X) : ((C*V x : ℕ):ℝ)+1 ≤ ((C:ℝ)+1)*fare x := by
    rw [Nat.cast_mul,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (localCost x) (Nat.cast_nonneg _)) (one x)
  obtain ⟨D,clock⟩ := exists_floor_clock (fun x => C*V x) (fun x => small x ++ full x)
    fare nonneg ((C:ℝ)+1) ε hε scaled slack
  let time (x : X) := ⌊(D:ℝ)*fare x⌋₊
  let space (x : X) := interchangeSpacePotential C H (height x) (V x)
  have tied := resolve_tie_exact (node prelude_ stage b n) job.issue job.reply time space space height
    (fun x => small x ++ full x) order (fun x env ih deck base hc => ?_)
  · let K := max (D+1) (3*C+4*H)
    refine ⟨K,fun x env deck base hc => ?_⟩
    have tm : time x + 1 ≤ (D+1)*(⌈fare x⌉₊+1) := by
      have bound := floor_clock_le_mul_ceil D (nonneg x)
      simp only [time,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega
    have sp : space x ≤ K*(V x+1) := (interchange_space_potential_linear C H _ _ (power x)).trans
      (Nat.mul_le_mul (le_max_right ..) (Nat.le_succ _))
    exact (tied x env deck base hc).mono (tm.trans (Nat.mul_le_mul_right _ (le_max_left ..)))
      (Nat.add_le_add_left sp _) sp
  · have body := step x env time space space ih deck base hc
    have budget := clock x
    have peak := mixed_space_bound C H height order shrink contract x
    exact body.mono (by dsimp only [time]; omega) (Nat.add_le_add_left peak _) peak

/-- Specialize the selected controller to the manuscript's width fare by
using its actual two ledgers, including repeated calls. -/
theorem resolve_controller_width {job : Job X} {small full : X → List X} {V : X → ℕ}
    {C H : ℕ} (b n : ℕ) (prelude_ stage : Cmd)
    (step : Sharp (node prelude_ stage b n) (fun _ => node prelude_ stage b n) job small full V C H job.issue job.reply)
    (width : X → ℕ) (m : ℕ) (α θ : ℝ) (hm : 1 < m) (hα : 0 ≤ α) (hc : θ < (m:ℝ)^α)
    (wpos : ∀ x, 0 < width x) (power : ∀ x, 2^width x ≤ V x)
    (child : ∀ x y, y ∈ small x ++ full x → width y*m ≤ width x)
    (mass : ∀ x, ((small x ++ full x).map (fun y => (V y:ℝ))).sum ≤ θ*V x)
    (shrink : ∀ x y, y ∈ small x → 3*V y ≤ 2*V x)
    (contract : ∀ x y, y ∈ full x → V y ≤ V x) :
    Certified (controller prelude_ stage b n) (fun x => ⌈(V x:ℝ)*(width x:ℝ)^α⌉₊) V job.issue job.reply := by
  obtain ⟨ε,pos,slack⟩ := interchange_fare_slack width V (fun x => small x ++ full x) m α θ hm hα hc child mass
  exact resolve_controller b n prelude_ stage step width _ ε pos power
    (fun x => le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow (by exact_mod_cast wpos x) hα))
    slack (fun x y hy => (by simpa using Nat.mul_lt_mul_of_pos_left hm (wpos y) :
      width y < width y * m).trans_le (child x y hy)) shrink contract

end InterchangeROMRecursion

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRecursionOpen
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unscaled stage clocks for a fixed recursive parent -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRecursion
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.InterchangeSpace NearSquareRoot.Space NearSquareRoot.InterchangeROMFrame

variable {X : Type} {job : Job X} {parent cmd : Cmd} {sm fu : List X}
    {input output : Tree} {work park returns : ℕ}

theorem At.mono (h : At parent cmd job sm fu input output work park returns) {w reserve d : ℕ}
    (hw : work ≤ w) (hp : park ≤ reserve) (hd : returns ≤ d) :
    At parent cmd job sm fu input output w reserve d := by
  intro env t a r call deck base live
  exact (h env t a r call deck base live).mono (Nat.add_le_add_right hw _)
    (Nat.add_le_add_left (max_le_max (Nat.add_le_add_right hw _) (Nat.add_le_add_right hp _)) _)
    (max_le_max (Nat.add_le_add_right hw _) (Nat.add_le_add_right hd _))

/-- Forgetting a subtype witness preserves the concrete command, both exact
call lists, each occurrence's time, and each class's peak. -/
theorem At.restrict_calls (run : At parent cmd job sm fu input output work park returns)
    (valid : X → Prop) (s f : List (Subtype valid))
    (hs : s.map Subtype.val = sm) (hf : f.map Subtype.val = fu) :
    At parent cmd (⟨fun z : Subtype valid => job.issue z.val, fun z => job.reply z.val⟩ : Job _)
      s f input output work park returns := by
  classical
  intro env time data depth children deck base hcap
  let extend (g : Subtype valid → ℕ) (x : X) := if hx : valid x then g ⟨x,hx⟩ else 0
  have value (g : Subtype valid → ℕ) (z : Subtype valid) : extend g z.val = g z := by
    simp [extend,z.property]
  have peak (g : Subtype valid → ℕ) (zs : List (Subtype valid)) :
      childPeak (extend g) (zs.map Subtype.val) = childPeak g zs := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      change max (extend g z.val) (childPeak (extend g) (zs.map Subtype.val)) = _
      rw [value,ih]
      rfl
  have erase : (s ++ f).map Subtype.val = sm ++ fu := by
    rw [List.map_append,hs,hf]
  have child (y : X) (hy : y ∈ sm ++ fu) (d : Deck) (b : ℕ) (hd : DeckCap b d) :
      BoundedFits (parent::env) parent (pile 0 (job.issue y) d) (pile 0 (job.reply y) d)
        (extend time y) (b+extend data y) (extend depth y) := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (erase.symm ▸ hy)
    simpa only [value] using children z hz d b hd
  have total : ((sm ++ fu).map (extend time)).sum = ((s ++ f).map time).sum := by
    rw [← erase, List.map_map]
    simp only [Function.comp_def,value]
  have actual := run env (extend time) (extend data) (extend depth) child deck base hcap
  rw [total,← hs,← hf] at actual
  simpa only [peak] using actual


/-- Attach the actual prelude_ before a selected stage, prior to the eventual
choice of thickness degree. The full-volume park and pending returns are
preserved because the front end has already returned before any child call. -/
theorem At.node {prelude_ stage : Cmd} {b n : ℕ} {sel : Bool} {middle : Tree} {t : ℕ}
    (selected : At (node prelude_ stage b n) (bif sel then stage else .pass) job sm fu middle output work park returns)
    (front : ∀ env d, Fits (node prelude_ stage b n::env) prelude_
      (pile 0 (.fork (literal b n) input) d) (pile 0 (.fork (.atom sel) middle) d) t) :
    At (node prelude_ stage b n) (node prelude_ stage b n) job sm fu input output
      (5*(literal b n).count + t + input.count + middle.count + work + 20) park returns := by
  intro env time data depth invoke d base hd
  apply (node_run b n prelude_ stage _ d base hd input middle output sel _ _ _ _ (front env d)
    (selected env time data depth invoke d base hd)).mono <;> omega

end InterchangeROMRecursion

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRecursionThick
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing the literal native controller on its thick requests

First take the local polynomial bound of the selected body on all valid
requests. Its degree then selects a subtype preserved by both child lists.
Retyping those lists changes none of the physical code or recursion charges.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRecursion
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  NearSquareRoot.Space NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeSpace NearSquareRoot.InterchangeROMFrame

open _root_.OAI.Computability.NearSquareRoot.InterchangeAddress.Request (thick_mass)
open _root_.OAI.Computability.NearSquareRoot.InterchangeAddress.Request (sum_volume)

/-- The actual open body acts uniformly before the thickness restriction.
The two copied ledgers retain their order, multiplicity and actual volume.
The resulting constant scales the specified controller interpreted on arbitrary
outer environments, including the initial tie transition. -/
theorem close_native {b n m : ℕ} (hb : 2 ≤ b) (hm : 1 < m) (hmn : m ≤ n)
    (prelude_ stage : Cmd) {α θ : ℝ} (hα : 0 ≤ α) (hc : θ < (m:ℝ)^α)
    (valid : Request b → Prop) (ok : ∀ a, valid a → Admissible a) (positive : ∀ a, valid a → 0 < a.width)
    (k C H : ℕ) (small full : Subtype valid → List (Request b))
    (account : ∀ a, stepAccount valid n θ a.val (small a ++ full a))
    (shrink : ∀ a y, y ∈ small a → 3*y.rows.count ≤ 2*a.val.rows.count)
    (body : ∀ a, let cmd := node prelude_ stage b n
      let reserve := H*(Nat.log 2 a.val.recordVolume+1)
      At cmd cmd (job b) (small a) (full a) ((job b).issue a.val) ((job b).reply a.val)
        (C*(localMass a.val k+1)) reserve reserve) :
    Certified (controller prelude_ stage b n)
      (fun x : ThickRequest valid k => ⌈(x.val.recordVolume:ℝ)*(x.val.width:ℝ)^α⌉₊)
      (fun x => x.val.recordVolume) (fun x => (job b).issue x.val) (fun x => (job b).reply x.val) := by
  let X := ThickRequest valid k
  let a (i : X) : Subtype valid := ⟨i.val,i.property.1⟩
  let keep (y : Request b) := valid y ∧ Thick k y
  have closed (i : X) (y : Request b) (hy : y ∈ small (a i) ++ full (a i)) : keep y :=
    let good := (account (a i)).1 y hy
    ⟨good.1,thick_child i.property.2 good.2.2.1 good.2.2.2⟩
  let s (i : X) := (small (a i)).attachWith keep (fun y hy => closed i y (List.mem_append_left _ hy))
  let f (i : X) := (full (a i)).attachWith keep (fun y hy => closed i y (List.mem_append_right _ hy))
  have hs (i : X) : (s i).map Subtype.val = small (a i) := by simp [s]
  have hf (i : X) : (f i).map Subtype.val = full (a i) := by simp [f]
  have both (i : X) : (s i ++ f i).map Subtype.val = small (a i) ++ full (a i) := by rw [List.map_append,hs,hf]
  let V (i : X) := i.val.recordVolume
  let height (i : X) := i.val.width
  have power (i : X) : 2^height i ≤ V i := calc
    _ ≤ 2^i.val.digits := Nat.pow_le_pow_right (by decide) (by dsimp [height,digits]; omega)
    _ ≤ i.val.rows.count := pow_digits_le _ hb (ok i.val i.property.1)
    _ ≤ _ := rows_le_recordVolume _
  let A := (2*b+9)^k+1
  have sharp : Sharp (node prelude_ stage b n) (fun _ => node prelude_ stage b n) (thickJob valid k)
      s f V (C*(A+1)) H (thickJob valid k).issue (thickJob valid k).reply := by
    intro i
    have raw := (body (a i)).restrict_calls keep (s i) (f i) (hs i) (hf i)
    have hr := thick_mass (fun i : X => i.val) hb k (fun i => ok _ i.property.1) (fun i => i.property.2) i
    rw [← cast_massNat] at hr
    have mass : localMass i.val k ≤ A*V i := by exact_mod_cast hr
    have vp : 1 ≤ V i := (Nat.pow_pos (by decide)).trans_le (power i)
    have scaled : C*(localMass i.val k+1) ≤ C*(A+1)*V i := by
      rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
      exact Nat.mul_le_mul_left _ (by omega)
    exact raw.mono scaled le_rfl le_rfl
  have law (i : X) : stepAccount valid n θ i.val ((s i ++ f i).map Subtype.val) := both i ▸ account (a i)
  have child (x y : X) (hy : y ∈ s x ++ f x) := (law x).1 y.val (List.mem_map_of_mem hy)
  apply resolve_controller_width b n prelude_ stage sharp height m α θ hm hα hc
    (fun i => positive i.val i.property.1) power
  · intro x y hy
    change y.val.width * m ≤ x.val.width
    rw [(child x y hy).2.1]
    exact (Nat.mul_le_mul_left _ hmn).trans (lanes_mul_le _ _)
  · intro i
    simpa only [List.map_map,Function.comp_def] using sum_volume valid (law i)
  · intro x y hy
    have eq := (child x y (List.mem_append_left _ hy)).2.2.1
    have mem := List.mem_map_of_mem (f:=Subtype.val) hy
    rw [hs] at mem
    have counts := shrink (a x) y.val mem
    simpa only [V,recordVolume,eq,← Nat.mul_assoc] using
      Nat.mul_le_mul_right (x.val.recordWidth+1) counts
  · intro x y hy
    have facts := (child x y (List.mem_append_right _ hy)).2.2
    dsimp only [V,recordVolume]
    rw [facts.1]
    exact Nat.mul_le_mul_right _ facts.2

end InterchangeROMRecursion

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating linear bank tables over a variable finite residue ring

The generator takes a modulus, an input arity and a matrix of natural numbers.
The resulting list of pairs is primitive recursive in all three arguments.
Physical letters are P192 tally trees; their entire truth table is generated from
the numerical matrix. Rectangular matrices and arity zero are included.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code

variable {X : Type*} [Primcodable X]

theorem primrec_words {A : Type*} [Primcodable A] : Primrec₂ (@words A) := by
  let step (a : List A) (v : ℕ × List (List A)) :=
    a.flatMap fun k => v.2.map (k :: ·)
  have hs : Primrec₂ step := by
    change Primrec fun v : List A × (ℕ × List (List A)) => step v.1 v.2
    apply Primrec.list_flatMap Primrec.fst
    change Primrec fun v : (List A × (ℕ × List (List A))) × A => v.1.2.2.map (v.2 :: ·)
    apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  refine (Primrec.nat_rec (Primrec.const ([[]] : List (List A))) hs).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun v => step a (n,v)) ih

theorem primrec_dot {c w : X → List ℕ} {n : X → ℕ}
    (hc : Primrec c) (hw : Primrec w) (hn : Primrec n) :
    Primrec fun x => dot (c x) (w x) (n x) := by
  let step (x : X) (v : ℕ × ℕ) := v.2 + (c x).getD v.1 0 * (w x).getD v.1 0
  have hs : Primrec₂ step := by
    change Primrec fun v : X × (ℕ × ℕ) => step v.1 v.2
    exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) <| Primrec.nat_mul.comp
      ((Primrec.list_getD 0).comp (hc.comp .fst) (Primrec.fst.comp Primrec.snd))
      ((Primrec.list_getD 0).comp (hw.comp .fst) (Primrec.fst.comp Primrec.snd))
  have he (x : X) (i : ℕ) : i.rec 0 (fun i s => step x (i,s)) = dot (c x) (w x) i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (fun s => step x (i,s)) ih
  exact ((Primrec.nat_rec (Primrec.const 0) hs).comp Primrec.id hn).of_eq fun x => he x (n x)

theorem primrec_matrixRows {p n : X → ℕ} {matrix : X → List (List ℕ)}
    (hp : Primrec p) (hn : Primrec n) (hm : Primrec matrix) :
    Primrec (fun x => matrixRows (p x) (n x) (matrix x)) := by
  apply Primrec.list_map (primrec_words.comp (Primrec.list_range.comp hp) hn)
  change Primrec fun v : X × List ℕ => (v.2,(matrix v.1).map fun c => dot c v.2 (n v.1) % p v.1)
  apply Primrec.snd.pair
  apply Primrec.list_map (hm.comp Primrec.fst)
  change Primrec fun v : (X × List ℕ) × List ℕ => dot v.2 v.1.2 (n v.1.1) % p v.1.1
  exact Primrec.nat_mod.comp (primrec_dot Primrec.snd (Primrec.snd.comp Primrec.fst)
    (hn.comp (Primrec.fst.comp Primrec.fst))) (hp.comp (Primrec.fst.comp Primrec.fst))

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontBound
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform clock for the native interchange prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMFrame
  NearSquareRoot.InterchangeROMRecursion

namespace Input

theorem result_eq (i : Input) : i.result = .fork (.atom (decide i.stage)) i.middle := by
  by_cases h : i.stage <;> simp [result,middle,h]

end Input

theorem payload_bound {b p : ℕ} [NeZero p] (q : Request b) (good : Request.Packed (b:=b) (@digit p) q)
    (rows : 0 < q.rows.count) : q.payload.count + 1 ≤ (2*p+7)*q.recordVolume := by
  have symbol (v : ZMod p) : (digit v).count ≤ 2*p+1 := by
    change size (tally v.val) ≤ _
    rw [size_tally,tally_length]
    have := v.val_lt
    omega
  have cell (x) : (q.contents x).count ≤ q.recordWidth*(2*p+2)+1 := by
    obtain ⟨v,e⟩ := good.2.2 x
    rw [e]
    simpa only [Series.count_natural,Nat.add_assoc] using
      stripe_size (Series.natural q.recordWidth) (digit ∘ v) (2*p+1) (fun y => symbol _)
  have size := stripe_size q.rows q.contents _ cell
  change (stripe q.rows q.contents).count + 1 ≤ _
  unfold Request.recordVolume
  nlinarith

theorem rate_bound (F : Core) (p : ℕ) [NeZero p] (i : Input) (good : Request.Packed (@digit p) i.req) :
    5*(literal i.b i.n).count + F.clock*(Input.scale.work F.degree i+1) +
      ((Request.job i.b).issue i.req).count + i.middle.count + 20 ≤
        rate F p i.b i.n * localMass i.req (F.degree+1) := by
  let q := i.req
  let M := localMass q (F.degree+1)
  let A := (i.b^i.n+1)^F.degree
  let S := (literal i.b i.n).count
  let B := (S+2)^F.degree
  let T := 2*p+7
  have hs : S = 2*i.b+2*i.n+3 := by
    change size (tally i.b,tally i.n) = _
    simp only [size_prod,size_tally,tally_length]
    omega
  have rows : 0 < q.rows.count := (Nat.pow_pos (by decide : 0 < 2)).trans_le
    (Request.pow_digits_le i.req i.radix i.valid)
  have H0 : 1 ≤ (q.header.count+1)^F.degree := Nat.one_le_pow _ _ (by omega)
  have H1 : q.header.count+1 ≤ (q.header.count+1)^(F.degree+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < q.header.count+1 by omega)
      (show 1 ≤ F.degree+1 by omega)
  have big : q.header.count+1 ≤ M := H1.trans ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ rows))
  have pos : 1 ≤ M := by omega
  have vol : q.recordVolume ≤ M := Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)
  have payload : q.payload.count+1 ≤ T*M := (payload_bound q good rows).trans (Nat.mul_le_mul_left T vol)
  have descriptor : size i.template + 1 ≤ (S+2)*(q.header.count+1) := by
    change S + q.header.count + 1 + 1 ≤ _
    nlinarith
  have power : (size i.template+1)^F.degree ≤ B*M := by
    apply (Nat.pow_le_pow_left descriptor _).trans
    rw [Nat.mul_pow]
    apply Nat.mul_le_mul_left
    exact ((Nat.pow_le_pow_right (by omega : 0 < q.header.count+1) (by omega : F.degree ≤ F.degree+1)).trans
      ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ rows)))
  have weight : Input.scale.work F.degree i ≤ (A*T+B)*M := by
    change A*(q.payload.count+1)+(size i.template+1)^F.degree ≤ _
    rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ payload) power
  have time : F.clock*(Input.scale.work F.degree i+1) ≤ (F.clock*(A*T+B+1))*M := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have issue : ((Request.job i.b).issue q).count ≤ (T+1)*M := by
    change q.header.count+q.payload.count+1 ≤ _
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have out := F.size_bound i
  rw [Input.result_eq] at out
  change 1+i.middle.count+1 ≤ S + ((Request.job i.b).issue q).count + 1 +
      F.clock*(Input.scale.work F.degree i+1) at out
  change _ ≤ 16*(2*i.b+2*i.n+3+T+F.clock*(A*T+(2*i.b+2*i.n+3+2)^F.degree+1)+10)*M
  rw [← hs]
  change 5*S+_+_+i.middle.count+20 ≤ 16*(S+T+F.clock*(A*T+B+1)+10)*M
  have spec := Nat.mul_le_mul_left S pos
  nlinarith

end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The exact prelude_ contribution in the recursive request ledger -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMFrame
  NearSquareRoot.InterchangeROMRecursion

/-- Attach the single mixed-radix front end to either the center program or
the completed leaf. The active ledger, full-child parking and outstanding
return depth pass through this wrapper exactly. -/
theorem Core.node (F : Core) (p : ℕ) [NeZero p] (i : Input) (stage : Cmd)
    (sm fu : List (Request i.b)) (good : Request.Packed (@digit p) i.req)
    (work park returns : ℕ)
    (chosen : At (InterchangeROMFrame.node F.cmd stage i.b i.n)
      (bif decide i.stage then stage else .pass) (Request.job i.b) sm fu i.middle
      ((Request.job i.b).reply i.req) work park returns) :
    At (InterchangeROMFrame.node F.cmd stage i.b i.n) (InterchangeROMFrame.node F.cmd stage i.b i.n)
      (Request.job i.b) sm fu ((Request.job i.b).issue i.req) ((Request.job i.b).reply i.req)
      (rate F p i.b i.n * localMass i.req (F.degree+1) + work) park returns := by
  have h := chosen.node (t:=F.clock*(Input.scale.work F.degree i+1)) (fun env deck => by
    have op := F.run i (InterchangeROMFrame.node F.cmd stage i.b i.n::env) deck
    simpa only [Input.result_eq,Input.query] using op)
  apply h.mono _ le_rfl le_rfl
  calc
    _ = (5*(literal i.b i.n).count + F.clock*(Input.scale.work F.degree i+1) +
      ((Request.job i.b).issue i.req).count + i.middle.count + 20) + work := by ring
    _ ≤ _ := Nat.add_le_add_right (rate_bound F p i good) work

end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTemplateData
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite ROM for a recursive interchange node

The header stores the ground characteristic, native radix, number of main
coordinates, reserve dimension, label and rectangle counts, rank, and maximum
incidence. The remaining tables hold both incidence masks, all native chart
words, the two minor selections, its inverse, and the ground-field repair.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template

open InterchangeROMRepair

namespace Data

theorem valid_contraction {j t : ℕ} {x : Data} (h : Valid j t x) :
    ((x.calls * BatchRows.groups x.b x.width : ℕ) : ℝ) / x.b + (2*x.a : ℕ) <
      (x.m : ℝ)^Generator.targetExponent j := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    (TemplateCost.accept_iff _ _ _ _ _ _ h.1.2.2.1.pos).mp h.2.2.2.2.2

end Data
end Interchange.Template

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableSpelling
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective spellings of literal bank tables

Control generation uses the P192 four-letter alphabet. These formulas give the
actual spelling of each generated tree, including the terminator of every nested
forest. The emitted ROM can therefore consume numerical lists directly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code

private theorem spelling_numeral_succ (n : ℕ) :
    spelling (numeral (n+1)) = 2 :: 0 :: spelling (numeral n) := by
  rw [numeral,tally_succ,send_cons,spelling_fork]
  rfl

theorem primrec_spelling_numeral : Primrec (fun a => spelling (numeral a)) := by
  let step (_ : Unit) (v : ℕ × List ℕ) := 2 :: 0 :: v.2
  have hs : Primrec₂ step :=
    (Primrec.list_cons.comp (Primrec.const 2) <| Primrec.list_cons.comp
      (Primrec.const 0) (Primrec.snd.comp Primrec.snd)).to₂
  have he (i : ℕ) : i.rec [0] (fun i s => step () (i,s)) = spelling (numeral i) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (congrArg (fun s => 2::0::s) ih).trans (spelling_numeral_succ i).symm
  exact ((Primrec.nat_rec (Primrec.const [0]) hs).comp (Primrec.const ()) Primrec.id).of_eq he

theorem primrec_spelling_numeralWord : Primrec (fun w => spelling (numeralWord w)) := by
  let step (_ : List ℕ) (v : ℕ × List ℕ) := 2 :: spelling (numeral v.1) ++ v.2
  have hs : Primrec₂ step :=
    (Primrec.list_cons.comp (Primrec.const 2) <| Primrec.list_append.comp
      (primrec_spelling_numeral.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  apply (Primrec.list_foldr Primrec.id (Primrec.const [0]) hs).of_eq
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    simpa only [id_eq,List.foldr_cons,step,numeralWord,Task.forest_cons,spelling_fork] using
      congrArg (fun s => 2 :: spelling (numeral a) ++ s) ih

variable {X : Type*} [Primcodable X]

theorem primrec_spelled_matrixTable {p n : X → ℕ} {matrix : X → List (List ℕ)}
    (hp : Primrec p) (hn : Primrec n) (hm : Primrec matrix) :
    Primrec (fun x => spelledTable (matrixTable (p x) (n x) (matrix x))) := by
  simp only [spelledTable,matrixTable,List.map_map,Function.comp_def]
  apply Primrec.list_map (primrec_matrixRows hp hn hm)
  exact ((primrec_spelling_numeralWord.comp (Primrec.fst.comp Primrec.snd)).pair
    (primrec_spelling_numeralWord.comp (Primrec.snd.comp Primrec.snd))).to₂

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A literal interchange stage program on packed physical rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space

variable {T M : Type}

theorem program_within {R : ℕ} (hR : 3 ≤ R) (table : T → Cmd) (moveRow : M → Cmd)
    (ht : ∀ t, Within R (table t)) (hm : ∀ m, Within R (moveRow m)) (ops : List (Instruction T M)) :
    Within R (program table moveRow ops) := by
  induction ops with
  | nil => trivial
  | cons op ops ih =>
    refine ⟨?_,ih⟩
    cases op with
    | inl t => exact underHeader_within hR (ht t)
    | inr legs => exact route_within hR moveRow hm legs

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMProgramEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quoting complete physical interchange stage programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM

open IntegerMultiplication IntegerMultiplication.Code GeneratorSyntax

variable {X T M : Type} [Primcodable X] [Primcodable T] [Primcodable M]

private theorem precomp {Y Z : Type} [Primcodable Y] [Primcodable Z] (c : Y → Cmd) (f : Z → Y)
    (hc : Effective ltr c) (hf : Computable f) : Effective ltr (fun x => c (f x)) :=
  Computable.comp (f:=fun y => file ltr (c y)) (g:=f) hc hf

set_option maxHeartbeats 350000 in
theorem effective_instruction {table : X → T → Cmd} {moveRow : X → M → Cmd}
    (ht : Effective ltr (fun z : X × T => table z.1 z.2))
    (hm : Effective ltr (fun z : X × M => moveRow z.1 z.2)) :
    Effective ltr (fun z : X × Instruction T M => instruction (table z.1) (moveRow z.1) z.2) := by
  let A := X × Instruction T M
  have atTable : Effective ltr (fun z : A × T => underHeader (table z.1.1 z.2)) :=
    effective_underHeader (precomp (fun u : X × T => table u.1 u.2) (fun z : A × T => (z.1.1,z.2)) ht
      ((Computable.fst.comp Computable.fst).pair Computable.snd))
  have atMove : Effective ltr (fun z : (A × List (ℕ × M)) × M => moveRow z.1.1.1 z.2) :=
    precomp (fun u : X × M => moveRow u.1 u.2) (fun z : (A × List (ℕ × M)) × M => (z.1.1.1,z.2)) hm
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
  have atRoute : Effective ltr (fun z : A × List (ℕ × M) => routeCommand (moveRow z.1.1) z.2) :=
    effective_route (entries:=fun z : A × List (ℕ × M) => z.2) (op:=fun z m => moveRow z.1.1 m)
      Computable.snd atMove
  have choice := Computable.sumCasesOn
    (g:=fun z : A => fun t : T => file ltr (underHeader (table z.1 t)))
    (h:=fun z : A => fun legs : List (ℕ × M) => file ltr (routeCommand (moveRow z.1) legs))
    (Computable.snd (α:=X) (β:=Instruction T M))
    atTable.to₂ atRoute.to₂
  unfold Effective
  apply choice.of_eq
  rintro ⟨x,_|_⟩ <;> rfl

/-- A total numeric template generator gives the full P192 command file. -/
theorem effective_program {table : X → T → Cmd} {moveRow : X → M → Cmd}
    (ht : Effective ltr (fun z : X × T => table z.1 z.2))
    (hm : Effective ltr (fun z : X × M => moveRow z.1 z.2))
    {stages : X → List (Instruction T M)} (hs : Computable stages) :
    Effective ltr (fun x => program (table x) (moveRow x) (stages x)) :=
  effective_foldr_join ltr (l:=stages) (p:=fun x a => instruction (table x) (moveRow x) a)
    (z:=fun _ => .pass) hs (effective_instruction ht hm) (effective_const ltr .pass)

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalPark
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parking ground repair rows on the P192 deck

One fixed command peels a row off the bank under its common header. A
compiled sequence saves a prefix on register one, runs the active operation
on the suffix and reinstates the prefix in its original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM.Parking

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters

private theorem below_within {R : ℕ} (hR : 4 ≤ R) {c : Cmd} (hc : Within R c) : Within R (below c) :=
  split_within (by omega) (fun _ => trivial) ⟨move_within (by omega) (by omega) (by omega),
    hc, move_within (by omega) (by omega) (by omega), (by omega : 0 < R)⟩

theorem parkPrefix_within {R : ℕ} (hR : 4 ≤ R) {c : Cmd} (hc : Within R c) (k : ℕ) :
    Within R (parkPrefix k c) := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    exact ⟨below_within hR (split_within (by omega) (fun _ => trivial)
      (move_within (by omega) (by omega) (by omega))), ih,
      below_within hR ⟨move_within (by omega) (by omega) (by omega), (by omega : 0 < R)⟩⟩

open GeneratorSyntax

/-- The same uniform syntax generator handles a varying number of parked
rows and a computably supplied active command. -/
theorem effective_parkPrefix {X : Type} [Primcodable X] {n : X → ℕ} {c : X → Cmd}
    (hn : Computable n) (hc : Effective ltr c) : Effective ltr fun x => parkPrefix (n x) (c x) := by
  let step (_ : X) (v : ℕ × _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.File) := joinFile (file ltr save) (joinFile v.2 (file ltr restore))
  have hs : Computable₂ step := (primrec_joinFile.to_comp.comp (Computable.const _)
    (primrec_joinFile.to_comp.comp (Computable.snd.comp .snd) (Computable.const _))).to₂
  refine (Computable.nat_rec hn hc hs).of_eq fun x => ?_
  change Nat.rec (file ltr (c x)) _ (n x) = file ltr (parkPrefix (n x) (c x))
  generalize n x = k
  induction k with
  | zero => rfl
  | succ k ih => simp [parkPrefix,step,ih,joinFile_file]

end InterchangeROM.Parking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalBounded
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded execution of the ground repair script on P192 packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space InterchangeROM InterchangeROM.Parking

theorem command_within {R : ℕ} (hR : 4 ≤ R) (leaf : Leaf → Cmd) (h : ∀ a, Within R (leaf a)) (ss : List Step) :
    Within R (command leaf ss) := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨parkPrefix_within hR (h s.2) s.1, ih⟩

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPhaseLists
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable operations on the read buffer of the alphabet controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open CommonAlphabet

variable {X R S T : Type} [Primcodable X] [Primcodable R] [Primcodable S] [Primcodable T]

theorem computable_replicate {n : X → ℕ} {v : X → R} (hn : Computable n) (hv : Computable v) :
    Computable fun x => List.replicate (n x) (v x) := by
  simpa only [List.map_const', List.length_range] using
    computable_rangeMap hn (f := fun x _ => v x) (hv.comp Computable.fst).to₂

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An effective P192 command file for the full repair schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code GeneratorSyntax

variable {X : Type} [Primcodable X]

theorem effective_steps {n d : X → ℕ} (hn : Computable n) (hd : Computable d) :
    Computable (fun x => steps (n x) (d x)) := by
  let val (p : X → ℕ) (a : Leaf) (hp : Computable p) : Computable (fun x => (p x,a)) :=
    hp.pair (Computable.const _)
  let cons {f : X → List Step} (p : X → ℕ) (a : Leaf) (hp : Computable p) (hf : Computable f) :
      Computable (fun x => (p x,a) :: f x) :=
    Computable.list_cons.comp (val p a hp) hf
  have first := Generator.computable_replicate hd (val n .stage hn)
  have second := Generator.computable_replicate hd (val (fun x => 2*n x) .stage
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) hn))
  have final := Generator.computable_replicate (Primrec.nat_mul.to_comp.comp (Computable.const 2) hd)
    (val (fun x => 3*n x) .stage (Primrec.nat_mul.to_comp.comp (Computable.const 3) hn))
  have checks := cons (fun _ => 0) .extract (Computable.const _)
    (cons n .forward hn (cons n .correct hn (cons n .backward hn (Computable.const [(0,.restore)]))))
  let append {p q : X → List Step} (hp : Computable p) (hq : Computable q) :
      Computable (fun x => p x ++ q x) := Primrec.list_append.to_comp.comp hp hq
  exact append (append (append (append (append (append (Computable.const [(0,Leaf.duplicate)]) first)
    checks) second) (Computable.const [(0,Leaf.copyCube)])) final) (Computable.const [(0,Leaf.finish)])

/-- Uniform code for each of the nine finite leaf families suffices for
the joint dispatch used in quoting a complete command. -/
theorem effective_dispatch {leaf : X → Leaf → Cmd}
    (h : ∀ a, Effective ltr (fun x => leaf x a)) :
    Effective ltr (fun z : X × Leaf => leaf z.1 z.2) := by
  let pick (l : List Leaf) (z : X × Leaf) :=
    l.foldr (fun a rest => if z.2 = a then leaf z.1 a else rest) (leaf z.1 .finish)
  have ht (l : List Leaf) : Effective ltr (pick l) := by
    induction l with
    | nil => exact Computable.comp (f:=fun x => file ltr (leaf x .finish)) (g:=Prod.fst) (h _) Computable.fst
    | cons a l ih =>
      have hb : Computable (fun z : X × Leaf => decide (z.2 = a)) :=
        (Primrec.eq.comp Primrec.snd (Primrec.const a)).decide.to_comp
      have hc : Computable (fun z : X × Leaf => file ltr (leaf z.1 a)) := (h a).comp Computable.fst
      exact (Computable.cond hb hc ih).of_eq (by intro z; by_cases he : z.2=a <;> simp [pick,he])
  apply (ht [.duplicate,.stage,.extract,.forward,.correct,.backward,.restore,.copyCube]).of_eq
  rintro ⟨x,a⟩
  cases a <;> rfl

theorem effective_command {leaf : X → Leaf → Cmd} {ss : X → List Step}
    (h : Effective ltr (fun z : X × Leaf => leaf z.1 z.2)) (hs : Computable ss) :
    Effective ltr (fun x => command (leaf x) (ss x)) := by
  have hk : Computable (fun v : X × Step => v.2.1) := Computable.fst.comp Computable.snd
  have hl : Effective ltr (fun v : X × Step => leaf v.1 v.2.2) :=
    Computable.comp (f:=fun z : X × Leaf => file ltr (leaf z.1 z.2))
      (g:=fun v : X × Step => (v.1,v.2.2)) h (Computable.fst.pair (Computable.snd.comp Computable.snd))
  exact effective_foldr_join ltr hs (InterchangeROM.Parking.effective_parkPrefix hk hl)
    (effective_const ltr .pass)

theorem effective_repair {leaf : X → Leaf → Cmd} {n d : X → ℕ}
    (h : Effective ltr (fun z : X × Leaf => leaf z.1 z.2)) (hn : Computable n) (hd : Computable d) :
    Effective ltr (fun x => command (leaf x) (steps (n x) (d x))) :=
  effective_command h (effective_steps hn hd)

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelect
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Feeding the verified source template to the grouped-stage coefficient compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open NearSquareRoot InterchangeROMRepair InterchangeROMStageTable InterchangeROMStage
  IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMTable

theorem primrec_roleFrame : Primrec roleFrame :=
  (primrec_header 2).pair ((primrec_header 4).pair ((primrec_header 5).pair
    (primrec_mask.pair (primrec_row.pair primrec_col))))

theorem primrec_stageParameters : Primrec stageParameters := by
  apply primrec_roleFrame.pair
  apply (Primrec.succ.comp primrec_modulusIndex).pair
  apply (Raw.primrec_rowCount.comp (primrec_header 2)).pair
  apply primrec_middle.pair
  apply ((Primrec.list_getD []).comp primrec_repair (.const 0)).pair
  apply Primrec.list_map (Primrec.list_range.comp (primrec_header 2))
  exact ((Primrec.list_getD []).comp (primrec_repair.comp .fst)
    (Primrec.nat_add.comp (.const 1) .snd)).to₂

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFamilyGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sizes of the center bank selected by the effective atlas search -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFamily

open Interchange InterchangeROMRepair InterchangeAddress

theorem bank_width (x : Template.Data) : x.labels * Raw.rowCount x.m = x.width := by
  unfold Template.Data.width Raw.rowCount TemplateCost.width
  ac_rfl

theorem legal_width {j t : ℕ} {x : Template.Data} (h : Template.Data.Valid j t x) :
    3 ≤ x.labels * Raw.rowCount x.m ∧ x.labels * Raw.rowCount x.m ≤ x.b := by
  obtain ⟨_,_,_,_,less,hm,labels,_,_⟩ := h.1
  have leading : 3 ≤ 2^x.m := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hm)
  have order : 0 < (Sizes.pencilOrder x.m)^(Sizes.clockDigits x.m) := by
    unfold Sizes.pencilOrder
    positivity
  have basis : 0 < Sizes.basisCount x.m := by unfold Sizes.basisCount; positivity
  exact ⟨(((leading.trans (Nat.le_mul_of_pos_right _ order)).trans
    (Nat.le_mul_of_pos_right _ basis)).trans (Nat.le_mul_of_pos_left _ labels)),
    (bank_width x).le.trans less.le⟩

theorem modulus {j t : ℕ} {x : Template.Data} (h : Template.Data.Valid j t x) :
    x.modulusIndex + 1 = x.p := by
  have odd := h.1.2.1
  unfold Template.Data.modulusIndex
  omega

end InterchangeROMFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalTables
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive block matrices for the ordinary leaves of the repair script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable

open Raw Matrix

variable {P : Type*} [Primcodable P]

theorem pr_vcat {n : P → ℕ} {f g : P → Mat} (hn : Primrec n) (hf : EntryPR f) (hg : EntryPR g) :
    EntryPR fun x => vcat (n x) (f x) (g x) :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp .snd) (hn.comp .fst)) hf
    (hg.eval .fst (Primrec.nat_sub.comp (Primrec.fst.comp .snd) (hn.comp .fst)) (Primrec.snd.comp .snd))

theorem pr_hcat {n : P → ℕ} {f g : P → Mat} (hn : Primrec n) (hf : EntryPR f) (hg : EntryPR g) :
    EntryPR fun x => hcat (n x) (f x) (g x) :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp .snd) (hn.comp .fst)) hf
    (hg.eval .fst (Primrec.fst.comp .snd) (Primrec.nat_sub.comp (Primrec.snd.comp .snd) (hn.comp .fst)))

theorem pr_perLabel {r c : P → ℕ} {f : P → Mat} (hr : Primrec r) (hc : Primrec c) (hf : EntryPR f) :
    EntryPR fun x => perLabel (r x) (c x) (f x) :=
  let i := Primrec.fst.comp (Primrec.snd (α := P) (β := ℕ × ℕ))
  let j := Primrec.snd.comp (Primrec.snd (α := P) (β := ℕ × ℕ))
  Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp i (hr.comp .fst)) (Primrec.nat_div.comp j (hc.comp .fst)))
    (hf.eval .fst (Primrec.nat_mod.comp i (hr.comp .fst)) (Primrec.nat_mod.comp j (hc.comp .fst))) (.const 0)

end InterchangeROMRepair.Physical.LocalTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric source matrices for the five ordinary repair leaves

One label bank has `n = labels * w` wide lanes and `c = labels * s` check
lanes. The block boundaries below match the parent script's saved banks. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable

open Raw Matrix

variable {P : Type*} [Primcodable P]

theorem pr_input (k : Kind) {n c : P → ℕ} (hn : Primrec n) (hc : Primrec c) :
    Primrec fun x => input k (n x) (c x) := by
  cases k <;> first
    | exact hn
    | exact Primrec.nat_add.comp hn hn
    | exact Primrec.nat_add.comp hn (Primrec.nat_add.comp hc hc)
    | exact Primrec.nat_add.comp (Primrec.nat_add.comp hn hn) hn
    | exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hn hn) hn) hn

theorem pr_output (k : Kind) {n c : P → ℕ} (hn : Primrec n) (hc : Primrec c) :
    Primrec fun x => output k (n x) (c x) := by
  cases k <;> first
    | exact hn
    | exact Primrec.nat_add.comp hn hn
    | exact Primrec.nat_add.comp hn (Primrec.nat_add.comp hc hc)
    | exact Primrec.nat_add.comp (Primrec.nat_add.comp hn hn) hn
    | exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hn hn) hn) hn

theorem pr_matrix (k : Kind) {p l w s m half : P → ℕ} {t : P → Tape}
    (hp : Primrec p) (hl : Primrec l) (hw : Primrec w) (hs : Primrec s) (hm : Primrec m)
    (hh : Primrec half) (ht : Primrec t) : EntryPR fun x =>
      matrix k (p x) (l x) (w x) (s x) (m x) (half x) (t x) := by
  have hn := Primrec.nat_mul.comp hl hw
  have hc := Primrec.nat_mul.comp hl hs
  have h2 := Primrec.nat_add.comp hn hn
  have h3 := Primrec.nat_add.comp h2 hn
  have z : EntryPR (fun _ : P => zeros) := .const 0
  have e := primrec_ident (X := P)
  cases k with
  | duplicate => exact pr_vcat hn e e
  | extract =>
    have H := pr_perLabel hs hw (primrec_atSlot ht (Primrec.nat_add.comp (.const 1) hm) hw)
    exact pr_vcat hn (pr_hcat hn z e) (pr_vcat hc (pr_hcat hn z H) (pr_hcat hn H z))
  | restore =>
    have G := pr_perLabel hw hs (primrec_atSlot ht (Primrec.nat_add.comp (.const 2) hm) hs)
    exact pr_vcat h2 (pr_vcat hn (pr_hcat hn e z) (pr_hcat hn z (pr_hcat hc z G)))
      (pr_hcat hn z (pr_hcat hc G z))
  | copyCube => exact pr_vcat h3 e (pr_hcat h2 (pr_hcat hn e z) z)
  | finish => exact pr_hcat h3 (pr_hcat h2 (pr_hcat hn (e.add (e.scale hh)) e) (e.neg hp)) ((e.scale hh).neg hp)

end InterchangeROMRepair.Physical.LocalTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling arbitrary effective finite bank operations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable
open IntegerMultiplication IntegerMultiplication.Code
variable {X : Type} [Primcodable X]

/-- Spelling a forest over an effective alphabet is uniform in the letter
encoding, including when the alphabet or its representation varies. -/
theorem computable_spelling_forest {A : Type} [Primcodable A]
    {letter : X → A → Tree} (hl : Computable₂ fun x a => spelling (letter x a)) :
    Computable₂ fun x w => spelling (Task.forest (letter x) w) := by
  let step (v : X × List A) (u : A × List ℕ) := 2 :: spelling (letter v.1 u.1) ++ u.2
  have hs : Computable₂ step :=
    (Computable.list_cons.comp (Computable.const 2) <| Computable.list_append.comp
      (hl.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  show Computable fun v : X × List A => spelling (Task.forest (letter v.1) v.2)
  apply (GeneratorSyntax.computable_foldr Computable.snd (Computable.const [0]) hs).of_eq
  intro v
  rcases v with ⟨x,w⟩
  induction w with
  | nil => rfl
  | cons a w ih =>
    simpa only [List.foldr_cons,step,Task.forest_cons,spelling_fork] using
      congrArg (fun s => 2 :: spelling (letter x a) ++ s) ih

/-- Arbitrary varying finite functions compile by direct enumeration provided
their alphabet, arity, symbol code and finite-word evaluator are computable. -/
theorem computable_spelled_literal {A : Type} [Primcodable A]
    {alphabet : X → List A} {arity : X → ℕ} {letter : X → A → Tree}
    {result : X → List A → Tree} (ha : Computable alphabet) (hn : Computable arity)
    (hl : Computable₂ fun x a => spelling (letter x a))
    (hr : Computable₂ fun x w => spelling (result x w)) :
    Computable (fun x => spelledTable (literal (alphabet x) (arity x) (letter x) (result x))) := by
  simp only [spelledTable,literal,List.map_map,Function.comp_def]
  apply GeneratorSyntax.computable_map (primrec_words.to_comp.comp ha hn)
  change Computable fun v : X × List A => (_, _)
  exact (show Computable (fun v : X × List A => spelling (Task.forest (letter v.1) v.2)) from
    computable_spelling_forest hl).pair hr

/-- The coefficient matrix may be obtained by an unbounded, terminating search. -/
theorem computable_spelled_matrixTable {p n : X → ℕ} {matrix : X → List (List ℕ)}
    (hp : Computable p) (hn : Computable n) (hm : Computable matrix) :
    Computable (fun x => spelledTable (matrixTable (p x) (n x) (matrix x))) := by
  have h : Primrec (fun v : ℕ × ℕ × List (List ℕ) =>
      spelledTable (matrixTable v.1 v.2.1 v.2.2)) :=
    primrec_spelled_matrixTable Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  exact h.to_comp.comp (hp.pair (hn.pair hm))

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableDecode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From a repair ROM slot to a physical matrix table

Each repair slot is a flat row-major blob. Both physical orders are explicit
lists of row numbers. Compiling the table is primitive recursive jointly in
the modulus, slot number, row pitch, both orders and every word on the ROM.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open NearSquareRoot.InterchangeROMRepair

variable {X : Type} [Primcodable X]

theorem primrec_gatherRows {p : X → ℕ} {outIdx inIdx : X → List ℕ} {f : X → Raw.Mat}
    (hp : Primrec p) (ho : Primrec outIdx) (hi : Primrec inIdx) (hf : Raw.EntryPR f) :
    Primrec fun x => gatherRows (p x) (outIdx x) (inIdx x) (f x) := by
  apply Primrec.list_map ho
  change Primrec fun v : X × ℕ => (inIdx v.1).map fun j => f v.1 v.2 j % (p v.1+1)
  apply Primrec.list_map (hi.comp Primrec.fst)
  exact (Primrec.nat_mod.comp (hf.eval (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.succ.comp (hp.comp (Primrec.fst.comp Primrec.fst)))).to₂

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomMap
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register-preserving traversal of a P192 forest

Each application of the row command runs above the unconsumed input. The
traversal parks the resulting row on register one and restores it in order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code
open CommonRegisters Space

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (rowBody)

theorem map_within {R : ℕ} (hR : 3 ≤ R) {op : Cmd} (hop : Within R op) :
    Within R (mapCommand op) :=
  split_within (by omega) (fun _ => (by omega : 0 < R))
    ⟨hop, move_within (by omega) (by omega) (by omega), trivial,
      move_within (by omega) (by omega) (by omega), (by omega : 0 < R)⟩

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomTranspose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A three-register compiler for P192's narrow transpose

The finite number of fields determines the compiled sequence of scans. The
record dimension is a runtime input. The live data bound contains a single
input matrix, a single output matrix, and fixed multiples of one scan's
working volume. No charge for the number of scans enters the space bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem transpose_within {K : Type} [DecidableEq K] (cols : Series K) :
    Within 3 (transposeCommand cols) :=
  series_within (le_refl 3) _ _ (fun _ => column_within _)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomZip
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resource bounds for the P192 two-forest zipper

This is the command that P192 uses to pair records in tape order. The heads
of the two streams, a reusable transit register and a register holding
completed pairs suffice for every input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Code.Task
open CommonRegisters Space

open _root_.OAI.Computability.IntegerMultiplication.Code.Task (zipBody)

theorem zip_within : Within 4 zipCommand := by
  apply split_within (by decide)
  · exact fun _ => trivial
  refine ⟨move_within (by decide) (by decide) (by decide), ?_⟩
  apply split_within (by decide)
  · exact fun _ => split_within (by decide) (fun _ => (by decide : 0 < 4)) trivial
  · apply split_within (by decide)
    · exact fun _ => trivial
    exact ⟨move_within (by decide) (by decide) (by decide), (by decide : 0 < 4),
      move_within (by decide) (by decide) (by decide), trivial,
      move_within (by decide) (by decide) (by decide), (by decide : 0 < 4)⟩

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomBlend
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse narrow transpose with four P192 data registers

The input is a forest of columns and a same-height column of empty rows.
The interpreter parks the first column, recursively transposes the remaining
columns, and zips the first column onto the resulting rows. The parked
columns are disjoint parts of the initial input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem blend_within : Within 4 blendCommand :=
  split_within (by decide) (fun _ => trivial) (split_within (by decide) (fun _ => trivial)
    ⟨move_within (by decide) (by decide) (by decide), (by decide : 0 < 4), trivial,
     move_within (by decide) (by decide) (by decide), (by decide : 0 < 4), zip_within⟩)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomAligned
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiled table calls on aligned column banks

A scaffold provides one empty leaf for each record. A nonempty input bank
supplies the same scaffold by erasing one of its columns. A record operation
then acts on the ordered tuple of input fields and produces its output tuple.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem scaffold_within (rank : ℕ) : Within 4 (scaffold rank) :=
  ⟨clone_within (by decide) (by decide) (by decide),
   RegisterSelect.within_mono (by decide : 3 ≤ 4) _ (cell_within _),
   map_within (by decide : 3 ≤ 4) ⟨discard_within (by decide), (by decide : 0 < 4)⟩,
   move_within (by decide) (by decide) (by decide), (by decide : 0 < 4)⟩

theorem alignedCore_within {L : Type} [DecidableEq L] (dst : Series L) {op : Cmd}
    (ho : Within 4 op) : Within 4 (alignedCore dst op) :=
  ⟨blend_within, map_within (by decide) ho,
   RegisterSelect.within_mono (by decide : 3 ≤ 4) _ (transpose_within dst)⟩

theorem aligned_within {L : Type} [DecidableEq L] (rank : ℕ) (dst : Series L) {op : Cmd}
    (ho : Within 4 op) : Within 4 (alignedCommand rank dst op) :=
  ⟨scaffold_within _, alignedCore_within dst ho⟩

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (rowForest)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (blendInput)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (colForest)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (emptyRows)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An effective two-register lookup over finite tree spelling tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTable
open IntegerMultiplication Code CommonRegisters GeneratorSyntax

theorem within {R : ℕ} (hR : 2 ≤ R) (t : Table) : Within R (build t) := by
  have ht (w : Word) : Within R (testWord w) := by
    induction w with
    | nil => exact lt_of_lt_of_le (by decide : 1 < 2) hR
    | cons a w ih =>
      change Within R (testStep (symbol a) (testWord w))
      refine ⟨by omega,fun s => ?_⟩
      dsimp only
      split <;> simp [Within,give,ih] <;> omega
  have hl (w : Word) : Within R (literal w) := by
    induction w with
    | nil => trivial
    | cons a w ih => exact ⟨ih,show 0<R by omega⟩
  induction t with
  | nil => trivial
  | cons v t ih =>
    change Within R (entry v (build t))
    simp [entry,Within,RegisterWitness.splitRoot_within,ht,hl,Code.discard,forward,forwardBody,
      ih,flood]
    omega

end RegisterTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomSyntax
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable syntax of aligned columns and record operations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip GeneratorSyntax

variable {X : Type} [Primcodable X]

/-- A split quotes exactly the two leaf cases, the node case and the default branch. -/
theorem effective_split {i : X → ℕ} {leaf : X → Bool → Cmd} {node : X → Cmd}
    (hi : Computable i) (hl : ∀ b, Effective ltr (fun x => leaf x b)) (hn : Effective ltr node) :
    Effective ltr (fun x => splitRoot (i x) (leaf x) (node x)) := by
  unfold splitRoot
  apply effective_look ltr hi
  intro top
  apply (effective_pop ltr hi).join
  cases top with
  | none => exact effective_const ltr .pass
  | some t =>
    cases t with
    | node => exact hn
    | bit b => exact hl b
    | sep => exact effective_const ltr .pass

theorem effective_map {op : X → Cmd} (ho : Effective ltr op) :
    Effective ltr (fun x => mapCommand (op x)) :=
  (effective_split (Computable.const 0) (fun b => effective_const ltr (give 0 b))
    (ho.join (effective_const ltr ((move 0 1 2).join ((Prog.again 0).join ((move 1 0 2).join (pack 0))))))).tie

theorem effective_column {n : X → ℕ} (hn : Computable n) :
    Effective ltr (fun x => columnCommand (n x)) :=
  effective_map (InterchangeROM.effective_cell hn)

private theorem index_range {K : Type} [DecidableEq K] (cols : Series K) :
    cols.explore.map (fun a => cols.explore.idxOf a) = List.range cols.count := by
  apply List.ext_getElem (by simp [Series.count])
  intro i hi hj
  simp only [List.getElem_map, List.getElem_range, cols.nodup.idxOf_getElem]

/-- Every enumeration of the same width emits the identical rank sequence. -/
theorem transpose_eq_range {K : Type} [DecidableEq K] (cols : Series K) :
    transposeCommand cols = seriesCommand columnCommand (List.range cols.count) := by
  rw [← index_range cols, InterchangeROM.series_map]
  rfl

variable {K : X → Type} [∀ x, DecidableEq (K x)]

/-- Only the number of fields is needed to quote the transpose, including
when the field type and its enumeration depend on the candidate. -/
theorem effective_transpose (cols : (x : X) → Series (K x)) (h : Computable fun x => (cols x).count) :
    Effective ltr (fun x => transposeCommand (cols x)) := by
  simp only [transpose_eq_range]
  exact InterchangeROM.effective_series (effective_column (Computable.snd : Computable (@Prod.snd X ℕ)))
    (Primrec.list_range.to_comp.comp h)

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (scaffold)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (eraseCell)

private theorem effective_scaffold {n : X → ℕ} (hn : Computable n) :
    Effective ltr (fun x => scaffold (n x)) :=
  (effective_const ltr (clone 0 1 2)).join ((InterchangeROM.effective_cell hn).join
    (effective_const ltr ((mapCommand eraseCell).join ((move 1 0 2).join (pack 0)))))

theorem effective_alignedCore (cols : (x : X) → Series (K x))
    (hc : Computable fun x => (cols x).count) {op : X → Cmd} (ho : Effective ltr op) :
    Effective ltr (fun x => alignedCore (cols x) (op x)) :=
  (effective_const ltr blendCommand).join ((effective_map ho).join (effective_transpose cols hc))

theorem effective_aligned {rank : X → ℕ} (hr : Computable rank) (cols : (x : X) → Series (K x))
    (hc : Computable fun x => (cols x).count) {op : X → Cmd} (ho : Effective ltr op) :
    Effective ltr (fun x => alignedCommand (rank x) (cols x) (op x)) :=
  (effective_scaffold hr).join (effective_alignedCore cols hc ho)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTableEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computability of the finite spelling-table compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTable
open IntegerMultiplication Code GeneratorSyntax

private theorem symbol_code (n : ℕ) : ltr (symbol n) = min n 3 := by
  rcases n with _|(_|(_|n)) <;> simp <;> rfl

private theorem primrec_symbol : Primrec (fun n => ltr (symbol n)) :=
  (Primrec.nat_min.comp Primrec.id (Primrec.const 3)).of_eq fun n => (symbol_code n).symm

/-- Compute the whole numeric program of a literal fold from a numeric update. -/
private theorem effective_fold {B : Type} [Primcodable B] (op : B → Cmd → Cmd) (z : Cmd)
    (f : B × File → File) (hf : Computable f)
    (ok : ∀ b c, f (b,file ltr c) = file ltr (op b c)) :
    Effective ltr (fun bs : List B => bs.foldr op z) := by
  have step : Computable₂ (fun (_ : List B) (b : B × File) => f b) := hf.comp Computable.snd
  apply (computable_foldr Computable.id (Computable.const (file ltr z)) step).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons b l ih => simp only [id_eq,List.foldr_cons] at ih ⊢; rw [ih,ok]

private theorem compPush : Computable pushFile :=
  effective_push ltr (Computable.const 0) primrec_symbol.to_comp

theorem effective_literal : Effective ltr literal := by
  apply effective_fold _ _ (fun v : ℕ × File => joinFile v.2 (pushFile v.1))
  · exact primrec_joinFile.to_comp.comp Computable.snd (compPush.comp Computable.fst)
  · intro b c; exact joinFile_file ..

private theorem testFile_comp : Computable testFile := by
  apply primrec_lookFile.to_comp.comp (Computable.const 0)
  apply computable_options_map
  intro s _
  have yes : Computable (fun v : ℕ × File =>
      joinFile (file ltr (Prog.pop 0)) (joinFile v.2 (pushFile v.1))) :=
    primrec_joinFile.to_comp.comp (Computable.const _)
      (primrec_joinFile.to_comp.comp Computable.snd (compPush.comp Computable.fst))
  exact (Computable.cond (Primrec.eq.decide.to_comp.comp (Computable.const (s.map ltr))
    (Computable.option_some.comp (primrec_symbol.to_comp.comp Computable.fst))) yes
    (Computable.const (file ltr (give 1 false)))).of_eq fun _ => by simp

private theorem testFile_ok (n : ℕ) (k : Cmd) :
    testFile (n,file ltr k) = file ltr (testStep (symbol n) k) := by
  rw [testFile,testStep,← lookFile_file]
  congr 1
  apply List.map_congr_left
  intro s _
  by_cases h : s = some (symbol n)
  · subst s; simp [pushFile,joinFile_file]
  · have bad : s.map ltr ≠ some (ltr (symbol n)) := by
      cases s <;> simp_all
    simp [bad,h]

theorem effective_testWord : Effective ltr testWord :=
  effective_fold _ _ testFile testFile_comp testFile_ok

theorem splitFile_eq (i : ℕ) (f t p : Cmd) :
    splitFile i (file ltr f) (file ltr t) (file ltr p) =
      file ltr (splitRoot i (fun b => bif b then t else f) p) := by
  rw [splitFile,splitRoot,← lookFile_file]
  congr 1
  apply List.map_congr_left
  rintro (_|((_|_)|_|_)) _ <;> apply joinFile_file

theorem computable_splitFile {X : Type} [Primcodable X] {f t p : X → File}
    (i : ℕ) (hf : Computable f) (ht : Computable t) (hp : Computable p) :
    Computable fun x => splitFile i (f x) (t x) (p x) := by
  apply primrec_lookFile.to_comp.comp (Computable.const _)
  apply computable_options_map
  intro s _
  apply primrec_joinFile.to_comp.comp (Computable.const _)
  rcases s with _|((_|_)|_|_) <;> first | exact hf | exact ht | exact hp | exact Computable.const _

theorem effective_build : Effective ltr build := by
  let f (v : (Word × Word) × File) := joinFile (file ltr (testWord v.1.1))
    (splitFile 1 v.2 (joinFile (file ltr (Code.discard 0)) (file ltr (literal v.1.2)))
      (file ltr Prog.pass))
  apply effective_fold entry .pass f
  · apply primrec_joinFile.to_comp.comp (effective_testWord.comp (Computable.fst.comp Computable.fst))
    apply computable_splitFile 1 Computable.snd _ (Computable.const _)
    exact primrec_joinFile.to_comp.comp (Computable.const _)
      (effective_literal.comp (Computable.snd.comp Computable.fst))
  · rintro ⟨u,v⟩ c
    simp only [f,entry,joinFile_file,splitFile_eq]

/-- Any computably emitted stream of spelled table entries supplies computably generated
finite P192 syntax on the fixed register set. -/
theorem effective {X : Type} [Primcodable X] {t : X → List (Tree × Tree)}
    (h : Computable (fun x => encode (t x))) : Effective ltr (fun x => command (t x)) :=
  effective_build.comp h

end RegisterTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomROM
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A packed arithmetic command generated from a literal table file -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space InterchangeROMTable GeneratorSyntax

theorem romPayload_within (rank m : ℕ) (bytes : SpellingTable) :
    Within 4 (romPayload rank m bytes) :=
  aligned_within _ _ (aligned_within _ _ (RegisterTable.within (by decide) bytes))

/-- Computably given layout sizes and a spelled table generate the machine's actual
P192 syntax file. -/
theorem effective_romPayload {X : Type} [Primcodable X] {rank m : X → ℕ} {bytes : X → SpellingTable}
    (hr : Computable rank) (hm : Computable m) (hb : Computable bytes) :
    Effective ltr (fun x => romPayload (rank x) (m x) (bytes x)) := by
  have n : Computable (fun x => (Series.natural (m x)).count) := by simpa only [Series.count_natural] using hm
  have leaf : Effective ltr (fun x => RegisterTable.build (bytes x)) := RegisterTable.effective_build.comp hb
  exact effective_aligned hr _ n (effective_aligned hr _ n leaf)

/-- A finite ring modulus, both arities, and numeric coefficient lists suffice
to generate the full modular matrix program file, including the lookup ROM. -/
theorem effective_romMatrix {X : Type} [Primcodable X] {p n m k : X → ℕ}
    {coefficients : X → List (List ℕ)} (hp : Computable p) (hn : Computable n)
    (hm : Computable m) (hk : Computable k) (hc : Computable coefficients) :
    Effective ltr (fun x => romPayload (k x) (m x) (spelledTable (matrixTable (p x) (n x) (coefficients x)))) := by
  have ht : Primrec (fun v : ℕ × ℕ × List (List ℕ) => spelledTable (matrixTable v.1 v.2.1 v.2.2)) :=
    primrec_spelled_matrixTable Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact effective_romPayload hk hm (ht.to_comp.comp (hp.pair (hn.pair hc)))

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalLift
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed execution of the five local Hermite matrices

Each input lane carries a full address stream. Every address may have a
different number of payload positions. The numeric matrix is applied to the
residue vector at every such position in one P192 program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable.Lift

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMTable LoomRegisters CommonRegisters Space GeneratorSyntax Raw

theorem matrixCommand_within (p r c : ℕ) (f : Raw.Mat) : Within 4 (matrixCommand p r c f) :=
  underHeader_within (by decide) (romPayload_within ..)

private theorem stripe_render {A : Type} {P : A → Type} {p n : ℕ} (rows : Series A)
    (pay : (a : A) → Series (P a)) (x : Vector P p n) :
    Task.forest id (render rows pay x) =
      stripe (Series.natural n) (fun i => stripe rows fun a => stripe (pay a) fun j => numeral (x a j i).val) := by
  simp only [render,List.ofFn_eq_map,stripe,Series.tab,Series.natural,Series.fixed]

theorem command_within (k : Kind) (p l w s m half : ℕ) (t : Tape) :
    Within 4 (command k p l w s m half t) := matrixCommand_within ..

theorem effective_command_pr {X : Type} [Primcodable X] (k : Kind)
    {p l w s m half : X → ℕ} {t : X → Tape} (hp : Primrec p) (hl : Primrec l)
    (hw : Primrec w) (hs : Primrec s) (hm : Primrec m) (hh : Primrec half) (ht : Primrec t) :
    Effective ltr fun x => command k (p x) (l x) (w x) (s x) (m x) (half x) (t x) := by
  have ni := pr_input k (Primrec.nat_mul.comp hl hw) (Primrec.nat_mul.comp hl hs)
  have no := pr_output k (Primrec.nat_mul.comp hl hw) (Primrec.nat_mul.comp hl hs)
  have nf := pr_matrix k hp hl hw hs hm hh ht
  exact effective_underHeader (effective_romMatrix (Primrec.succ.comp hp).to_comp ni.to_comp no.to_comp
    (.const 0) (primrec_gatherRows hp (Primrec.list_range.comp no) (Primrec.list_range.comp ni) nf).to_comp)

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the action of a spectral pass on every check lane

The numeric source positions are traversed once in the bank's physical order.
The row operation reads the shared header, and the compiler restores the
header and every lane position even when the bank is empty.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters InterchangeROM GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

theorem bank_within {R : ℕ} (hr : 3 ≤ R) {oneRow : Cmd} (h : Within R oneRow) (n : ℕ) :
    Within R (bank n oneRow) := route_within hr _ (fun _ => h) _

theorem effective_bank {X : Type} [Primcodable X] {n : X → ℕ} {oneRow : X → Cmd}
    (hn : Computable n) (hr : Effective ltr oneRow) :
    Effective ltr (fun x => bank (n x) (oneRow x)) := by
  apply effective_route (op := fun x (_ : Unit) => oneRow x)
    (entries := fun x => selection (n x))
  · exact (Primrec.list_map Primrec.id
      (Primrec.snd.pair (Primrec.const ())).to₂).to_comp.comp (Primrec.list_range.to_comp.comp hn)
  · exact Computable.comp (f:=fun x => file ltr (oneRow x)) (g:=Prod.fst) hr Computable.fst

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankFields
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concatenating the field passes of a packed transform -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters InterchangeROM GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

theorem fields_within {J : Type} {R : ℕ} (hr : 3 ≤ R) (n : ℕ) (child : J → Cmd)
    (hc : ∀ j, Within R (child j)) (js : List J) : Within R (fields n child js) := by
  induction js with
  | nil => trivial
  | cons j js ih => exact ⟨bank_within hr (hc j) n,ih⟩

theorem effective_fields {X J : Type} [Primcodable X] [Primcodable J]
    {n : X → ℕ} {children : X → J → Cmd} {js : X → List J}
    (hn : Computable n) (hc : Effective ltr (fun v : X × J => children v.1 v.2))
    (hj : Computable js) : Effective ltr (fun x => fields (n x) (children x) (js x)) :=
  effective_foldr_join ltr (l:=js) (p:=fun x j => bank (n x) (children x j)) (z:=fun _ => .pass)
    hj (effective_bank (hn.comp Computable.fst) hc) (effective_const ltr .pass)

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBroadcast
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Copying a comparison mark across its contiguous record payload

One fixed P192 command reads the two aligned streams. It takes the length of
each payload from its own list of values and emits that many copies of the
corresponding mark. The clock counts both the input and the output trees.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Broadcast

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem within : Within regs command := (RegisterSelect.within_eventually command).exists.choose_spec

end InterchangeROMRepair.Physical.Broadcast

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed-register datapath for one selected-field spectral pass

The single recursive field mover receives one copy of the data row. A second
copy supplies the ordinary coefficients, and a third supplies payload lengths
for broadcasting the separately generated comparison marks. Each component
runs on the same shape header and leaves the background deck intact.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters InterchangeROM GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

theorem tail_within {R : ℕ} (hR : 0 < R) : Within R tail :=
  split_within hR (fun _ => trivial) (discard_within hR)

theorem head_within {R : ℕ} (hR : 3 ≤ R) : Within R (cellCommand 0) :=
  split_within (by omega : 0 < R) (fun _ => trivial)
    ⟨move_within (by omega) (by omega) (by omega),discard_within (by omega),
     move_within (by omega) (by omega) (by omega)⟩

theorem collect2_within {R : ℕ} (hR : 3 ≤ R) {a b : Cmd} (ha : Within R a) (hb : Within R b) :
    Within R (collect2 a b) :=
  series_within hR _ _ (fun i => by cases i <;> assumption)

theorem collect3_within {R : ℕ} (hR : 3 ≤ R) {a b c : Cmd}
    (ha : Within R a) (hb : Within R b) (hc : Within R c) : Within R (collect3 a b c) :=
  series_within hR _ _ (by rintro (_|(_|_)) <;> assumption)

theorem one_within {R : ℕ} (hR : 3 ≤ R) {mask broadcast pivot lookup : Cmd}
    (hm : Within R mask) (hb : Within R broadcast) (hp : Within R pivot) (hl : Within R lookup) :
    Within R (one mask broadcast pivot lookup) :=
  ⟨collect3_within hR ⟨collect2_within hR ⟨head_within hR,hm⟩ (tail_within (by omega)),hb⟩
    (tail_within (by omega)) hp,hl,head_within hR⟩

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

variable {X : Type} [Primcodable X]
private theorem effective_field {a b : X → Cmd} (ha : Effective ltr a) (hb : Effective ltr b) :
    Effective ltr (fun x => ((clone 1 0 2).join ((a x).join (pack 0))).join (b x)) :=
  ((effective_const ltr (clone 1 0 2)).join (ha.join (effective_const ltr (pack 0)))).join hb

private theorem effective_build {a : X → Cmd} (ha : Effective ltr a) :
    Effective ltr (fun x => (move 0 1 2).join ((give 0 false).join ((a x).join (discard 1)))) :=
  (effective_const ltr (move 0 1 2)).join ((effective_const ltr (give 0 false)).join
    (ha.join (effective_const ltr (discard 1))))

theorem effective_collect2 {a b : X → Cmd} (ha : Effective ltr a) (hb : Effective ltr b) :
    Effective ltr (fun x => collect2 (a x) (b x)) :=
  effective_build (effective_field hb (effective_field ha (effective_const ltr .pass)))

theorem effective_collect3 {a b c : X → Cmd}
    (ha : Effective ltr a) (hb : Effective ltr b) (hc : Effective ltr c) :
    Effective ltr (fun x => collect3 (a x) (b x) (c x)) :=
  effective_build (effective_field hc (effective_field hb (effective_field ha (effective_const ltr .pass))))

theorem effective_one {mask broadcast pivot lookup : X → Cmd}
    (hm : Effective ltr mask) (hb : Effective ltr broadcast) (hp : Effective ltr pivot) (hl : Effective ltr lookup) :
    Effective ltr (fun x => one (mask x) (broadcast x) (pivot x) (lookup x)) :=
  (effective_collect3 ((effective_collect2 ((effective_const ltr (cellCommand 0)).join hm)
    (effective_const ltr tail)).join hb) (effective_const ltr tail) hp).join
    (hl.join (effective_const ltr (cellCommand 0)))

end InterchangeROMRepair.Sweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPivot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single compiled pivot on the occupied spectral field -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress InterchangeBatch InterchangeSpace
  GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

theorem pivot_within (b n j : ℕ) : Within pivotRegs (pivot b n j) :=
  exists_core.choose_spec.choose_spec.choose_spec.choose_spec.1 _

theorem effective_pivot {X : Type} [Primcodable X] {b n j : X → ℕ}
    (hb : Computable b) (hn : Computable n) (hj : Computable j) :
    Effective ltr (fun x => pivot (b x) (n x) (j x)) :=
  effective_pivots exists_core.choose hb hn
    (Computable.list_cons.comp (hj.pair hj) (Computable.const []))

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From three-way comparison marks to the repair ROM mask

A field order can be any permutation of the main comparisons. The committed
bit number for each physical position is an explicit entry in the instruction.
Only a greater-than comparison sets its bit in the little-endian sign mask.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair GeneratorSyntax

theorem primrec_maskValue : Primrec₂ maskValue := by
  apply KernelComputableAddress.primrec_rangeSum (Primrec.list_length.comp Primrec.fst)
  have hpos : Primrec (fun v : (List ℕ × List (Fin 3)) × ℕ => v.1.1.getD v.2 0) := (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hcode : Primrec (fun v : (List ℕ × List (Fin 3)) × ℕ => v.1.2.getD v.2 0) := (Primrec.list_getD (0 : Fin 3)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact (Primrec.nat_mul.comp (Primrec.ite (Primrec.eq.comp hcode (Primrec.const 2))
    (Primrec.const 1) (Primrec.const 0)) (KernelComputableAddress.primrec_pow (Primrec.const 2) hpos)).to₂

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableTagged
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A sign-indexed matrix lookup in one effective two-register command

A tagged bank word is a pair of its sign code and its complete input stripe.
The command contains a table for each possible sign pattern. It accepts each
physical word in the corresponding correction row, independent of all other
payload positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair GeneratorSyntax

variable {X A : Type} [Primcodable X] [Primcodable A]

theorem computable_spelled_tagged {tags : X → List A} {enc : X → A → Tree}
    {t : X → A → List (Tree × Tree)} (ht : Computable tags)
    (he : Computable₂ fun x a => spelling (enc x a))
    (hm : Computable₂ fun x a => spelledTable (t x a)) :
    Computable fun x => spelledTable (tagged (tags x) (enc x) (t x)) := by
  let row (v : X × A) (w : List ℕ × List ℕ) := (2 :: spelling (enc v.1 v.2) ++ w.1, w.2)
  have hr : Computable₂ row :=
    (Computable.pair (Computable.list_cons.comp (Computable.const 2) (Computable.list_append.comp
      (he.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
      (Computable.fst.comp Computable.snd))) (Computable.snd.comp Computable.snd)).to₂
  have piece : Computable fun v : X × A => (spelledTable (t v.1 v.2)).map (row v) :=
    computable_map hm hr
  have gen := Primrec.list_flatten.to_comp.comp (computable_map ht piece.to₂)
  apply gen.of_eq
  intro x
  simp [row,spelledTable,tagged,tagRows,List.flatMap_def,Function.comp_def]

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three-way finite table for a spectral sweep

The head of a table key is the address comparison. The remaining two
entries are the ordinary residue and its value at the interchanged address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepTable

open IntegerMultiplication IntegerMultiplication.Code InterchangeROMTable GeneratorSyntax

variable {X : Type} [Primcodable X]

private theorem computable_numerator {p half x y : X → ℕ} {inv : X → Bool} {tag : X → Fin 3}
    (hp : Computable p) (hh : Computable half) (hi : Computable inv)
    (ht : Computable tag) (hx : Computable x) (hy : Computable y) :
    Computable fun u => numerator (p u) (half u) (inv u) (tag u) (x u) (y u) := by
  have n := Computable.succ.comp hp
  have neg := Primrec.nat_sub.to_comp.comp n (Primrec.nat_mod.to_comp.comp hx n)
  let dir (v : Fin 3) (b : Fin 3) := decide (v = b)
  have c (b : Fin 3) : Computable fun u => dir (tag u) b :=
    (Primrec.dom_finite (fun v : Fin 3 => dir v b)).to_comp.comp ht
  have src := Computable.cond (c 2) neg hx
  have coeff := Computable.cond hi hh (Computable.const 1)
  have v := Computable.cond (c 1) hx (Primrec.nat_mul.to_comp.comp coeff
    (Primrec.nat_add.to_comp.comp src hy))
  apply v.of_eq
  intro u
  simp [numerator,dir,Bool.cond_eq_ite]

theorem computable_spelled_table {p half : X → ℕ} {inv : X → Bool}
    (hp : Computable p) (hh : Computable half) (hi : Computable inv) :
    Computable fun x => spelledTable (table (p x) (half x) (inv x)) := by
  apply computable_spelled_tagged (enc := fun _ => comparisonMark) (Computable.const _)
    ((Primrec.dom_finite (fun v : Fin 3 => spelling (comparisonMark v))).to_comp.comp Computable.snd).to₂
  let Y := X × Fin 3
  change Computable (fun u : Y => spelledTable (literal (List.range (p u.1 + 1)) 2 numeral fun w =>
    numeralWord [numerator (p u.1) (half u.1) (inv u.1) u.2 (w.getD 0 0) (w.getD 1 0) % (p u.1 + 1)]))
  have hp' : Computable (fun v : Y => p v.1) := hp.comp Computable.fst
  apply computable_spelled_literal (letter := fun _ : Y => numeral)
    (Primrec.list_range.to_comp.comp (Computable.succ.comp hp')) (Computable.const 2)
    (primrec_spelling_numeral.to_comp.comp Computable.snd).to₂
  let A := Y × List ℕ
  have src : Computable (fun u : A => u.1.1) := Computable.fst.comp Computable.fst
  have dig (j : ℕ) : Computable (fun u : A => u.2.getD j 0) :=
    (Primrec.list_getD 0).to_comp.comp Computable.snd (Computable.const j)
  have out := computable_numerator (hp.comp src) (hh.comp src) (hi.comp src)
    (Computable.snd.comp (Computable.fst (α := Y) (β := List ℕ))) (dig 0) (dig 1)
  exact (primrec_spelling_numeralWord.to_comp.comp
    (Computable.list_cons.comp (Primrec.nat_mod.to_comp.comp out (Computable.succ.comp (hp.comp src)))
      (Computable.const []))).to₂

end InterchangeROMRepair.SweepTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepTableLanes
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the three spectral inputs over packed variable-width records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMTable LoomRegisters CommonRegisters Space GeneratorSyntax

theorem lookup_within (p half : ℕ) (inv : Bool) : Within 4 (lookup p half inv) :=
  romPayload_within _ _ _

theorem effective_lookup {X : Type} [Primcodable X] {p half : X → ℕ} {inv : X → Bool}
    (hp : Computable p) (hh : Computable half) (hi : Computable inv) :
    Effective ltr (fun x => lookup (p x) (half x) (inv x)) :=
  effective_romPayload (Computable.const 0) (Computable.const 1) (computable_spelled_table hp hh hi)

end InterchangeROMRepair.SweepTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compiled one-field spectral operation on packed ground-ring records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)
open InterchangeROMTable (numeral)

theorem command_within {mask : Cmd} {R : ℕ} (hm : Within R mask) (b n j p half : ℕ) (inv : Bool) :
    Within (regs R) (command mask b n j p half inv) := by
  apply one_within (by unfold regs; omega)
  · exact RegisterSelect.within_mono (le_max_left ..) _ hm
  · exact RegisterSelect.within_mono (by unfold regs; omega) _ Physical.Broadcast.within
  · exact RegisterSelect.within_mono (by unfold regs; omega) _ (pivot_within b n j)
  · exact RegisterSelect.within_mono (by unfold regs; omega) _ (SweepTable.lookup_within p half inv)

theorem effective_command {X : Type} [Primcodable X] {mask : X → Cmd}
    {b n j p half : X → ℕ} {inv : X → Bool} (hm : Effective ltr mask)
    (hb : Computable b) (hn : Computable n) (hj : Computable j) (hp : Computable p)
    (hh : Computable half) (hi : Computable inv) :
    Effective ltr (fun x => command (mask x) (b x) (n x) (j x) (p x) (half x) (inv x)) :=
  effective_one hm (effective_const ltr Physical.Broadcast.command)
    (effective_pivot hb hn hj) (SweepTable.effective_lookup hp hh hi)

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed forward and reverse sweeps on both auxiliary check banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM GeneratorSyntax InterchangeSpectralRequest InterchangeSpectralFibre

open Physical (Positions directions Allowance Bank sweep)

theorem compile_within {R : ℕ} (hr : 3 ≤ R) (a m l s : ℕ) (inv : Bool) (child : ℕ → Cmd)
    (hc : ∀ j, Within R (child j)) : Within R (compile a m l s inv child) :=
  fields_within hr _ child hc _

theorem effective_compile {T : Type} [Primcodable T] {a m l s : T → ℕ} {inv : T → Bool}
    {child : T → ℕ → Cmd} (ha : Computable a) (hm : Computable m) (hl : Computable l) (hs : Computable s)
    (hi : Computable inv) (hc : Effective ltr (fun v : T × ℕ => child v.1 v.2)) :
    Effective ltr (fun t => compile (a t) (m t) (l t) (s t) (inv t) (child t)) := by
  apply effective_fields (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Primrec.nat_mul.to_comp.comp hl hs)) hc
  have hjs := computable_map (Primrec.list_range.to_comp.comp hm) (Primrec.nat_add.to_comp.comp (ha.comp Computable.fst) Computable.snd).to₂
  simpa only [slots,Bool.cond_eq_ite] using Computable.cond hi (Primrec.list_reverse.to_comp.comp hjs) hjs

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identifying padded physical rows with the outer cubic bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeROMTable NearSquareRoot.InterchangeROMRepair NearSquareRoot.InterchangeROMRepair.Physical

open _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift (stripe_render)

/-- The label-major, lane-minor packet is exactly the padded bank's single
natural ordinal. Any transformation of keys acts inside every such lane. -/
theorem bank_wires {K D : Type} {p l n : ℕ} (rows : Series K) (pay : Series D)
    (v : Fin (l*n) → K → Tree)
    (good : ∀ u i, ∃ digits : D → ZMod (p+1), v u i = stripe pay (fun j => numeral (digits j).val)) :
    ∃ x : Bank (ZMod (p+1)) (Fin l) (K × D) (Fin n), ∀ σ : K → K,
      Task.forest id (LocalTable.Lift.bank rows (fun _ => pay) (fun i j => (i,j))
        (fun m z k => x m (σ z.1,z.2) k)) =
      stripe (Series.natural (l*n)) (fun u => stripe rows (fun i => v u (σ i))) := by
  choose digits enc using good
  let x (i : Fin l) (z : K × D) (k : Fin n) := digits (finProdFinEquiv (i,k)) z.1 z.2
  refine ⟨x,fun σ => ?_⟩
  rw [LocalTable.Lift.bank,stripe_render]
  apply congrArg (stripe _)
  funext u
  apply congrArg (stripe _)
  funext i
  change stripe pay (fun j => numeral (digits (finProdFinEquiv
    ((finProdFinEquiv.symm u).1,(finProdFinEquiv.symm u).2)) (σ i) j).val) = _
  rw [Prod.mk.eta,Equiv.apply_symm_apply,← enc]

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry of the physical small-row bank and the full reserve ledger -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeFrame NearSquareRoot.InterchangeROMExpose

theorem grouped_counts (i : Input) (W : ℕ) (hW : 3≤W) (hw : W ≤ i.b) :
    3*(groupedRows i W).count ≤ 2*i.req.rows.count ∧
    i.b*(groupedRows i W).count = BatchRows.groups i.b W*i.req.rows.count := by
  have same : (rowsAt i i.b).count=i.req.rows.count := (row_counts i).2.2
  rw [← same]
  exact ⟨(Nat.mul_le_mul_right _ hW).trans
    (BatchFrame.row_volume (ord i) (axisP i) (axisG i) (axisB i) (axisF i) (by omega) hw ()),
    BatchFrame.row_volume_exact (ord i) (axisP i) (axisG i) (axisB i) (axisF i) W ()⟩

/-- Assemble the exact multiplicity and mass of the two concrete ledgers. -/
theorem step_account (i : Input) (W C A : ℕ) (hW : 3≤W) (hw : W ≤ i.b) (valid : Request i.b → Prop)
    (small full : List (Request i.b)) (sm : small.length ≤ C) (fu : full.length ≤ A)
    (hs : ∀ q ∈ small, valid q ∧ q.width=f i ∧ q.recordWidth=i.req.recordWidth ∧
      q.rows.count=(groupedRows i W).count)
    (hf : ∀ q ∈ full, valid q ∧ q.width=f i ∧ q.recordWidth=i.req.recordWidth ∧
      q.rows.count=i.req.rows.count) :
    stepAccount valid i.n (((C*BatchRows.groups i.b W:ℕ):ℝ)/i.b+A) i.req (small++full) ∧
    ∀ q∈small, 3*q.rows.count ≤ 2*i.req.rows.count := by
  obtain ⟨shrink,ratio⟩ := grouped_counts i W hW hw
  let spec (_ : Unit) (q : Request i.b) := valid q ∧ q.width = f i ∧ q.recordWidth = i.req.recordWidth
  have one : Phase spec (fun _ => (groupedRows i W).count) C () small :=
    ⟨sm,fun q h => ⟨⟨(hs q h).1,(hs q h).2.1,(hs q h).2.2.1⟩,(hs q h).2.2.2⟩⟩
  have two : Phase spec (fun _ => i.req.rows.count) A () full :=
    ⟨fu,fun q h => ⟨⟨(hf q h).1,(hf q h).2.1,(hf q h).2.2.1⟩,(hf q h).2.2.2⟩⟩
  obtain ⟨closed,paid⟩ := merge_ledgers (b:=i.b) (by have := i.radix; omega)
    (fun _ => by omega) (fun _ => ratio.le) () small full one two
  exact ⟨⟨fun q h => ⟨(closed q h).1.1,(closed q h).1.2.1,(closed q h).1.2.2,(closed q h).2⟩,paid⟩,
    fun q h => (hs q h).2.2.2.symm ▸ shrink⟩

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterSequence
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composition of native stages under one literal recursive binder -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRecursion
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.Space NearSquareRoot.InterchangeSpace NearSquareRoot.InterchangeROM

variable {X : Type} {job : Job X} {parent c d : Cmd} {s f s' f' : List X}
    {u v z : Tree} {w w' p p' r r' : ℕ}

private theorem peak_append (g : X → ℕ) (xs ys : List X) :
    childPeak g (xs ++ ys) = max (childPeak g xs) (childPeak g ys) := by
  induction xs with
  | nil => simp [childPeak]
  | cons x xs ih => change max (g x) (childPeak g (xs ++ ys)) = max (max (g x) (childPeak g xs)) _
                    rw [ih,max_assoc]

/-- Each concrete call is charged once. A join adds a pending return only
during its first component; the small and full ledgers stay distinct. -/
theorem At.sequence (one : At parent c job s f u v w p r)
    (two : At parent d job s' f' v z w' p' r') :
    At parent (c.join d) job (s++s') (f++f') u z (w+w'+2) (max p p') (max (r+1) r') := by
  intro env t a k children deck base live
  have first := one env t a k (fun y hy => children y (by simpa only [List.mem_append] using
    (show (y ∈ s ∨ y ∈ s') ∨ y ∈ f ∨ y ∈ f' from
      (List.mem_append.mp hy).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))))) deck base live
  have second := two env t a k (fun y hy => children y (by simpa only [List.mem_append] using
    (show (y ∈ s ∨ y ∈ s') ∨ y ∈ f ∨ y ∈ f' from
      (List.mem_append.mp hy).elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))))) deck base live
  simp only [peak_append,List.map_append,List.sum_append] at first second ⊢
  let cap := base+max (w+w'+2+max (childPeak a s) (childPeak a s'))
    (max p p'+max (childPeak a f) (childPeak a f'))
  let depth := max (w+w'+2+max (childPeak k s) (childPeak k s'))
    (max (r+1) r'+max (childPeak k f) (childPeak k f'))
  have left := first.mono le_rfl (show _ ≤ cap by dsimp [cap]; omega) le_rfl
  have right := second.mono le_rfl (show _ ≤ cap by dsimp [cap]; omega)
    (show _ ≤ depth by dsimp [depth]; omega)
  exact (left.join right (by dsimp [depth]; omega)).mono (by omega) le_rfl le_rfl

/-- A local frame-generating step returns before any child. -/
theorem At.local_run (h : ∀ env deck base, DeckCap base deck →
      BoundedFits (parent::env) c (pile 0 u deck) (pile 0 v deck) w (base+w) w) :
    At parent c job [] [] u v w 0 0 := by
  intro env t a k _ deck base live
  simpa only [List.nil_append,List.map_nil,List.sum_nil,childPeak,List.foldr_nil,
    Nat.add_zero,Nat.zero_add,Nat.max_zero] using h env deck base live

/-- A header may be parked around a small-only stage. The child time retains
unit coefficient even when it greatly exceeds the space used by the row bank. -/
theorem At.under_header (h : At parent c job s [] u v w 0 0) (tag : Tree) :
    At parent (underHeader c) job s [] (.fork tag u) (.fork tag v) (w+100*(tag.count+1)) 0 0 := by
  intro env t a k call deck base live
  have sub := h env t a k call (pile 1 tag deck) (base+tag.count) (live.pile 1 tag)
  simp only [List.append_nil,childPeak,List.foldr_nil,Nat.add_zero,Nat.max_zero] at sub ⊢
  let S := (s.foldr (fun q m => max (a q) m) 0)
  let D := (s.foldr (fun q m => max (k q) m) 0)
  let cap := base+(w+100*(tag.count+1)+S)
  let depth := w+100*(tag.count+1)+D
  let startBudget := base+tag.count+(w+S)
  change BoundedFits _ _ _ _ _ startBudget (w+D) at sub
  have start : DeckCap startBudget (pile 0 u (pile 1 tag deck)) := sub.choose_spec.2.start
  have finish : DeckCap startBudget (pile 0 v (pile 1 tag deck)) := sub.choose_spec.2.finish
  rw [pile_comm 0 _ deck 1 _ (by decide)] at start finish
  have input := start.unpile.pile 0 tag
  have output := finish.unpile.pile 0 tag
  have room : startBudget+tag.count+42*tag.count+1 ≤ cap := by dsimp [startBudget,cap]; omega
  have rmove : 42*tag.count+1 ≤ depth := by dsimp [depth]; omega
  have hr : w+D+1 ≤ depth := by dsimp [depth]; omega
  have toWork := BoundedFits.move (i:=0) (j:=1) (u:=2) (by decide) (by decide) tag (parent::env)
    (pile 0 u deck) input (cap:=cap) (by omega) (depth:=42*tag.count) le_rfl
  have restore := BoundedFits.move (i:=1) (j:=0) (u:=2) (by decide) (by decide) tag (parent::env)
    (pile 0 v deck) finish (cap:=cap) (by omega) (depth:=42*tag.count) le_rfl
  rw [pile_comm 1 _ deck 0 _ (by decide)] at toWork restore
  have packRun := BoundedFits.pack tag v deck 0 (parent::env) (depth:=depth)
    (output.coverFork.mono (by omega : _ ≤ cap))
  have middle := sub.mono le_rfl (by omega : startBudget ≤ cap) le_rfl
  have joined := toWork.join (middle.join (restore.join packRun rmove) hr) rmove
  exact (BoundedFits.pair (c:=fun _ => .pass) joined (input.coverFork.mono (by omega))
    (by omega)).mono (by omega) le_rfl le_rfl

end InterchangeROMRecursion

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStars
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal full-row reserve program

Both reserve strips use one generated pivot-header forest. At recursive
entry the parent keeps only the remaining headers and one pending return.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStars

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Port
  IntegerMultiplication.Loom CommonRegisters RegisterWitness GeneratorSyntax
  InterchangeAddress InterchangeROMAddress InterchangeROMRecursion InterchangeBatch InterchangeSpace Space

theorem registers : ∃ R, ∀ b a m, Within R (command b a m) := by
  obtain ⟨R,_,_,hr,_⟩ := exists_core.choose_spec
  exact ⟨R,fun b a m => hr (spec b a m)⟩

theorem effective {X : Type} [Primcodable X] {b a m : X → ℕ}
    (hb : Computable b) (ha : Computable a) (hm : Computable m) :
    Effective ltr fun x => command (b x) (a x) (m x) := by
  have off := Primrec.nat_add.to_comp.comp ha hm
  have len := Primrec.nat_add.to_comp.comp off ha
  have seq := Primrec.list_range.to_comp.comp ha
  have t : Computable fun v : X × ℕ => a v.1 + m v.1 + v.2 :=
    Primrec.nat_add.to_comp.comp (off.comp .fst) .snd
  exact effective_pivots core hb len (Primrec.list_append.to_comp.comp
    (computable_map seq (Computable.snd.pair Computable.snd)) (computable_map seq (t.pair t)))

theorem metadata_reserves (b a m : ℕ) :
    metadata b (Equiv.refl (S a m)) (OuterReserves.pairs a m) = spec b a m := by
  rw [metadata_eq]
  congr 1
  apply List.ext_getElem
  · simp [ranks,OuterReserves.pairs_length]; omega
  · intro i hi hj
    by_cases lt : i<a
    · simp [OuterReserves.pairs,OuterReserves.ranks,OuterReserves.first,ranks,lt, List.getElem_append_left]
      rfl
    · simp [OuterReserves.pairs,OuterReserves.ranks,OuterReserves.last,ranks,List.getElem_append_right,
        Nat.le_of_not_gt lt]
      rfl

private theorem chain_counts {b : ℕ} {x y : Tree} {qs : List (Request b)}
    (c : Chain Request.payload (Request.job b).reply x qs y) :
    y.count=x.count ∧ ∀ q∈qs, q.payload.count=x.count := by
  induction c with
  | nil => exact ⟨rfl,by simp⟩
  | @cons q qs z c ih =>
    have same := InterchangeROMExpose.request_reply_count q
    refine ⟨ih.1.trans same,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | later
    · rfl
    · exact (ih.2 u later).trans same

/-- Native code for exactly the diagonal reserve pivots, for any spectator
layout. Every emitted payload consists of unchanged original records. -/
theorem run : ∃ K d : ℕ, ∀ {b a m f : ℕ} [NeZero b] (P G B : Tape)
    (l : ℕ) (v : Keys P G B (S a m) (Block b f) → Tree) (good : Tree → Prop) (_ : ∀ k, good (v k)),
    let physical := arrays (Equiv.refl (S a m)) (line b f) P G B
    let h := header f P G B
    let src := stripe physical v
    let dst := stripe physical (v ∘ OuterReserves.swapOuter)
    ∃ qs : List (Request b), qs.length = 2*a ∧
      (∀ q∈qs, (q.width=f ∧ q.rows.count=physical.count ∧ q.recordWidth=l) ∧
        (∀ k, good (q.contents k)) ∧ inherited b P G B q) ∧
      ∀ parent, At parent (command b a m) (Request.job b) [] qs (.fork (send h) src) dst
        (src.count + admin b a m h K d) (headers Request.header qs).count 1 := by
  obtain ⟨_,K,d,_,prep⟩ := exists_core.choose_spec
  refine ⟨K,d,?_⟩
  intro b a m f nz P G B l v good hv
  let ord := Equiv.refl (S a m)
  let physical := arrays ord (line b f) P G B
  let h := header f P G B
  let sp := spec b a m
  let src := stripe physical v
  let dst := stripe physical (v ∘ OuterReserves.swapOuter)
  obtain ⟨all,ct,typed,tag,wire⟩ := InterchangeROMAddress.pivot_schedule ord
    (fun _ : Unit => P) (fun _ => G) (fun _ => B) (fun _ => f) (fun _ => l) (fun _ => good)
    (OuterReserves.pairs a m) (fun _ => v) (fun _ => hv)
  let qs := all ()
  have len : qs.length=2*a := (ct ()).trans (OuterReserves.pairs_length a m)
  have tagEq : send (plan (sp,h)) = headers Request.header qs := by
    simpa only [sp,h,ord,metadata_reserves] using tag ()
  have action : v ∘ (recreation ord P G B f (pivotOps b (OuterReserves.pairs a m))
      (pivotOps_legal _ _ _)).symm = v ∘ OuterReserves.swapOuter :=
    funext fun k => congrArg v (OuterReserves.recreation_outer a m b f P G B k)
  have linked : Chain Request.payload (Request.job b).reply src qs dst := by
    simpa only [layoutRows,action] using wire ()
  have eqs := chain_counts linked
  refine ⟨qs,len,fun q hq => ?_,?_⟩
  · obtain ⟨⟨sizes,r⟩,inheritance⟩ := typed () q hq
    exact ⟨sizes,r,inheritance⟩
  · intro parent env price data depth child deck base hc
    simp only [List.nil_append] at child ⊢
    have ready := InterchangeROMAddress.run core K d prep sp h Request.header Request.payload
      (Request.job b).reply price data depth parent env src.count tagEq linked
      (fun q hq => (eqs.2 q hq).le) eqs.1.le child deck base hc
    let H := (headers Request.header qs).count
    let T := headerTime sp h K d
    have Hsize : size (plan (sp,h)) = H := congrArg Tree.count tagEq
    change BoundedFits _ _ _ _ (T + (((qs.map price).sum+qs.length)+110*(H+1))+2)
      (base+max (size h+src.count+1+T) (dataSpace src.count H (childPeak data qs)))
      (max (T+1) (returnSpace H (childPeak depth qs))) at ready
    let W := src.count+admin b a m h K d
    change BoundedFits _ _ _ _ (W+(qs.map price).sum) (base+max (W+0) (H+childPeak data qs))
      (max (W+0) (1+childPeak depth qs))
    have fee : W = src.count+T+110*(H+1)+2*a+size h+4 := by
      dsimp only [W,admin]
      rw [show size (plan (spec b a m,h)) = H from Hsize]
      dsimp only [T,sp]
      omega
    apply ready.mono
    · omega
    · unfold dataSpace
      omega
    · unfold returnSpace
      omega

end InterchangeROMStars

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStarsNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instDecidablePredCoefficientsGood _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Full-volume reserve calls on the ordinary exposed request rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStars

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Port
  IntegerMultiplication.Loom InterchangeAddress InterchangeROMAddress InterchangeROMRecursion
  InterchangeSpectralFibre InterchangeROMExpose InterchangeBatch

private theorem park_le {b a : ℕ} (hb : 2≤b) (q : Request b) (qs : List (Request b))
    (len : qs.length=2*a) (valid : ∀ x∈qs, x.Admissible ∧ x.rows.count=q.rows.count) :
    (headers Request.header qs).count ≤ ((2*a)*(2*b+9)+1)*(Nat.log 2 q.recordVolume+1) := by
  let L := Nat.log 2 q.recordVolume+1
  have logs : Nat.log 2 q.rows.count +1 ≤ L := Nat.succ_le_succ (Nat.log_mono_right q.rows_le_recordVolume)
  have h := Request.headers_count_log qs q.rows.count hb valid
  rw [len] at h
  have inner : (2*b+8)*(Nat.log 2 q.rows.count+1)+1 ≤ (2*b+9)*L := calc
    _ ≤ (2*b+8)*L + L := Nat.add_le_add (Nat.mul_le_mul_left _ logs) (by dsimp [L]; omega)
    _ = _ := by ring
  calc
    _ ≤ (2*a)*((2*b+9)*L)+1 := h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ inner) _)
    _ ≤ (2*a)*((2*b+9)*L)+L := Nat.add_le_add_left (by dsimp [L]; omega) _
    _ = _ := by ring

/-- Every child preserves the exact number and width of records. Payload
validity transports directly from the original request. The only full-row
recursive space charge is its logarithmic forest of child headers. -/
theorem run_native : ∃ K d : ℕ, ∀ {b a m : ℕ} (q : Request b) (hb : 2≤b) (hn : 0<a+m+a)
    (hw : a+m+a < q.width) (ok : q.Admissible)
    (good : Tree → Prop) (_ : ∀ k, good (q.contents k)),
    let i := frame a m q hb hn hw ok
    let src := afterMain a m q hb hn hw ok
    let h := centerHeader i
    ∃ qs : List (Request b), qs.length=2*a ∧
      (∀ x∈qs, x.Admissible ∧ x.width = Request.lanes (a+m+a) q.width ∧
        x.recordWidth=q.recordWidth ∧ x.rows.count=q.rows.count ∧ ∀ k, good (x.contents k)) ∧
      (headers Request.header qs).count ≤ ((2*a)*(2*b+9)+1)*(Nat.log 2 q.recordVolume+1) ∧
      ∀ parent, At parent (command b a m) (Request.job b) [] qs (.fork (send h) src)
        ((Request.job b).reply q) (q.payload.count + admin b a m h K d)
        (headers Request.header qs).count 1 := by
  obtain ⟨K,d,code⟩ := run
  refine ⟨K,d,?_⟩
  intro b a m q hb hn hw ok good hg
  let : NeZero b := ⟨by omega⟩
  let i := frame a m q hb hn hw ok
  let rows := centerRows i
  let v := centerValues i
  let val := v ∘ swapMain (OuterReserves.main a m)
  let P := InterchangeFrame.pre b 1 q.before
  let G := InterchangeFrame.gap b 1 (rem i) q.between
  let B := InterchangeFrame.post b (rem i) q.after_
  have good' (x) : good (val x) := hg _
  obtain ⟨qs,len,shape,physical⟩ := code (a:=a) (m:=m) (f:=f i) P G B q.recordWidth val good good'
  have rowEq : rows.count=q.rows.count := (row_counts i).2.2
  have valid (x) (hx : x∈qs) : x.Admissible ∧ x.width = Request.lanes (a+m+a) q.width ∧
      x.recordWidth=q.recordWidth ∧ x.rows.count=q.rows.count ∧ ∀ k, good (x.contents k) := by
    obtain ⟨⟨width,N,l⟩,cells,inh⟩ := shape x hx
    exact ⟨Request.admissible_inherited hb (Request.admissible_center 1 (rem i) hb ok) inh,width,l,N.trans rowEq,cells⟩
  refine ⟨qs,len,valid,park_le hb q qs len (fun x hx => ⟨(valid _ hx).1,(valid _ hx).2.2.2.1⟩),?_⟩
  intro parent
  have dst : stripe rows (val ∘ OuterReserves.swapOuter) = (Request.job b).reply q := by
    apply Eq.trans _ (center_reply i)
    apply congrArg (stripe rows)
    exact funext fun x => congrArg v (OuterReserves.complete x).1
  have src : (stripe rows val).count = q.payload.count := by
    let σ := swapMain (OuterReserves.main a m) (P:=P) (G:=G) (B:=B) (b:=b) (f:=f i)
    have inv : Function.Involutive σ := by
      intro x
      rcases x with ⟨p,u,g,w,s⟩
      simp only [σ,swapMain,Prod.mk.injEq,true_and,and_true]
      constructor <;> funext j <;> by_cases h : j∈Set.range (OuterReserves.main a m) <;> simp [h]
    let e : Equiv.Perm _ := ⟨σ,σ,inv,inv⟩
    exact (Controlled.stripe_count_perm rows e v).trans (data_counts i).2.2.2.2.1
  have p := physical parent
  change At _ _ _ _ _ _ (stripe rows (val ∘ OuterReserves.swapOuter))
    ((stripe rows val).count+_) _ _ at p
  rw [dst,src] at p
  exact p

end InterchangeROMStars

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStarsPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform polynomial for the full-volume batch prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStars

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Port
  IntegerMultiplication.Loom InterchangeAddress InterchangeROMAddress InterchangeROMRecursion
  InterchangeROMExpose

private theorem cuts_size (n : ℕ) (xs : List (ℕ × ℕ))
    (h : ∀ p∈xs, p.1≤n ∧ p.2≤n) :
    size (numericSpec 0 n xs).2 ≤ xs.length*(8*n+8)+1 := by
  induction xs with
  | nil => simp [numericSpec,size_nil]
  | cons p ps ih =>
    have left := h p List.mem_cons_self
    have rest := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    rcases p with ⟨x,y⟩
    simp only [numericSpec,List.map_cons,List.length_cons,size_cons,size_prod,
      size_tally,tally_length,Nat.add_mul,Nat.one_mul] at *
    omega

theorem spec_size (b a m : ℕ) : size (spec b a m) ≤ 2*b+3+(2*a)*(8*(a+m+a)+8) := by
  let n := a+m+a
  have h := cuts_size n (ranks a m) (fun p hp => by
    rcases List.mem_append.mp hp with h | h
    all_goals obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    all_goals simp only [List.mem_range] at hx
    all_goals dsimp only [n]; omega)
  have e : (ranks a m).length=2*a := by simp [ranks]; omega
  rw [e] at h
  dsimp only [n] at h
  change size (tally b) + size (numericSpec 0 (a+m+a) (ranks a m)).2 + 1 ≤ _
  rw [size_tally,tally_length]
  omega

private theorem admin_all (K d : ℕ) :
    Dom scale (fun x => admin x.2.b x.1.1 x.1.2 (centerHeader x.2) K d) := by
  let p := scale
  have base := Dom.base p
  have a : Dom p (fun x : Config => x.1.1) := base.mono (fun _ => by dsimp [p,scale]; omega)
  have m : Dom p (fun x : Config => x.1.2) := base.mono (fun _ => by dsimp [p,scale]; omega)
  have b : Dom p (fun x : Config => x.2.b) := base.mono (fun _ => by dsimp [p,scale]; omega)
  let s (x : Config) := spec x.2.b x.1.1 x.1.2
  have hs : Dom p (fun x => size (s x)) := by
    have two := Dom.const p 2
    have eight := Dom.const p 8
    exact ((((two.mul b).add (Dom.const p 3)).add
      ((two.mul a).mul ((eight.mul ((a.add m).add a)).add eight)))).mono (fun _ => spec_size ..)
  let h (x : Config) := centerHeader x.2
  have header : Dom p (fun x => size (h x)) := by
    obtain ⟨k,C,hw⟩ := InterchangeROMExpose.header_budget
    have t : Dom p (fun x => size (template x.2)) := by
      apply ((Dom.const p 4).mul (base.add (Dom.const p 3))).mono
      intro x
      change (size (tally x.2.b) + size (tally x.2.n) + 1) + x.2.req.header.count + 1 ≤ _
      simp only [size_tally,tally_length]
      dsimp only [p,scale]
      omega
    exact ((Dom.const p C).mul ((t.add (Dom.const p 1)).pow k)).mono
      (fun x => (Nat.le_add_left _ _).trans (hw x.2))
  let input (x : Config) := (s x,h x)
  have whole : Dom p (fun x => size (input x)) := (hs.add header).add (Dom.const p 1)
  have result := (plan_poly.length.map input).sub whole
  have clock := (((Dom.const p 5).mul hs).add ((Dom.const p K).mul ((whole.add (Dom.const p 1)).pow d))).add
    (Dom.const p 20)
  have fee := clock.add ((Dom.const p 110).mul (result.add (Dom.const p 1)))
  exact (((fee.add ((Dom.const p 2).mul a)).add header).add (Dom.const p 4))

/-- The exponent is independent of the reserve lengths, radix, and request.
The remaining coefficient is a computable polynomial in the finite template
parameters once the two fixed command constants have been chosen. -/
theorem admin_bound (K d : ℕ) : ∃ k C : ℕ, ∀ a m (i : Input),
    admin i.b a m (centerHeader i) K d ≤
      (C*(a+m+i.b+i.n+1)^k)*(i.req.header.count+1)^k := by
  obtain ⟨k,C,h⟩ := admin_all K d
  refine ⟨k,C,fun a m i => ?_⟩
  have eq := h ((a,m),i)
  apply eq.trans
  simp only [scale]
  rw [Nat.mul_assoc,← Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

/-- A payload whose every record has the indicated physical size fits in
the ordinary volume, with the same exponent as the header work. -/
theorem local_price {b : ℕ} (r : Request b) (hb : 2≤b) (ok : r.Admissible)
    (k A C t : ℕ) (cells : ∀ j, (r.contents j).count≤A*(r.recordWidth+1))
    (adminCost : t ≤ C*(r.header.count+1)^k) :
    r.payload.count+t ≤ (A+C+3)*(localMass r k+1) := by
  have N : 0 < r.rows.count := (Nat.pow_pos (a:=2) (by decide)).trans_le (r.pow_digits_le hb ok)
  have power : 1 ≤ (r.header.count+1)^k := Nat.one_le_pow _ _ (by omega)
  have raw := stripe_size r.rows r.contents _ cells
  change r.payload.count ≤ _ at raw
  let p := (r.header.count+1)^k
  have hpow : p ≤ localMass r k := calc
    p ≤ r.recordWidth+p := Nat.le_add_left _ _
    _ ≤ localMass r k := Nat.le_mul_of_pos_left _ N
  have hN : r.rows.count ≤ localMass r k := Nat.le_mul_of_pos_right _ (by omega)
  have vol : r.rows.count*(r.recordWidth+1) ≤ localMass r k :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left power _)
  have payloadBound : r.rows.count*(A*(r.recordWidth+1)) ≤ A*localMass r k := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ vol
  have fee := adminCost.trans (Nat.mul_le_mul_left C hpow)
  rw [Nat.mul_add,Nat.mul_one] at raw
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

end InterchangeROMStars

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStarsStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Priced reserve stage for the recursive native request controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStars

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom InterchangeAddress InterchangeROMAddress InterchangeROMRecursion
  InterchangeROMExpose InterchangeBatch

/-- A uniform degree and fixed numerical constant suffice for every reserve
template. Each record has physical size at most `cell*(recordWidth+1)`.
The two resource caps adjacent to a full child are independent of that size. -/
theorem run_priced : ∃ k C : ℕ, ∀ {b a m : ℕ} (q : Request b) (hb : 2≤b) (hn : 0<a+m+a)
    (hw : a+m+a < q.width) (ok : q.Admissible)
    (good : Tree → Prop) (_ : ∀ j, good (q.contents j))
    (cell : ℕ) (_ : ∀ j, (q.contents j).count ≤ cell*(q.recordWidth+1)),
    let i := frame a m q hb hn hw ok
    let src := afterMain a m q hb hn hw ok
    let h := centerHeader i
    ∃ qs : List (Request b), qs.length=2*a ∧
      (∀ x∈qs, x.Admissible ∧ x.width = Request.lanes (a+m+a) q.width ∧
        x.recordWidth=q.recordWidth ∧ x.rows.count=q.rows.count ∧ ∀ j, good (x.contents j)) ∧
      ∀ parent, At parent (command b a m) (Request.job b) [] qs (.fork (send h) src)
        ((Request.job b).reply q) (coefficient C k b a m cell*(localMass q k+1))
        (reserve b a*(Nat.log 2 q.recordVolume+1)) 1 := by
  obtain ⟨K,e,run⟩ := run_native
  obtain ⟨k,C,estimate⟩ := admin_bound K e
  refine ⟨k,C,?_⟩
  intro b a m q hb hn hw ok good hg cell hcell
  obtain ⟨qs,len,valid,park,physical⟩ := run q hb hn hw ok good hg
  refine ⟨qs,len,valid,fun parent => ?_⟩
  apply (physical parent).mono _ park le_rfl
  exact local_price q hb ok k cell _ _ hcell (estimate a m (frame a m q hb hn hw ok))

end InterchangeROMStars

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native command for banking, the cubic main swap, and the outer reserve swaps
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Port IntegerMultiplication.Loom
  NearSquareRoot.InterchangeROMRecursion NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeROMExpose NearSquareRoot.InterchangeROMRepair NearSquareRoot.InterchangeROMRepair.Physical
  NearSquareRoot.InterchangeROMTable NearSquareRoot.InterchangeSpectralFibre

/-- For an actual parent, decode all its padded native row records at once.
Applying a key permutation to the field tensor recovers the same physical
rows with that permutation inside each label and lane. -/
theorem tensor_input (i : Input) (p l n : ℕ) (ok : Packed (@value (p+1)) i.req) :
    ∃ x : tensor i p l n, ∀ σ, cubic i (permute x σ) =
      .fork (send (groupedHeader i (l*n))) (stream i (l*n) σ) := by
  obtain ⟨x,hx⟩ := bank_wires (p:=p) (l:=l) (n:=n) (groupedRows i (l*n))
    (Series.natural i.req.recordWidth) (paddedRow i) (fun _ _ => ok.2.2 _)
  exact ⟨x,fun σ => congrArg (Tree.fork (send (groupedHeader i (l*n)))) (hx σ)⟩

theorem effective_stage {T : Type} [Primcodable T] {b a m : T → ℕ} {enter main leave : T → Cmd}
    (hb : Computable b) (ha : Computable a) (hm : Computable m)
    (he : GeneratorSyntax.Effective GeneratorSyntax.ltr enter)
    (hc : GeneratorSyntax.Effective GeneratorSyntax.ltr main)
    (hl : GeneratorSyntax.Effective GeneratorSyntax.ltr leave) :
    GeneratorSyntax.Effective GeneratorSyntax.ltr (fun t => stage (b t) (a t) (m t) (enter t) (main t) (leave t)) :=
  ((he.join (KernelEffectiveFamily.effective_right hc)).join hl).join (InterchangeROMStars.effective hb ha hm)

theorem within_stage {b a m R : ℕ} {enter main leave : Cmd} (hR : 3≤R) (he : CommonRegisters.Within R enter)
    (hc : CommonRegisters.Within R main) (hl : CommonRegisters.Within R leave)
    (hs : CommonRegisters.Within R (InterchangeROMStars.command b a m)) :
    CommonRegisters.Within R (stage b a m enter main leave) :=
  ⟨⟨⟨he,InterchangeROM.underHeader_within hR hc⟩,hl⟩,hs⟩

theorem record_size {p : ℕ} [NeZero p] {t : Tree} {w : ℕ} (h : record (@value p) w t) :
    t.count ≤ (2*p+3)*(w+1) := by
  obtain ⟨v,rfl⟩ := h
  have sz : ∀ j, ((@value p ∘ v) j).count ≤ 2*p+1 := by
    intro j
    change size (tally (v j).val) ≤ _
    rw [size_tally,tally_length]
    have := (v j).val_lt
    omega
  have bound := stripe_size (Series.natural w) _ _ sz
  rw [Series.count_natural] at bound
  exact bound.trans ((Nat.add_le_add (Nat.mul_le_mul_left w (show 2*p+1+1≤2*p+3 by omega))
    (show 1≤2*p+3 by omega)).trans_eq (by ring))

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterBody
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The mixed ledger of the selected native outer stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeROMRecursion NearSquareRoot.InterchangeROMExpose NearSquareRoot.InterchangeSpectralFibre

/-- Fuse two local framing passes, the small-row cubic call ledger, and the
actual full-row reserve command. The complete run obeys the padded-volume
rational factor and uses the chosen literal code under its caller's binder. -/
theorem body : ∃ k A : ℕ, ∀ {b p a m l n : ℕ} (q : Request b) (hb : 2 ≤ b)
    (hn : 0 < a+m+a) (hw : a+m+a < q.width) (_ : 3 ≤ l*n) (_ : l*n ≤ b)
    (ok : Packed (@value (p+1)) q) (parent enter main leave : Cmd) (entry middle exitTime limit : ℕ),
    let i := InterchangeROMStars.frame a m q hb hn hw ok.1
    let tag := send (centerHeader i)
    let header := send (groupedHeader i (l*n))
    let op : key i (l*n) → key i (l*n) := swapMain (OuterReserves.main a m)
    let valid := Packed (b:=b) (@value (p+1))
    let src := Tree.fork tag (centerPayload i)
    let dst := Tree.fork tag (InterchangeROMStars.afterMain a m q hb hn hw ok.1)
    At parent enter (job b) [] [] src (.fork tag (.fork header (stream i (l*n) id))) entry 0 0 →
    (∀ x : tensor i p l n, ∃ sm : List (Request b), sm.length ≤ limit ∧
      (∀ y ∈ sm, valid y ∧ y.width=f i ∧ y.recordWidth=q.recordWidth ∧ y.rows.count=(groupedRows i (l*n)).count) ∧
      At parent main (job b) sm [] (cubic i x) (cubic i (permute x op)) middle 0 0) →
    At parent leave (job b) [] [] (.fork tag (.fork header (stream i (l*n) op))) dst exitTime 0 0 →
    ∃ sm fu : List (Request b),
      stepAccount valid (a+m+a) (((limit*BatchRows.groups b (l*n):ℕ):ℝ)/b+(2*a:ℕ)) q (sm++fu) ∧
      (∀ y∈sm, 3*y.rows.count ≤ 2*q.rows.count) ∧
      At parent (stage b a m enter main leave) (job b) sm fu src ((job b).reply q)
        (entry+(middle+100*(tag.count+1))+2+exitTime+2+
          InterchangeROMStars.coefficient A k b a m (2*(p+1)+3)*(localMass q k+1)+2)
        (InterchangeROMStars.reserve b a*(Nat.log 2 q.recordVolume+1)) 3 := by
  obtain ⟨k,A,stars⟩ := InterchangeROMStars.run_priced
  refine ⟨k,A,?_⟩
  intro b p a m l n q hb hn hw hW smallBank good parent enter main leave entry middle exitTime limit
    i tag header op valid src dst bank compute unbank
  obtain ⟨x,enc⟩ := tensor_input i p l n good
  obtain ⟨sm,countSmall,smallOK,run⟩ := compute x
  obtain ⟨fu,countFull,fullOK,starRun⟩ := stars q hb hn hw good.1 (record (@value (p+1)) q.recordWidth)
    good.2.2 (2*(p+1)+3) (fun j => record_size (good.2.2 j))
  have fullFacts (y : Request b) (hy : y∈fu) :
      valid y ∧ y.width = f i ∧ y.recordWidth = q.recordWidth ∧ y.rows.count=q.rows.count := by
    obtain ⟨ok,width,recw,rows,cells⟩ := fullOK y hy
    refine ⟨⟨ok,by rw [width]; exact lanes_pos hn hw,?_⟩,width,recw,rows⟩
    exact recw.symm ▸ cells
  obtain ⟨paid,shrink⟩ := step_account i (l*n) limit (2*a) hW smallBank valid
    sm fu countSmall countFull.le smallOK fullFacts
  refine ⟨sm,fu,paid,shrink,?_⟩
  have left : cubic i x = .fork header (stream i (l*n) id) := enc id
  have right := enc op
  rw [left,right] at run
  have under := run.under_header tag
  have first := bank.sequence under
  have next := first.sequence unbank
  have all := next.sequence (starRun parent)
  simpa only [stage,List.nil_append,List.append_nil,Nat.max_self,Nat.zero_max, show max (max (max (0+1) 0+1) 0+1) 1 = (3:ℕ) by decide]
    using all

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Size of the header for the center field interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  InterchangeAddress InterchangeFrame InterchangeROMExpose

/-- Collapsing the center lanes to a single field preserves the row count.
Its longer unary width bounds the physical encoding of the center header. -/
theorem center_count (i : Input) :
    (send (centerHeader i)).count ≤ header_coefficient i.b i.n * i.req.rows.count := by
  let P := pre i.b 1 i.req.before
  let G := gap i.b 1 (rem i) i.req.between
  let B := post i.b (rem i) i.req.after_
  let r : Request i.b := ⟨P,G,B,i.n * f i,1,fun _ => .atom false⟩
  have valid : r.Admissible := Request.admissible_center 1 (rem i) i.radix i.valid
  have h := uniform_header_count r i.radix valid
  have fieldCount : (threads (line i.b (f i)) (ord i)).count = (line i.b (i.n * f i)).count := by
    have flat : Nonempty (Adopt (threads (line i.b (f i)) (ord i)) (line i.b (i.n * f i))) := by
      unfold line
      rw [← rack_eq]
      exact ⟨undye (line i.b (f i)) (ord i) (Adopt.same _)⟩
    exact (Classical.choice flat).cost
  have counts : (centerRows i).count = r.rows.count := by
    simp only [centerRows,r,Request.rows,arrays,stock,Loom.Path,Series.count_cart,fieldCount,P,G,B]
  have widthLe : f i ≤ i.n * f i := Nat.le_mul_of_pos_left _ i.slots
  calc
    (send (centerHeader i)).count ≤ r.header.count := by
      change size (tally (f i),shape P,shape G,shape B) ≤ size (tally (i.n*f i),shape P,shape G,shape B)
      simp only [size_prod,size_tally,tally_length]
      omega
    _ ≤ 18 * r.rows.count := h
    _ = _ := by rw [← counts,(row_counts i).2.2]; rfl

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local work of the native outer interchange stage

The bank, the main cubic swap, the inverse bank and the reserve calls may use
different polynomial degrees. Choosing their maximum does not multiply the
coefficient of any recursive call. The enclosing header moves and the three
command joins are charged as local work.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.InterchangeAddress
  NearSquareRoot.InterchangeROMRecursion NearSquareRoot.InterchangeROMExpose

/-- Raise the local polynomial degree while preserving the coefficient. -/
theorem localMass_mono {b : ℕ} (q : Request b) {k j : ℕ} (h : k ≤ j) :
    localMass q k ≤ localMass q j :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by omega : 0 < q.header.count + 1) h) _)

/-- One unit of local mass covers each row even at degree zero. -/
theorem rows_le_localMass {b : ℕ} (q : Request b) (k : ℕ) : q.rows.count ≤ localMass q k := by
  have h := Nat.one_le_pow k (q.header.count + 1) (by omega)
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- Aggregate a composed native sequence, retaining its literal join order and
the exact move-under-header charge. The header bound is measured in parent rows.
This inequality applies directly in the work argument of `At.mono`. -/
theorem stage_work_le {b : ℕ} (q : Request b) (h : Tree)
    {bank core unbank stars B C U S H kb kc ku ks : ℕ}
    (hb : bank ≤ B*(localMass q kb+1)) (hc : core ≤ C*(localMass q kc+1))
    (hu : unbank ≤ U*(localMass q ku+1)) (hs : stars ≤ S*(localMass q ks+1))
    (hh : h.count ≤ H*q.rows.count) :
    bank + (core+100*(h.count+1)) + 2 + unbank + 2 + stars + 2 ≤
      stageRate B C U S H*(localMass q (stageDegree kb kc ku ks)+1) := by
  let k := stageDegree kb kc ku ks
  let M := localMass q k + 1
  have lift {x A j : ℕ} (hx : x ≤ A*(localMass q j+1)) (hj : j ≤ k) : x ≤ A*M :=
    hx.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (localMass_mono q hj)))
  have hb' := lift hb ((Nat.le_max_left kb kc).trans (Nat.le_max_left ..))
  have hc' := lift hc ((Nat.le_max_right kb kc).trans (Nat.le_max_left ..))
  have hu' := lift hu ((Nat.le_max_left ku ks).trans (Nat.le_max_right ..))
  have hs' := lift hs ((Nat.le_max_right ku ks).trans (Nat.le_max_right ..))
  have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have rows : q.rows.count ≤ M := (rows_le_localMass q k).trans (Nat.le_succ _)
  have hh' := hh.trans (Nat.mul_le_mul_left H rows)
  change _ ≤ (B+C+U+S+100*(H+1)+6)*M
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega

/-- The literal clock returned by the native body's composition theorem. Given
the three component bounds for its entry, middle and exit, the cost of both
header moves, every reserve call's local overhead, and all joins is covered by
the computable template coefficient above. -/
theorem body_work_le {b a m : ℕ} (q : Request b) (hb : 2 ≤ b) (hn : 0 < a+m+a)
    (hw : a+m+a < q.width) (ok : q.Admissible) (A k p : ℕ)
    {entry middle exitTime B C U kb kc ku : ℕ}
    (he : entry ≤ B*(localMass q kb+1)) (hc : middle ≤ C*(localMass q kc+1))
    (hu : exitTime ≤ U*(localMass q ku+1)) :
    let i := InterchangeROMStars.frame a m q hb hn hw ok
    let tag := send (centerHeader i)
    entry+(middle+100*(tag.count+1))+2+exitTime+2+
      InterchangeROMStars.coefficient A k b a m (2*(p+1)+3)*(localMass q k+1)+2 ≤
      bodyRate A k b a m p B C U*(localMass q (stageDegree kb kc ku k)+1) := by
  let i := InterchangeROMStars.frame a m q hb hn hw ok
  exact stage_work_le q (send (centerHeader i)) he hc hu le_rfl (center_count i)

/-- The selected body's polynomial degree is independent of the header
preparation degree. Their two coefficients add at the larger degree. -/
theorem add_work_le {b : ℕ} (q : Request b) {left right A B i j : ℕ}
    (hl : left ≤ A*(localMass q i+1)) (hr : right ≤ B*(localMass q j+1)) :
    left + right ≤ (A+B)*(localMass q (max i j)+1) := by
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (hl.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (localMass_mono q (Nat.le_max_left ..)))))
    (hr.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (localMass_mono q (Nat.le_max_right ..)))))

/-- Price the exact sum emitted by the native front-end wrapper. -/
theorem node_work_le (F : InterchangeROMFront.Core) {b : ℕ} (q : Request b)
    (A k a m p B C U kb kc ku : ℕ) {work : ℕ}
    (hw : work ≤ bodyRate A k b a m p B C U*(localMass q (stageDegree kb kc ku k)+1)) :
    InterchangeROMFront.rate F (p+1) b (a+m+a)*localMass q (F.degree+1) + work ≤
      nodeRate F A k b a m p B C U*(localMass q (max (F.degree+1) (stageDegree kb kc ku k))+1) :=
  add_work_le q (Nat.mul_le_mul_left _ (Nat.le_succ _)) hw

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterCompile
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closing the actual selected controller on the entire native request type -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom NearSquareRoot.Space
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request NearSquareRoot.InterchangeROMExpose
  NearSquareRoot.InterchangeROMRecursion NearSquareRoot.InterchangeSpectralFibre

/-- A single reserve degree works across all templates. For each chosen
template the emitted prelude_, bank, cubic core, inverse bank and reserve
commands give one specified closed program. Its time and both stack bounds
hold on every thick native request, including noninternal widths. -/
theorem compile_native (F : InterchangeROMFront.Core) :
    ∃ k : ℕ, ∀ {b p a m l n : ℕ} (hb : 2 ≤ b) (hm : 1 < m) (_ : 3 ≤ l*n) (_ : l*n ≤ b)
      (α : ℝ) (_ : 0 ≤ α) (limit B C U kb kc ku : ℕ)
      (_ : (((limit*BatchRows.groups b (l*n):ℕ):ℝ)/b+(2*a:ℕ)) < (m:ℝ)^α)
      (enter main leave : Cmd),
      let slots := a+m+a
      let center := stage b a m enter main leave
      let parent := InterchangeROMFrame.node F.cmd center b slots
      let valid := Packed (b:=b) (@value (p+1))
      let degree := max (F.degree+1) (stageDegree kb kc ku k)
      (∀ (q : Request b) (good : valid q) (hw : slots < q.width),
        Components (l:=l) (n:=n) q hb (by omega) hw good parent enter main leave limit B C U kb kc ku) →
      Certified (InterchangeROMFrame.controller F.cmd center b slots)
        (fun x : ThickRequest valid degree => ⌈(x.val.recordVolume:ℝ)*(x.val.width:ℝ)^α⌉₊)
        (fun x => x.val.recordVolume) (fun x => (job b).issue x.val) (fun x => (job b).reply x.val) := by
  obtain ⟨k,A,worker⟩ := body
  refine ⟨k,?_⟩
  intro b p a m l n hb hm hW under α hα limit B C U kb kc ku contract enter main leave slots center parent valid degree pieces
  let θ : ℝ := ((limit*BatchRows.groups b (l*n):ℕ):ℝ)/b+(2*a:ℕ)
  let frontRate := InterchangeROMFront.rate F (p+1) b slots
  let rate := nodeRate F A k b a m p B C U + frontRate
  let H := InterchangeROMStars.reserve b a + 3
  let park (q : Request b) := H*(Nat.log 2 q.recordVolume+1)
  have hn : 0 < slots := by dsimp [slots]; omega
  have one (q : Request b) (good : valid q) :
      ∃ sm fu : List (Request b), stepAccount valid slots θ q (sm++fu) ∧
      (∀ y∈sm, 3*y.rows.count ≤ 2*q.rows.count) ∧
      At parent parent (job b) sm fu ((job b).issue q) ((job b).reply q)
        (rate*(localMass q degree+1)) (park q) (park q) := by
    let input : InterchangeROMFront.Input := ⟨b,slots,q,hb,hn,good.1⟩
    by_cases internal : slots < q.width
    · have parts := pieces q good internal
      obtain ⟨sm,fu,ledger,shrink,raw⟩ := worker q hb hn internal hW under good parent enter main leave
        (B*(localMass q kb+1)) (C*(localMass q kc+1)) (U*(localMass q ku+1)) limit parts.1 parts.2.1 parts.2.2
      refine ⟨sm,fu,ledger,shrink,?_⟩
      have test : input.stage := internal
      have insideFee := body_work_le q hb hn internal good.1 A k p (le_refl (B*(localMass q kb+1)))
        (le_refl (C*(localMass q kc+1))) (le_refl (U*(localMass q ku+1)))
      have chosen : At parent (bif decide input.stage then center else .pass) (job b)
          sm fu input.middle ((job b).reply q)
          (bodyRate A k b a m p B C U*(localMass q (stageDegree kb kc ku k)+1))
          (InterchangeROMStars.reserve b a*(Nat.log 2 q.recordVolume+1)) 3 := by
        have middle : input.middle = .fork
            (send (centerHeader (InterchangeROMStars.frame a m q hb hn internal good.1)))
            (centerPayload (InterchangeROMStars.frame a m q hb hn internal good.1)) := by
          unfold InterchangeROMFront.Input.middle
          split
          · rfl
          · contradiction
        rw [show (bif decide input.stage then center else .pass) = center by simp [test],middle]
        exact raw.mono insideFee le_rfl le_rfl
      have cost := node_work_le F q A k a m p B C U kb kc ku
        (le_refl (bodyRate A k b a m p B C U*(localMass q (stageDegree kb kc ku k)+1)))
      apply (F.node (p+1) input center sm fu good _ _ _ chosen).mono
      · exact cost.trans (Nat.mul_le_mul_right _ (by dsimp [rate]; omega))
      · exact Nat.mul_le_mul_right _ (by dsimp [H]; omega)
      · exact (show 3 ≤ H by dsimp [H]; omega).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    · have test : ¬ input.stage := internal
      let work := input.middle.count+1
      have pass : At parent .pass (job b) [] [] input.middle input.middle work 0 0 := by
        apply At.local_run
        intro env deck base live
        exact (BoundedFits.pass (env:=parent::env) (depth:=work)
          ((live.pile 0 input.middle).mono (by dsimp [work]; omega : _ ≤ base+work))).mono (by dsimp [work]; omega) le_rfl le_rfl
      have chosen : At parent (bif decide input.stage then center else .pass) (job b) [] [] input.middle
          ((job b).reply q) work 0 0 := by
        simpa [InterchangeROMFront.Input.middle,test] using pass
      refine ⟨[],[],⟨by simp,by dsimp [θ]; simp only [List.map_nil,List.sum_nil] <;> positivity⟩,
        by simp,?_⟩
      have size := InterchangeROMFront.rate_bound F (p+1) input good
      change _ + input.middle.count + 20 ≤ frontRate*localMass q (F.degree+1) at size
      have fee : work ≤ frontRate*(localMass q (F.degree+1)+1) :=
        (show work ≤ frontRate*localMass q (F.degree+1) by dsimp only [work]; omega).trans
          (Nat.mul_le_mul_left _ (Nat.le_succ _))
      have setup := Nat.mul_le_mul_left frontRate (Nat.le_succ (localMass q (F.degree+1)))
      have bound := Nat.add_le_add setup fee
      have fees : frontRate+frontRate ≤ rate := by
        dsimp only [rate,nodeRate,frontRate,slots]
        omega
      apply (F.node (p+1) input center [] [] good _ _ _ chosen).mono _ (Nat.zero_le _) (Nat.zero_le _)
      rw [← Nat.add_mul] at bound
      exact bound.trans (Nat.mul_le_mul fees (Nat.succ_le_succ (localMass_mono q (show F.degree+1 ≤ degree from le_max_left ..))))
  choose sm fu facts using fun x : Subtype valid => one x.val x.property
  exact close_native hb hm (by dsimp [slots]; omega) F.cmd center hα contract valid (fun _ h => h.1) (fun _ h => h.2.1)
    degree rate H sm fu (fun x => (facts x).1) (fun x => (facts x).2.1) (fun x => (facts x).2.2)

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableCorrectionEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective control generation for the complete four-slot correction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication InterchangeROMRepair GeneratorSyntax
variable {X : Type} [Primcodable X]

private theorem bitNat {b : X → Bool} (h : Computable b) : Computable fun x => (b x).toNat := by
  apply (Computable.cond h (Computable.const 1) (Computable.const 0)).of_eq
  intro x
  cases b x <;> rfl

private theorem computable_checkEntry {p s m z : X → ℕ} {t : X → Raw.Tape} {u v : X → CheckIndex}
    (hp : Computable p) (hs : Computable s) (hm : Computable m) (hz : Computable z)
    (ht : Computable t) (hu : Computable u) (hv : Computable v) :
    Computable fun x => checkEntry (p x) (s x) (m x) (z x) (t x) (u x) (v x) := by
  let add := Primrec.nat_add.to_comp
  let mul := Primrec.nat_mul.to_comp
  have key : Computable (fun x => correctSlot (m x) (z x) (u x).1 (v x).1) :=
    add.comp (add.comp (add.comp (add.comp (Computable.const 3) hm) (mul.comp (Computable.const 4) hz))
      (mul.comp (Computable.const 2) (bitNat (Computable.fst.comp hu)))) (bitNat (Computable.fst.comp hv))
  have blob := (Primrec.list_getD ([] : List ℕ)).to_comp.comp ht key
  have ix := add.comp (mul.comp (Computable.snd.comp (Computable.snd.comp hu)) hs)
    (Computable.snd.comp (Computable.snd.comp hv))
  have residue := Primrec.nat_mod.to_comp.comp ((Primrec.list_getD 0).to_comp.comp blob ix) (Computable.succ.comp hp)
  have test := Primrec.eq.decide.to_comp.comp (Computable.fst.comp (Computable.snd.comp hu))
    (Computable.fst.comp (Computable.snd.comp hv))
  exact (Computable.cond test residue (Computable.const 0)).of_eq fun x => by
    simp [checkEntry,Raw.atSlot,Raw.read]

private theorem computable_checkRows {p s m z : X → ℕ} {t : X → Raw.Tape} {oi ii : X → List CheckIndex}
    (hp : Computable p) (hs : Computable s) (hm : Computable m) (hz : Computable z)
    (ht : Computable t) (ho : Computable oi) (hi : Computable ii) :
    Computable fun x => checkRows (p x) (s x) (m x) (z x) (t x) (oi x) (ii x) := by
  apply computable_map ho
  change Computable fun v : X × CheckIndex =>
    (ii v.1).map fun a => checkEntry (p v.1) (s v.1) (m v.1) (z v.1) (t v.1) v.2 a
  apply computable_map (hi.comp Computable.fst)
  let S := (X × CheckIndex) × CheckIndex
  have hx : Computable (fun v : S => v.1.1) := Computable.fst.comp Computable.fst
  exact (computable_checkEntry (hp.comp hx) (hs.comp hx) (hm.comp hx) (hz.comp hx) (ht.comp hx)
    (Computable.snd.comp Computable.fst) Computable.snd).to₂

theorem computable_spelled_checkTable {p s m : X → ℕ} {t : X → Raw.Tape} {oi ii : X → List CheckIndex}
    (hp : Computable p) (hs : Computable s) (hm : Computable m)
    (ht : Computable t) (ho : Computable oi) (hi : Computable ii) :
    Computable fun x => spelledTable (checkTable (p x) (s x) (m x) (t x) (oi x) (ii x)) := by
  have powers : Primrec (fun m : ℕ => 2^m) :=
    KernelComputableAddress.primrec_pow (Primrec.const 2) Primrec.id
  apply computable_spelled_tagged (enc := fun (_ : X) => numeral)
    (Primrec.list_range.to_comp.comp (powers.to_comp.comp hm)) (primrec_spelling_numeral.to_comp.comp Computable.snd).to₂
  exact (computable_spelled_matrixTable (Computable.succ.comp (hp.comp Computable.fst))
    (Computable.list_length.comp (hi.comp Computable.fst))
    (computable_checkRows (hp.comp Computable.fst) (hs.comp Computable.fst) (hm.comp Computable.fst)
      Computable.snd (ht.comp Computable.fst) (ho.comp Computable.fst) (hi.comp Computable.fst))).to₂

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The sign-conditioned correction on packed check banks

The first input row is the numerical sign mask, repeated at each payload cell.
It supplies the scaffold for both transposes, including when the check width
vanishes. A single finite lookup at each cell produces both correction blocks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters GeneratorSyntax InterchangeROMTable InterchangePayloadBank

variable {D A : Type} [Fintype D] [DecidableEq D] {s p w m : ℕ} {P : A → Type}

theorem kernel_within (p s m : ℕ) (t : Raw.Tape) (oi ii : List CheckIndex) :
    Within 4 (kernel p s m t oi ii) := romPayload_within ..

theorem effective_kernel {X : Type} [Primcodable X] {p s m : X → ℕ} {t : X → Raw.Tape}
    {oi ii : X → List CheckIndex} (hp : Computable p) (hs : Computable s) (hm : Computable m)
    (ht : Computable t) (ho : Computable oi) (hi : Computable ii) :
    Effective ltr fun x => kernel (p x) (s x) (m x) (t x) (oi x) (ii x) :=
  effective_romPayload (Computable.const 0) (Computable.list_length.comp ho)
    (computable_spelled_checkTable hp hs hm ht ho hi)

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionBroadcast
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Broadcasting a numerical sign mask over packed payloads

The zipper aligns the narrow mask with one existing wide row. At each address
the inner loop consumes the original payload and copies its mask once for each
payload cell, including the empty payload.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters LoomRegisters Space

theorem repeatMask_within : Within 4 repeatMask := by
  unfold repeatMask repeatBody
  exact split_within (by decide) (fun _ => trivial) ⟨move_within (by decide) (by decide) (by decide),
    split_within (by decide) (fun _ => (by decide : 0 < 4))
      ⟨discard_within (by decide),trivial,clone_within (by decide) (by decide) (by decide),(by decide : 0 < 4)⟩,
    discard_within (by decide)⟩

theorem amplify_within : Within 4 amplify :=
  ⟨zip_within,map_within (by decide) repeatMask_within⟩

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correction on the native header and the two live check banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters GeneratorSyntax InterchangeROMTable InterchangeROM

theorem prependMask_within {R : ℕ} (hR : 4 ≤ R) {emit : Cmd} (he : Within R emit) :
    Within R (prependMask emit) :=
  split_within (by omega) (fun _ => trivial)
    ⟨clone_within (by omega) (by omega) (by omega),he,(by omega : 0<R),move_within (by omega) (by omega) (by omega),(by omega : 0<R)⟩

private theorem pairScaffold_within : Within 4 pairScaffold :=
  ⟨
  split_within (by decide) (fun _ => trivial)
    ⟨move_within (by decide) (by decide) (by decide),split_within (by decide) (fun _ => trivial)
      ⟨clone_within (by decide) (by decide) (by decide),(by decide : 0<4),
        move_within (by decide) (by decide) (by decide),move_within (by decide) (by decide) (by decide),(by decide : 0<4)⟩⟩, (by decide : 0<4)⟩

theorem widenHead_within : Within 4 widenHead :=
  ⟨pairScaffold_within,split_within (by decide) (fun _=>trivial) ⟨amplify_within,(by decide : 0<4)⟩⟩

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionLeaf
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiled correction leaf on an ordinary repair packet -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters GeneratorSyntax InterchangeROMTable InterchangeROM

variable {D A X : Type} [Fintype D] [DecidableEq D] {s p w m : ℕ} {P : A → Type}

theorem leaf_within {R : ℕ} (hR : 4 ≤ R) {emit : Cmd} (he : Within R emit)
    (p s m : ℕ) (t : Raw.Tape) (oi ii : List CheckIndex) : Within R (leaf emit p s m t oi ii) := by
  unfold leaf
  split_ifs
  · trivial
  · exact ⟨prependMask_within hR he,underHeader_within (by omega)
      ⟨RegisterSelect.within_mono hR _ widenHead_within,RegisterSelect.within_mono hR _ (kernel_within ..)⟩⟩

theorem effective_prependMask [Primcodable X] {emit : X → Cmd} (h : Effective ltr emit) :
    Effective ltr (fun x => prependMask (emit x)) :=
  (computable_nodeFile.comp ((effective_const ltr (clone 0 1 2)).join
    (h.join (effective_const ltr ((pack 0).join ((move 1 0 2).join (pack 0))))))).of_eq
      (fun _ => nodeFile_file _)

set_option maxHeartbeats 900000 in
theorem effective_leaf [Primcodable X] {emit : X → Cmd} {p s m : X → ℕ} {t : X → Raw.Tape}
    {oi ii : X → List CheckIndex} (he : Effective ltr emit) (hp : Computable p)
    (hs : Computable s) (hm : Computable m) (ht : Computable t) (ho : Computable oi) (hi : Computable ii) :
    Effective ltr fun x => leaf (emit x) (p x) (s x) (m x) (t x) (oi x) (ii x) := by
  have active := (effective_prependMask he).join (effective_underHeader
    ((effective_const ltr widenHead).join (effective_kernel hp hs hm ht ho hi)))
  have test := Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hi) (Computable.const 0)
  exact (Computable.cond test (Computable.const (file ltr .pass)) active).of_eq (by
    intro x
    cases h : ii x <;> simp [leaf,h])

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting physical selected-field comparison programs

The machine installs the two field positions and radix as literals, projects the
parent header onto the selected pair, and tail-calls a fixed comparison scanner.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMaskCompile

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  InterchangeROMAddress Space CommonRegisters RegisterWitness GeneratorSyntax

theorem computable_numeric {X : Type} [Primcodable X] {b n e l : X → ℕ}
    (hb : Computable b) (hn : Computable n) (he : Computable e) (hl : Computable l) :
    Computable fun x => numeric (b x) (n x) (e x) (l x) := by
  have after {r : X → ℕ} (hr : Computable r) :
      Computable fun x => tally (n x-r x-1) :=
    computable_tally.comp (Primrec.nat_sub.to_comp.comp (Primrec.nat_sub.to_comp.comp hn hr)
      (Computable.const 1))
  exact (computable_tally.comp hb).pair ((computable_tally.comp he).pair
    ((after he).pair ((computable_tally.comp hl).pair (after hl))))

theorem effective_compiled {X : Type} [Primcodable X] {q : X → Params} (kernel : Cmd)
    (hq : Computable q) : Effective ltr fun x => compiled kernel (q x) := by
  have emit := emit_pair (emit_tally.comp (Computable.fst.comp hq))
    (emit_cuts.comp (Computable.snd.comp hq))
  exact emit.join ((effective_const ltr (pack 0)).join
    ((effective_const ltr projector).join (effective_const ltr kernel)))

theorem effective_numeric {X : Type} [Primcodable X] {b n e l : X → ℕ} (kernel : Cmd)
    (hb : Computable b) (hn : Computable n) (he : Computable e) (hl : Computable l) :
    Effective ltr fun x => compiled kernel (numeric (b x) (n x) (e x) (l x)) :=
  effective_compiled kernel (computable_numeric hb hn he hl)

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Collecting compiled native comparison stripes

One parked copy of the parent header serves every selected pair. The compiled
list of syntactic ranks determines the physical order of the output stripes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMaskCompile

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROMAddress Space CommonRegisters GeneratorSyntax LoomRegisters

theorem collect_within (kernel : Cmd) : ∃ R, ∀ b n ranks, Within R (collect kernel b n ranks) := by
  obtain ⟨T,ht⟩ := uniform_registers kernel
  exact ⟨max 3 T,fun b n ranks => series_within (le_max_left ..) _ _ (fun j =>
    RegisterSelect.within_mono (le_max_right ..) _ (ht (numeric b n j j)))⟩

theorem effective_collect {X : Type} [Primcodable X] {b n : X → ℕ} {ranks : X → List ℕ}
    (kernel : Cmd) (hb : Computable b) (hn : Computable n) (hr : Computable ranks) :
    Effective ltr fun x => collect kernel (b x) (n x) (ranks x) :=
  InterchangeROM.effective_series (effective_numeric kernel (hb.comp Computable.fst)
    (hn.comp Computable.fst) Computable.snd Computable.snd) hr

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shape-compiled mask for one chosen interchange field

The emitted constants are just the radix and the cuts. Inside the native record
stream, comparison of the selected pair depends on the two field coordinates
and is independent of the remaining slots and all three spectator tapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Mask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port InterchangeAddress InterchangeROMAddress
  Space CommonRegisters GeneratorSyntax

theorem effective {X : Type} [Primcodable X] {b n j : X → ℕ}
    (hb : Computable b) (hn : Computable n) (hj : Computable j) :
    Effective ltr (fun x => command (b x) (n x) (j x)) :=
  InterchangeROMMaskCompile.effective_numeric scanner hb hn hj hj

end InterchangeROMRepair.Physical.Mask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableMaskRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Loom.instFiniteStateBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnFinite _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling the persistent mask row from individual direction rows

The physical input and output are banks of whole address streams. Each input
stream contains a single three-way comparison at every address. One four-register
program combines them into the singleton stream containing the little-endian sign
mask at every address. Its coefficient is computable from the layout and its
linear clock is independent of the number of addresses.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair GeneratorSyntax LoomRegisters Space

private theorem computable_comparisonBytes {X : Type} [Primcodable X] {pos : X → List ℕ}
    (hp : Computable pos) : Computable (fun x => spelledTable (comparisonTable (pos x))) := by
  apply computable_spelled_literal (letter := fun _ => comparisonMark) (Computable.const _)
    (Computable.list_length.comp hp) ((Primrec.dom_finite (fun v => spelling (comparisonMark v))).to_comp.comp Computable.snd).to₂
  exact (primrec_spelling_numeral.to_comp.comp
    (primrec_maskValue.to_comp.comp (hp.comp Computable.fst) Computable.snd)).to₂

theorem computable_maskResultBytes {X : Type} [Primcodable X] {pos : X → List ℕ}
    (hp : Computable pos) : Computable (fun x => spelledTable (maskResultTable (pos x))) := by
  let f (u : List ℕ × List ℕ) := (u.1,2 :: u.2 ++ [0])
  have hf : Primrec f := Primrec.fst.pair (Primrec.list_cons.comp (Primrec.const 2)
    (Primrec.list_append.comp Primrec.snd (Primrec.const [0])))
  have c := (Primrec.list_map Primrec.id (hf.comp Primrec.snd).to₂).to_comp.comp (computable_comparisonBytes hp)
  apply c.of_eq
  intro x
  simp [f,maskResultTable,InterchangeROMTable.spelledTable,List.map_map,Function.comp_def]

theorem maskRows_within (rank : ℕ) (pos : List ℕ) : CommonRegisters.Within 4 (maskRowsCommand rank pos) :=
  aligned_within _ _ (RegisterTable.within (by decide : 2 ≤ 4) _)

theorem effective_maskRowsCommand {X : Type} [Primcodable X] {rank : X → ℕ} {pos : X → List ℕ}
    (hr : Computable rank) (hp : Computable pos) :
    Effective ltr fun x => maskRowsCommand (rank x) (pos x) :=
  effective_aligned hr (fun _ => Series.natural 1) (Computable.const _)
    (RegisterTable.effective (computable_maskResultBytes hp))

theorem maskRow_within (rank : ℕ) (pos : List ℕ) : CommonRegisters.Within 4 (maskRowCommand rank pos) :=
  ⟨maskRows_within _ _, RegisterSelect.within_mono (by decide : 3 ≤ 4) _ (cell_within _)⟩

theorem effective_maskRowCommand {X : Type} [Primcodable X] {rank : X → ℕ} {pos : X → List ℕ}
    (hr : Computable rank) (hp : Computable pos) :
    Effective ltr fun x => maskRowCommand (rank x) (pos x) :=
  (effective_maskRowsCommand hr hp).join (effective_const ltr (cellCommand 0))

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskEmit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the persistent repair mask directly from the parent header

The rank list selects native slots. The bit-position list selects where the
corresponding three-way comparisons contribute to the repair lookup index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMaskCompile

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port Space CommonRegisters GeneratorSyntax InterchangeROMAddress
  InterchangeROMTable InterchangeROMRepair InterchangeROMRepair.Physical

theorem emit_within : ∃ R, ∀ b n ranks scaffold pos, Within R (emit b n ranks scaffold pos) := by
  obtain ⟨S,ok⟩ := collect_within Mask.scanner
  exact ⟨max S 4,fun b n ranks k pos =>
    ⟨RegisterSelect.within_mono (le_max_left ..) _ (ok b n ranks),
      RegisterSelect.within_mono (le_max_right ..) _ (maskRow_within k pos)⟩⟩

theorem effective_emit {X : Type} [Primcodable X] {b n k : X → ℕ} {ranks pos : X → List ℕ}
    (hb : Computable b) (hn : Computable n) (hr : Computable ranks) (hk : Computable k)
    (hp : Computable pos) : Effective ltr fun x => emit (b x) (n x) (ranks x) (k x) (pos x) :=
  (effective_collect Mask.scanner hb hn hr).join (effective_maskRowCommand hk hp)

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native sign-dependent Hermite leaf from a raw selected repair table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port Space CommonRegisters GeneratorSyntax InterchangeROMAddress
  InterchangeROMTable InterchangeROM InterchangeROMMaskCompile

theorem nativeLeaf_within : ∃ R, ∀ b n ranks scaffold pos p s m t oi ii,
    Within R (nativeLeaf b n ranks scaffold pos p s m t oi ii) := by
  obtain ⟨R,e⟩ := emit_within
  exact ⟨max 4 R,fun b n r k pos p s m t oi ii => leaf_within (le_max_left ..)
    (RegisterSelect.within_mono (le_max_right ..) _ (e b n r k pos)) p s m t oi ii⟩

theorem effective_nativeLeaf {X : Type} [Primcodable X] {b n k p s m : X → ℕ}
    {ranks pos : X → List ℕ} {t : X → Raw.Tape} {oi ii : X → List CheckIndex}
    (hb : Computable b) (hn : Computable n) (hr : Computable ranks) (hk : Computable k)
    (hpos : Computable pos) (hp : Computable p) (hs : Computable s) (hm : Computable m)
    (ht : Computable t) (ho : Computable oi) (hi : Computable ii) : Effective ltr fun x =>
      nativeLeaf (b x) (n x) (ranks x) (k x) (pos x) (p x) (s x) (m x) (t x) (oi x) (ii x) :=
  effective_leaf (effective_emit hb hn hr hk hpos) hp hs hm ht ho hi

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedIndices
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The recorded order of the two sign-correction blocks. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Strip InterchangeROMTable

theorem computable_indices {X : Type} [Primcodable X] {l s : X → ℕ}
    (hl : Computable l) (hs : Computable s) : Computable (fun x => indices (l x) (s x)) := by
  have h (b : Bool) : Computable fun x =>
      (List.range (l x*s x)).map fun i => (b,i/s x,i%s x) :=
    Generator.computable_rangeMap (Primrec.nat_mul.to_comp.comp hl hs)
      ((Computable.const b).pair ((Primrec.nat_div.to_comp.comp Computable.snd (hs.comp Computable.fst)).pair
        (Primrec.nat_mod.to_comp.comp Computable.snd (hs.comp Computable.fst)))).to₂
  exact Primrec.list_append.to_comp.comp (h false) (h true)

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepConcrete
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fully assembled numeric spectral leaf -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)
open InterchangeROMTable (numeral)

theorem native_within (b n j p half : ℕ) (inv : Bool) :
    Within nativeRegs (nativeCommand b n j p half inv) :=
  command_within (Physical.Mask.within.choose_spec b n j) b n j p half inv

theorem effective_native {X : Type} [Primcodable X] {b n j p half : X → ℕ} {inv : X → Bool}
    (hb : Computable b) (hn : Computable n) (hj : Computable j) (hp : Computable p)
    (hh : Computable half) (hi : Computable inv) :
    Effective ltr (fun x => nativeCommand (b x) (n x) (j x) (p x) (half x) (inv x)) :=
  effective_command (Physical.Mask.effective hb hn hj) hb hn hj hp hh hi

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankConcrete
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiled packed bank sweeps from the recursive interchange callback -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress
  GeneratorSyntax InterchangeSpectralFibre
open Physical (Positions directions Allowance Bank sweep)

theorem command_within (a m l s b p half : ℕ) (inv : Bool) :
    Within (max 3 Sweep.nativeRegs) (command a m l s b p half inv) :=
  compile_within (le_max_left ..) a m l s inv _
    (fun j => RegisterSelect.within_mono (le_max_right ..) _ (Sweep.native_within b (a+m+a) j p half inv))

theorem effective_command {T : Type} [Primcodable T] {a m l s b p half : T → ℕ} {inv : T → Bool}
    (ha : Computable a) (hm : Computable m) (hl : Computable l) (hs : Computable s)
    (hb : Computable b) (hp : Computable p) (hh : Computable half) (hi : Computable inv) :
    Effective ltr (fun t => command (a t) (m t) (l t) (s t) (b t) (p t) (half t) (inv t)) :=
  effective_compile ha hm hl hs hi <| Sweep.effective_native (hb.comp Computable.fst)
    ((Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp ha hm) ha).comp Computable.fst)
    Computable.snd (hp.comp Computable.fst) (hh.comp Computable.fst) (hi.comp Computable.fst)

end InterchangeROMRepair.SweepBank

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageComputeBanks
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive-recursive enumeration of the banks in a rectangle stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame

variable {X : Type} [Primcodable X] {g : X → Frame}

theorem primrec_queries (hg : Primrec g) : Primrec fun x => queries (g x) := Primrec.fst.comp hg
theorem primrec_labels (hg : Primrec g) : Primrec fun x => labels (g x) := Primrec.fst.comp (Primrec.snd.comp hg)
theorem primrec_boxes (hg : Primrec g) : Primrec fun x => boxes (g x) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hg))
theorem primrec_mask (hg : Primrec g) : Primrec fun x => mask (g x) := Primrec.fst.comp
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hg)))

theorem primrec_minor (hg : Primrec g) (s : Bool) : Primrec fun x => minor (g x) s := by
  have t := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hg)))
  cases s with
  | false => exact Primrec.snd.comp t
  | true => exact Primrec.fst.comp t

theorem primrec_incident {v b : X → ℕ} (hg : Primrec g) (s : Bool) (hv : Primrec v)
    (hb : Primrec b) : Primrec fun x => incident (g x) s (v x) (b x) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (primrec_mask hg)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const s.toNat) (primrec_boxes hg)) hb) (primrec_labels hg)) hv))
    (Primrec.const false)

private theorem filterPR {A : Type} [Primcodable A] {l : X → List A} {p : X → A → Bool}
    (hl : Primrec l) (hp : Primrec₂ p) : Primrec fun x => (l x).filter (p x) := by
  let step (x : X) (a : A × List A) := bif p x a.1 then a.1 :: a.2 else a.2
  have hs : Primrec₂ step := (Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)).to₂
  apply (Primrec.list_foldr hl (Primrec.const []) hs).of_eq
  intro x
  induction l x with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons,step,ih,List.filter_cons]
    cases p x a <;> simp

theorem primrec_localBoxes {v : X → ℕ} (hg : Primrec g) (s : Bool) (hv : Primrec v) :
    Primrec fun x => localBoxes (g x) s (v x) :=
  filterPR (Primrec.list_range.comp (primrec_boxes hg))
    (primrec_incident (hg.comp Primrec.fst) s (hv.comp Primrec.fst) Primrec.snd).to₂

private theorem labelsPR (hg : Primrec g) : Primrec fun x => labelsBank (g x) :=
  Primrec.list_map (Primrec.list_range.comp (primrec_labels hg))
    ((Primrec.const 0).pair ((Primrec.const 0).pair (Primrec.snd.pair (Primrec.const 0)))).to₂

private theorem endpointsPR (hg : Primrec g) (s : Bool) : Primrec fun x => endpoints (g x) s := by
  apply Primrec.list_flatMap (Primrec.list_range.comp (primrec_labels hg))
  unfold Primrec₂
  dsimp only
  apply Primrec.list_map (primrec_localBoxes (hg.comp Primrec.fst) s Primrec.snd)
  exact ((Primrec.const 1).pair ((Primrec.const 0).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂

private theorem queryEndpointsPR (hg : Primrec g) (s : Bool) : Primrec fun x => queryEndpoints (g x) s := by
  apply Primrec.list_flatMap (Primrec.list_range.comp (primrec_queries hg))
  unfold Primrec₂
  dsimp only
  apply Primrec.list_map (endpointsPR (hg.comp Primrec.fst) s)
  have eb : Primrec fun x : (X × ℕ) × Role => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact ((Primrec.const 2).pair ((Primrec.snd.comp Primrec.fst).pair eb)).to₂

private theorem productPR {n m : X → ℕ} (hn : Primrec n) (hm : Primrec m)
    {f : ℕ → ℕ → Role} (hf : Primrec₂ f) : Primrec fun x => product (n x) (m x) f := by
  apply Primrec.list_flatMap (Primrec.list_range.comp hn)
  unfold Primrec₂
  dsimp only
  apply Primrec.list_map (Primrec.list_range.comp (hm.comp Primrec.fst))
  exact (hf.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

private theorem boxesBankPR (hg : Primrec g) : Primrec fun x => boxesBank (g x) :=
  productPR (primrec_queries hg) (primrec_boxes hg)
    ((Primrec.const 3).pair (Primrec.fst.pair ((Primrec.const 0).pair Primrec.snd))).to₂

private theorem rankBankPR (hg : Primrec g) : Primrec fun x => rankBank (g x) :=
  productPR (primrec_queries hg) (Primrec.list_length.comp (primrec_minor hg true))
    ((Primrec.const 5).pair (Primrec.fst.pair (Primrec.snd.pair (Primrec.const 0)))).to₂

private theorem queryBankPR (hg : Primrec g) : Primrec fun x => queryBank (g x) :=
  productPR (primrec_queries hg) (primrec_labels hg)
    ((Primrec.const 6).pair (Primrec.fst.pair (Primrec.snd.pair (Primrec.const 0)))).to₂

private theorem termsPR (hg : Primrec g) (s : Bool) : Primrec fun x => terms (g x) s := by
  apply Primrec.list_flatMap (Primrec.list_range.comp (primrec_queries hg))
  unfold Primrec₂
  dsimp only
  apply Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp (primrec_minor (hg.comp Primrec.fst) s)))
  unfold Primrec₂
  dsimp only
  let F := (X × ℕ) × ℕ
  have hfield : Primrec fun a : F => g a.1.1 := hg.comp (Primrec.fst.comp Primrec.fst)
  have hj : Primrec fun a : F => a.1.2 := Primrec.snd.comp Primrec.fst
  have hi : Primrec fun a : F => a.2 := Primrec.snd
  apply Primrec.list_cons.comp ((Primrec.const 4).pair (hj.pair (hi.pair (Primrec.const 0))))
  apply Primrec.list_map (primrec_localBoxes hfield s
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp (primrec_minor hfield s) hi) (Primrec.const 0)))
  exact ((Primrec.const 4).pair ((hj.comp Primrec.fst).pair
    ((hi.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).to₂

/-- Instantiate any one of the intermediate bank layouts, including its
incidence filtering and rank-term enumeration. -/
theorem primrec_bank (hg : Primrec g) : ∀ n, Primrec fun x => bank (g x) n
  | 0 => labelsPR hg
  | 1 => Primrec.list_append.comp (labelsPR hg) (endpointsPR hg false)
  | 2 => Primrec.list_append.comp (labelsPR hg) (queryEndpointsPR hg false)
  | 3 => Primrec.list_append.comp (labelsPR hg) (boxesBankPR hg)
  | 4 => Primrec.list_append.comp (Primrec.list_append.comp (labelsPR hg) (boxesBankPR hg)) (termsPR hg true)
  | 5 => Primrec.list_append.comp (Primrec.list_append.comp (labelsPR hg) (boxesBankPR hg)) (rankBankPR hg)
  | 6 => Primrec.list_append.comp (Primrec.list_append.comp (labelsPR hg) (boxesBankPR hg)) (termsPR hg false)
  | 7 => Primrec.list_append.comp (Primrec.list_append.comp (labelsPR hg) (queryBankPR hg)) (boxesBankPR hg)
  | 8 => Primrec.list_append.comp (Primrec.list_append.comp (labelsPR hg) (queryBankPR hg)) (queryEndpointsPR hg true)
  | 9 | 10 => Primrec.list_append.comp (labelsPR hg) (endpointsPR hg true)
  | _+11 => labelsPR hg

end InterchangeROMStage.Frame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageComputeLeg
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective chart selection for all six physical movement banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame

variable {X : Type} [Primcodable X] {g : X → Frame} {v b j : X → ℕ}

private theorem labelPR (hv : Primrec v) : Primrec fun x => label (v x) :=
  (Primrec.const 0).pair ((Primrec.const 0).pair (hv.pair (Primrec.const 0)))

private theorem endpointPR (hv : Primrec v) (hb : Primrec b) : Primrec fun x => endpoint (v x) (b x) :=
  (Primrec.const 1).pair ((Primrec.const 0).pair (hv.pair hb))

private theorem rectanglePR (hj : Primrec j) (hb : Primrec b) : Primrec fun x => rectangle (j x) (b x) :=
  (Primrec.const 3).pair (hj.pair ((Primrec.const 0).pair hb))

private theorem rankRowPR (hj : Primrec j) (hv : Primrec v) : Primrec fun x => rankRow (j x) (v x) :=
  (Primrec.const 5).pair (hj.pair (hv.pair (Primrec.const 0)))

theorem primrec_labelChart (hg : Primrec g) (s : Bool) (hj : Primrec j) (hv : Primrec v) :
    Primrec fun x => labelChart (g x) s (j x) (v x) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const s.toNat) (primrec_queries hg)) hj) (primrec_labels hg)) hv

private theorem offsetPR (hg : Primrec g) :
    Primrec fun x => 2*queries (g x)*labels (g x) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrec_queries hg)) (primrec_labels hg)

theorem primrec_commonChart (hg : Primrec g) (hj : Primrec j) (hb : Primrec b) :
    Primrec fun x => commonChart (g x) (j x) (b x) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (offsetPR hg)
    (Primrec.nat_mul.comp hj (primrec_boxes hg))) hb

private theorem reserveOffsetPR (hg : Primrec g) :
    Primrec fun x => 2*queries (g x)*labels (g x) + queries (g x)*boxes (g x) :=
  Primrec.nat_add.comp (offsetPR hg) (Primrec.nat_mul.comp (primrec_queries hg) (primrec_boxes hg))

theorem primrec_reserveChart (hg : Primrec g) (s : Bool) (hv : Primrec v) (hb : Primrec b) :
    Primrec fun x => reserveChart (g x) s (v x) (b x) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (reserveOffsetPR hg)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const s.toNat) (primrec_labels hg)) hv) (primrec_boxes hg))) hb

theorem primrec_localChart (hg : Primrec g) (s : Bool) (hj : Primrec j) (hv : Primrec v) (hb : Primrec b) :
    Primrec fun x => localChart (g x) s (j x) (v x) (b x) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (reserveOffsetPR hg)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrec_labels hg)) (primrec_boxes hg)))
    (Primrec.nat_mul.comp (primrec_labelChart hg s hj hv) (primrec_boxes hg))) hb

private theorem literalLeg_eq (g : Frame) (n : ℕ) (out : Role) :
    literalLeg g n out = leg g n out := by
  rcases out with ⟨tag,j,v,b⟩
  rcases n with _|_|_|_|_|_|_|_|_|_|n <;>
    rcases tag with _|_|_|_|_|tag <;> cases b <;> rfl

private theorem guardPR {out : X → Role} {a : X → Role × Move}
    (tag : ℕ) (ho : Primrec out) (ha : Primrec a) :
    Primrec fun x => guardRole tag (out x) (a x) :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp ho) (Primrec.const tag)) ha
    (ho.pair (Primrec.const none))

private theorem pairPR {r : X → Role} {i : X → ℕ} (s : Bool) (hr : Primrec r) (hi : Primrec i) :
    Primrec fun x => (r x, some (s,i x)) :=
  hr.pair (Primrec.option_some.comp ((Primrec.const s).pair hi))

private theorem rankActionPR (hg : Primrec g) (s : Bool) (hj : Primrec j) (hv : Primrec v) (hb : Primrec b) :
    Primrec fun x => rankAction (g x) s (j x) (v x) (b x) := by
  let w := fun x => (minor (g x) (!s))[v x]?.getD 0
  have hw : Primrec w := Primrec.option_getD.comp (Primrec.list_getElem?.comp (primrec_minor hg (!s)) hv) (Primrec.const 0)
  have h₀ : Primrec fun x => if s then rankRow (j x) (v x) else label (w x) := by
    cases s <;> first | exact rankRowPR hj hv | exact labelPR hw
  have hb' : Primrec fun x => b x - 1 := Primrec.nat_sub.comp hb (Primrec.const 1)
  have h₁ : Primrec fun x => if s then rankRow (j x) (v x) else rectangle (j x) (b x-1) := by
    cases s <;> first | exact rankRowPR hj hv | exact rectanglePR hj hb'
  exact Primrec.ite (Primrec.eq.comp hb (Primrec.const 0))
    (pairPR s h₀ (primrec_labelChart hg s hj hw)) (pairPR s h₁ (primrec_commonChart hg hj hb'))

/-- The serialized movement role computes its oriented chart index, including the
singleton and incident alternatives of selected inverse-minor terms. -/
theorem primrec_leg {out : X → Role} (hg : Primrec g) (n : ℕ) (ho : Primrec out) :
    Primrec fun x => leg (g x) n (out x) := by
  have hj := Primrec.fst.comp (Primrec.snd.comp ho)
  have hv := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ho))
  have hb := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ho))
  suffices h : Primrec fun x => literalLeg (g x) n (out x) from h.of_eq fun _ => literalLeg_eq ..
  rcases n with _|_|_|_|_|_|_|_|_|_|n
  · exact guardPR 1 ho (pairPR false (labelPR hv) (primrec_reserveChart hg false hv hb))
  · exact guardPR 2 ho (pairPR false (endpointPR hv hb) (primrec_localChart hg false hj hv hb))
  · exact ho.pair (Primrec.const none)
  · exact guardPR 4 ho (rankActionPR hg false hj hv hb)
  · exact ho.pair (Primrec.const none)
  · exact guardPR 4 ho (rankActionPR hg true hj hv hb)
  · exact ho.pair (Primrec.const none)
  · exact guardPR 2 ho (pairPR true (rectanglePR hj hb) (primrec_localChart hg true hj hv hb))
  · exact ho.pair (Primrec.const none)
  · exact guardPR 1 ho (pairPR true (endpointPR hv hb) (primrec_reserveChart hg true hv hb))
  · exact ho.pair (Primrec.const none)

end InterchangeROMStage.Frame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageCompute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective generation of the eleven-step interchange stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame

variable {X : Type} [Primcodable X] {g : X → Frame} {lanes : X → ℕ}

theorem primrec_route (hg : Primrec g) (hl : Primrec lanes) (n : ℕ) :
    Primrec fun x => route (g x) (lanes x) n := by
  have he := primrec_leg (hg.comp (Primrec.fst (β:=Role))) n Primrec.snd
  apply Primrec.list_flatMap (primrec_bank hg (n+1))
  unfold Primrec₂
  dsimp only
  apply Primrec.list_map (Primrec.list_range.comp (hl.comp Primrec.fst))
  have ix : Primrec₂ (fun (a : Role) (l : List Role) => l.idxOf a) := by
    have e : (instBEqOfDecidableEq : BEq Role) = instBEqProd := lawful_beq_subsingleton _ _
    exact (congrArg (fun i : BEq Role => Primrec₂ (@List.idxOf Role i)) e).mp
      (Primrec.list_idxOf (α:=Role))
  have step := ix.comp (Primrec.fst.comp he)
    (primrec_bank (hg.comp (Primrec.fst (β:=Role))) n)
  have lane := Primrec.nat_mul.comp step (hl.comp Primrec.fst)
  exact ((Primrec.nat_add.comp (lane.comp Primrec.fst) Primrec.snd).pair
    ((Primrec.snd.comp he).comp Primrec.fst)).to₂

theorem primrec_gate (hg : Primrec g) (tag n : ℕ) :
    Primrec fun x => gate (g x) tag n :=
  (Primrec.const tag).pair ((primrec_bank hg n).pair (primrec_bank hg (n+1)))

/-- The complete numerical stage code, including its incidence enumerations,
matrix gate descriptions, move-chart slots, source-row ranks and ground lanes,
is generated by primitive recursion on the template and row count. -/
theorem primrec_script : Primrec₂ script := by
  have rt (n : ℕ) : Primrec fun x : Frame × ℕ =>
      (Sum.inr (route x.1 x.2 n) : InterchangeROM.Instruction Table Move) :=
    Primrec.sumInr.comp (primrec_route Primrec.fst Primrec.snd n)
  have gt (k n : ℕ) : Primrec fun x : Frame × ℕ =>
      (Sum.inl (gate x.1 k n) : InterchangeROM.Instruction Table Move) :=
    Primrec.sumInl.comp (primrec_gate Primrec.fst k n)
  refine Primrec.list_cons.comp (rt 0) ?_
  refine Primrec.list_cons.comp (rt 1) ?_
  refine Primrec.list_cons.comp (gt 0 2) ?_
  refine Primrec.list_cons.comp (rt 3) ?_
  refine Primrec.list_cons.comp (gt 1 4) ?_
  refine Primrec.list_cons.comp (rt 5) ?_
  refine Primrec.list_cons.comp (gt 2 6) ?_
  refine Primrec.list_cons.comp (rt 7) ?_
  refine Primrec.list_cons.comp (gt 3 8) ?_
  refine Primrec.list_cons.comp (rt 9) ?_
  refine Primrec.list_cons.comp (gt 4 10) ?_
  exact Primrec.const []

end InterchangeROMStage.Frame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageQuote
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quotation of the complete Hamming stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage
open Opcode InterchangeROM GeneratorSyntax IntegerMultiplication IntegerMultiplication.Code
  InterchangeROMTable LoomRegisters CommonRegisters

theorem primrec_rewindOp : Primrec rewindOp := by
  have tagP : Primrec tag := Primrec.fst
  have targetP : Primrec target := Primrec.fst.comp Primrec.snd
  have sourceP : Primrec Opcode.source := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have negP : Primrec negative := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have tailP : Primrec (fun o : Op => o.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have numP : Primrec numerator := Primrec.fst.comp tailP
  have denP : Primrec denominator := Primrec.snd.comp tailP
  have h := Primrec.ite (Primrec.eq.comp tagP (Primrec.const 0))
    ((Primrec.const 0).pair (targetP.pair (sourceP.pair (negP.pair (denP.pair numP)))))
    (Primrec.ite (Primrec.eq.comp tagP (Primrec.const 1))
      (Primrec.ite (Primrec.eq.comp numP (Primrec.const 0)) Primrec.id
        ((Primrec.const 1).pair (targetP.pair (sourceP.pair ((Primrec.not.comp negP).pair tailP)))))
      Primrec.id)
  apply h.of_eq
  rintro ⟨(_|(_|n)),rest⟩ <;> rfl

theorem primrec_lookup : Primrec₂ lookup := by
  let A := List Word × Frame.Move
  let word (v : A × (Bool × ℕ)) := FlatAtlas.chart v.1.1 v.2.2
  have hw : Primrec word := (Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.snd)
  have reversed : Primrec (fun v : A × (Bool × ℕ) => (word v).reverse.map rewindOp) :=
    Primrec.list_map (Primrec.list_reverse.comp hw) (primrec_rewindOp.comp Primrec.snd).to₂
  have h := Primrec.option_casesOn (Primrec.snd (α:=List Word) (β:=Frame.Move))
    (Primrec.const ([] : Word)) (Primrec.cond (Primrec.fst.comp Primrec.snd) reversed hw).to₂
  exact h.of_eq (by rintro ⟨a,_|⟨(_|_),i⟩⟩ <;> rfl)

open _root_.OAI.Computability.NearSquareRoot.InterchangeROM (within_mono)

theorem rawStage_within {R : ℕ} (hR : 4 ≤ R) (g : Frame) (p lanes : ℕ)
    (matrix : Frame.Table → List (List ℕ)) (charts : List Word) (wordCmd : Word → Cmd)
    (hc : ∀ w, Within R (wordCmd w)) : Within R (rawStage g p lanes matrix charts wordCmd) := by
  apply program_within (by omega)
  · intro t
    exact within_mono (romPayload_within ..) hR
  · exact fun _ => hc _

theorem effective_rawStage {X : Type} [Primcodable X] {g : X → Frame} {p d : X → ℕ}
    {matrix : X → Frame.Table → List (List ℕ)} {charts : X → List Word} {wordCmd : X → Word → Cmd}
    (hg : Computable g) (hp : Computable p) (hd : Computable d)
    (hMat : Computable₂ matrix) (hA : Computable charts)
    (hCmd : Effective ltr (fun z : X × Word => wordCmd z.1 z.2)) :
    Effective ltr (fun x => rawStage (g x) (p x) (d x) (matrix x) (charts x) (wordCmd x)) := by
  apply effective_program (stages:=fun x => (g x).script (d x))
  · have inp : Computable (fun z : X × Frame.Table => z.2.2.1.length*d z.1) :=
      Primrec.nat_mul.to_comp.comp (Computable.list_length.comp
        (Computable.fst.comp (Computable.snd.comp Computable.snd))) (hd.comp Computable.fst)
    have out : Computable (fun z : X × Frame.Table => z.2.2.2.length*d z.1) :=
      Primrec.nat_mul.to_comp.comp (Computable.list_length.comp
        (Computable.snd.comp (Computable.snd.comp Computable.snd))) (hd.comp Computable.fst)
    exact effective_romMatrix (hp.comp Computable.fst) inp out (Computable.const 0) hMat
  · have args : Computable (fun z : X × Frame.Move => (z.1,lookup (charts z.1) z.2)) :=
      Computable.fst.pair (primrec_lookup.to_comp.comp (hA.comp Computable.fst) Computable.snd)
    exact Computable.comp (f:=fun z : X × Word => file ltr (wordCmd z.1 z.2))
      (g:=fun z : X × Frame.Move => (z.1,lookup (charts z.1) z.2)) hCmd args
  · exact Frame.primrec_script.to_comp.comp hg hd

end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableTerms
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive construction of the physical rectangle matrices -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable
open InterchangeROMStage

section
variable {X A C : Type} [Primcodable X] [Primcodable A] [Primcodable C]

private theorem prEq {a b : X → A} [DecidableEq A] {yes no : X → C}
    (ha : Primrec a) (hb : Primrec b) (hy : Primrec yes) (hn : Primrec no) :
    Primrec fun x => if a x = b x then yes x else no x :=
  Primrec.ite (Primrec.eq.comp ha hb) hy hn

private theorem prGet {a : X → List A} {i : X → ℕ} (d : A)
    (ha : Primrec a) (hi : Primrec i) : Primrec fun x => ((a x)[i x]?).getD d :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp ha hi) (Primrec.const d)

private theorem prAcross {n : X → ℕ} {f : X → ℕ → List Term} (hn : Primrec n)
    (hf : Primrec fun z : X × ℕ => f z.1 z.2) :
    Primrec fun x => across (n x) (f x) :=
  Primrec.list_flatMap (Primrec.list_range.comp hn) hf.to₂

private theorem prFst {u : X → A × C} (h : Primrec u) : Primrec fun x => (u x).1 :=
  Primrec.fst.comp h
private theorem prSnd {u : X → A × C} (h : Primrec u) : Primrec fun x => (u x).2 :=
  Primrec.snd.comp h

private theorem prAdd {a b : X → ℕ} (ha : Primrec a) (hb : Primrec b) : Primrec fun x => a x + b x :=
  Primrec.nat_add.comp ha hb
private theorem prMul {a b : X → ℕ} (ha : Primrec a) (hb : Primrec b) : Primrec fun x => a x * b x :=
  Primrec.nat_mul.comp ha hb
private theorem prSub {a b : X → ℕ} (ha : Primrec a) (hb : Primrec b) : Primrec fun x => a x - b x :=
  Primrec.nat_sub.comp ha hb
private theorem prCons {a : X → A} {b : X → List A} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => a x :: b x := Primrec.list_cons.comp ha hb
private theorem prAppend {a b : X → List A} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => a x ++ b x := Primrec.list_append.comp ha hb
private theorem prLength {a : X → List A} (h : Primrec a) :
    Primrec fun x => (a x).length := Primrec.list_length.comp h
private theorem prPair {a : X → A} {b : X → C} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => (a x,b x) := ha.pair hb

set_option maxHeartbeats 700000

private theorem primrec_partials : Primrec (fun z : Parameters × Ground =>
    partials (decode z.1) z.2.1 z.2.2) := by
  simp only [partials,decode,Frame.labels,Frame.incident,Frame.mask,Frame.boxes,Bool.toNat_false,
    Nat.zero_mul,Nat.zero_add,active,term]
  apply prEq
  iterate 2 apply prFst
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  apply prCons
  iterate 2 apply prPair
  apply prFst
  apply prSnd
  exact Primrec.id
  iterate 2 apply prSnd
  exact Primrec.id
  iterate 2 exact Primrec.const _
  apply prAcross
  apply prFst
  apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prEq
  apply prGet _
  apply prFst
  iterate 3 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prAdd
  apply prMul
  iterate 3 apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prFst
  apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  apply prCons
  iterate 3 apply prPair
  exact Primrec.const _
  apply prPair
  apply prFst
  apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prPair
  apply prSnd
  exact Primrec.id
  iterate 3 apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  iterate 2 apply prSnd
  apply prFst
  exact Primrec.id
  iterate 3 exact Primrec.const _

private theorem primrec_mix : Primrec (fun z : Parameters × Ground =>
    mix (decode z.1) z.2.1 z.2.2) := by
  simp only [mix,decode,Frame.minor,Frame.incident,Frame.mask,Frame.boxes,Frame.labels,Bool.toNat_true,
    Nat.one_mul,ite_true, if_true,read,rankTerm,term]
  apply prEq
  iterate 2 apply prFst
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  apply prAcross
  apply prLength
  apply prFst
  iterate 4 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prCons
  iterate 3 apply prPair
  exact Primrec.const _
  apply prPair
  apply prFst
  apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prPair
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  iterate 2 apply prSnd
  apply prFst
  exact Primrec.id
  apply prGet _
  apply prFst
  iterate 3 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prAdd
  apply prMul
  apply prFst
  iterate 2 apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prLength
  apply prFst
  iterate 4 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  apply prAcross
  apply prFst
  iterate 2 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prEq
  apply prGet _
  apply prFst
  iterate 3 apply prSnd
  iterate 4 apply prFst
  exact Primrec.id
  apply prAdd
  apply prMul
  apply prAdd
  apply prFst
  iterate 2 apply prSnd
  iterate 4 apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  apply prFst
  apply prSnd
  iterate 4 apply prFst
  exact Primrec.id
  apply prGet _
  apply prFst
  iterate 4 apply prSnd
  iterate 4 apply prFst
  exact Primrec.id
  apply prSnd
  apply prFst
  exact Primrec.id
  exact Primrec.const _
  apply prCons
  iterate 3 apply prPair
  exact Primrec.const _
  apply prPair
  apply prFst
  apply prSnd
  apply prFst
  apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prPair
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prAdd
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  iterate 2 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prGet _
  apply prFst
  iterate 3 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prAdd
  apply prMul
  apply prFst
  iterate 2 apply prSnd
  apply prFst
  apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prLength
  apply prFst
  iterate 4 apply prSnd
  iterate 4 apply prFst
  exact Primrec.id
  apply prSnd
  apply prFst
  exact Primrec.id
  iterate 2 exact Primrec.const _
  apply prCons
  iterate 2 apply prPair
  apply prFst
  apply prSnd
  exact Primrec.id
  iterate 2 apply prSnd
  exact Primrec.id
  iterate 2 exact Primrec.const _

private theorem primrec_scatter : Primrec (fun z : Parameters × Ground =>
    scatter (decode z.1) z.2.1 z.2.2) := by
  simp only [scatter,decode,Frame.minor,Frame.incident,Frame.mask,Frame.boxes,Frame.labels,
    Bool.toNat_false,Nat.zero_mul,Nat.zero_add,ite_true, if_true,Bool.false_eq_true,ite_false, if_false,rect,rankTerm,term]
  apply prEq
  iterate 2 apply prFst
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  apply prCons
  iterate 2 apply prPair
  apply prFst
  apply prSnd
  exact Primrec.id
  iterate 2 apply prSnd
  exact Primrec.id
  iterate 2 exact Primrec.const _
  apply prEq
  iterate 2 apply prFst
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  apply prAcross
  apply prLength
  apply prFst
  iterate 4 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prEq
  apply prFst
  iterate 2 apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prGet _
  iterate 5 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  apply prCons
  iterate 3 apply prPair
  exact Primrec.const _
  apply prPair
  apply prFst
  apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prPair
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  iterate 2 apply prSnd
  apply prFst
  exact Primrec.id
  iterate 3 exact Primrec.const _
  apply prCons
  iterate 3 apply prPair
  exact Primrec.const _
  apply prPair
  apply prFst
  apply prSnd
  apply prFst
  apply prSnd
  exact Primrec.id
  apply prPair
  exact Primrec.const _
  iterate 3 apply prSnd
  apply prFst
  apply prSnd
  exact Primrec.id
  iterate 2 apply prSnd
  exact Primrec.id
  apply prSub
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  exact Primrec.const _
  apply prAcross
  apply prLength
  apply prFst
  iterate 4 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prEq
  apply prGet _
  apply prFst
  iterate 3 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prAdd
  apply prMul
  iterate 3 apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prFst
  apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prGet _
  iterate 5 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  apply prCons
  iterate 3 apply prPair
  exact Primrec.const _
  apply prPair
  apply prFst
  apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prPair
  apply prSnd
  exact Primrec.id
  apply prAdd
  iterate 3 apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  exact Primrec.const _
  iterate 2 apply prSnd
  apply prFst
  exact Primrec.id
  iterate 3 exact Primrec.const _

private theorem primrec_collect : Primrec (fun z : Parameters × Ground =>
    collect (decode z.1) z.2.1 z.2.2) := by
  simp only [collect,decode,Frame.queries,read,active,label,plain,term]
  apply prEq
  iterate 2 apply prFst
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  apply prAppend
  apply prAcross
  apply prFst
  iterate 2 apply prSnd
  apply prFst
  exact Primrec.id
  apply prCons
  iterate 3 apply prPair
  exact Primrec.const _
  apply prPair
  exact Primrec.const _
  apply prPair
  apply prFst
  iterate 2 apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  exact Primrec.const _
  apply prSnd
  exact Primrec.id
  apply prGet _
  apply prFst
  iterate 4 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prAdd
  apply prMul
  iterate 2 apply prSnd
  apply prFst
  exact Primrec.id
  apply prFst
  iterate 2 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  apply prAcross
  iterate 3 apply prFst
  exact Primrec.id
  apply prAcross
  apply prFst
  iterate 2 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prCons
  iterate 2 apply prPair
  apply prEq
  iterate 2 apply prFst
  apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  exact Primrec.const _
  apply prPair
  exact Primrec.const _
  apply prPair
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prPair
  apply prFst
  iterate 2 apply prSnd
  apply prFst
  apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  exact Primrec.const _
  apply prPair
  exact Primrec.const _
  apply prPair
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prPair
  apply prFst
  iterate 2 apply prSnd
  apply prFst
  apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  iterate 3 apply prSnd
  apply prFst
  apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  iterate 2 apply prGet _
  iterate 5 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prAdd
  apply prMul
  iterate 2 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prFst
  iterate 2 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  exact Primrec.const _
  apply prAcross
  iterate 3 apply prFst
  exact Primrec.id
  apply prAcross
  apply prFst
  iterate 2 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prCons
  iterate 2 apply prPair
  apply prEq
  iterate 2 apply prFst
  apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  exact Primrec.const _
  apply prPair
  exact Primrec.const _
  apply prPair
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prPair
  apply prFst
  iterate 2 apply prSnd
  apply prFst
  apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  exact Primrec.const _
  apply prPair
  exact Primrec.const _
  apply prPair
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prPair
  apply prFst
  iterate 2 apply prSnd
  apply prFst
  apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  iterate 3 apply prSnd
  apply prFst
  apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  iterate 2 apply prGet _
  iterate 5 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prAdd
  apply prMul
  iterate 2 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prFst
  iterate 2 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  exact Primrec.const _

private theorem primrec_finish : Primrec (fun z : Parameters × Ground =>
    finish (decode z.1) z.2.1 z.2.2) := by
  simp only [finish,decode,Frame.incident,Frame.mask,Frame.boxes,Frame.labels,Bool.toNat_true,
    Nat.one_mul,reserve,term]
  apply prCons
  iterate 2 apply prPair
  apply prFst
  apply prSnd
  exact Primrec.id
  iterate 2 apply prSnd
  exact Primrec.id
  exact Primrec.const _
  apply prAcross
  apply prFst
  iterate 2 apply prSnd
  iterate 2 apply prFst
  exact Primrec.id
  apply prEq
  apply prGet _
  apply prFst
  iterate 3 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prAdd
  apply prMul
  apply prAdd
  apply prFst
  iterate 2 apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  apply prFst
  apply prSnd
  iterate 3 apply prFst
  exact Primrec.id
  apply prFst
  iterate 2 apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  exact Primrec.const _
  apply prCons
  iterate 3 apply prPair
  exact Primrec.const _
  apply prPair
  exact Primrec.const _
  apply prPair
  apply prFst
  iterate 2 apply prSnd
  apply prFst
  apply prSnd
  apply prFst
  exact Primrec.id
  apply prSnd
  exact Primrec.id
  iterate 2 apply prSnd
  apply prFst
  exact Primrec.id
  iterate 3 exact Primrec.const _

theorem primrec_terms : Primrec (fun z : Parameters × ℕ × Ground => terms (decode z.1) z.2.1 z.2.2) := by
  let u := fun z : Parameters × ℕ × Ground => (z.1,z.2.2)
  have hu : Primrec u := Primrec.fst.pair (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun z : Parameters × ℕ × Ground => z.2.1 := Primrec.fst.comp Primrec.snd
  apply (prEq hk (Primrec.const 0) (primrec_partials.comp hu)
    (prEq hk (Primrec.const 1) (primrec_mix.comp hu)
      (prEq hk (Primrec.const 2) (primrec_scatter.comp hu)
        (prEq hk (Primrec.const 3) (primrec_collect.comp hu) (primrec_finish.comp hu))))).of_eq
  rintro ⟨c,n,o⟩
  rcases n with _ | (_ | (_ | (_ | n))) <;> rfl

private theorem prSum : Primrec (List.sum : List ℕ → ℕ) := by
  apply (Primrec.list_foldr (Primrec.id (α:=List ℕ)) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x+·) ih

theorem primrec_coefficient : Primrec (fun z : List Term × Ground => coefficient z.1 z.2) := by
  apply prSum.comp
  apply Primrec.list_map Primrec.fst
  change Primrec (fun z : (List Term × Ground) × Term => if z.2.1 = z.1.2 then z.2.2 else 0)
  apply prEq
  apply prFst
  apply prSnd
  exact Primrec.id
  apply prSnd
  apply prFst
  exact Primrec.id
  iterate 2 apply prSnd
  exact Primrec.id
  exact Primrec.const _

theorem primrec_expandRoles : Primrec₂ expandRoles := by
  apply Primrec.list_flatMap Primrec.fst
  change Primrec (fun z : (List Role × ℕ) × Role => (List.range z.1.2).map fun k => (z.2,k))
  apply Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
  exact ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂

end
end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableGenerate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical matrix files for the five interchangeable stage gates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable
open InterchangeROMStage

theorem primrec_gateMatrix : Primrec₂ gateMatrix := by
  let z := fun v : Parameters × Frame.Table => (v.1.2.2.1)
  have hz : Primrec z := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have input : Primrec (fun v : Parameters × Frame.Table => expandRoles v.2.2.1 v.1.2.2.1) :=
    primrec_expandRoles.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hz
  have output : Primrec (fun v : Parameters × Frame.Table => expandRoles v.2.2.2 v.1.2.2.1) :=
    primrec_expandRoles.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hz
  have raw : Primrec fun v : Parameters × Frame.Table =>
      matrix (decode v.1) v.2.1 (expandRoles v.2.2.1 v.1.2.2.1) (expandRoles v.2.2.2 v.1.2.2.1) := by
    let make (v : (Parameters × Frame.Table) × Ground) := terms (decode v.1.1) v.1.2.1 v.2
    let feed (v : (Parameters × Frame.Table) × Ground) : Parameters × ℕ × Ground :=
      (v.1.1,v.1.2.1,v.2)
    have hfeed : Primrec feed := (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
    let selected (z : Parameters × ℕ × Ground) := terms (decode z.1) z.2.1 z.2.2
    have hm := Primrec.comp (f:=selected) (g:=feed) primrec_terms hfeed
    let coeff (v : List Term × Ground) := coefficient v.1 v.2
    let entry (v : ((Parameters × Frame.Table) × Ground) × Ground) := (make v.1,v.2)
    have hentry : Primrec entry := (hm.comp (Primrec.fst (α:=(Parameters × Frame.Table) × Ground) (β:=Ground))).pair Primrec.snd
    have entryCost := Primrec.comp (f:=coeff) (g:=entry) primrec_coefficient hentry
    have row : Primrec (fun z : (Parameters × Frame.Table) × Ground =>
        (expandRoles z.1.2.2.1 z.1.1.2.2.1).map (coefficient (make z))) :=
      Primrec.list_map (input.comp Primrec.fst) entryCost.to₂
    exact Primrec.list_map output row.to₂
  have norm : Primrec (fun z : ((Parameters × Frame.Table) × List ℕ) × ℕ => z.2 % z.1.1.1.2.1) :=
    Primrec.nat_mod.comp Primrec.snd (Primrec.fst.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  exact Primrec.list_map raw (Primrec.list_map Primrec.snd norm.to₂).to₂

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectGate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A selected template's five physical vector gates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open NearSquareRoot InterchangeROMRepair InterchangeROMStageTable InterchangeROMStage
  IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMTable

theorem primrec_selected_gateMatrix :
    Primrec₂ fun (x : Template.Data) (t : Frame.Table) => gateMatrix x.stageParameters t :=
  (primrec_gateMatrix.comp (primrec_stageParameters.comp Primrec.fst) Primrec.snd).to₂

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The repair command generated from a numeric interchange template

Every instruction is built from the stored characteristic, chart, check
matrix and shape. The same register count works for every finite template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code GeneratorSyntax CommonRegisters
  Interchange.Template

private theorem slots_pr : Primrec slots := Primrec.nat_add.comp
  (Primrec.nat_add.comp (Data.primrec_header 3) (Data.primrec_header 2)) (Data.primrec_header 3)

private theorem rows_pr : Primrec rows := Raw.primrec_rowCount.comp (Data.primrec_header 2)
private theorem checks_pr : Primrec checks := Raw.primrec_checkCount.comp (Data.primrec_header 2)
private theorem half_pr : Primrec half := Raw.primrec_halfCode.comp Data.primrec_modulusIndex

private theorem matrix_effective (k : LocalTable.Kind) : Effective ltr (fun x => matrixLeaf x k) :=
  LocalTable.Lift.effective_command_pr k Data.primrec_modulusIndex (Data.primrec_header 4) rows_pr checks_pr
    (Data.primrec_header 2) half_pr Data.primrec_repair

theorem stage_effective : Effective ltr stage := by
  apply InterchangeROMStage.effective_rawStage Data.primrec_roleFrame.to_comp
    (Primrec.succ.comp Data.primrec_modulusIndex).to_comp rows_pr.to_comp
    Data.primrec_selected_gateMatrix.to_comp Data.primrec_chart.to_comp
  exact OpcodeProgram.word_effective ((Data.primrec_header 1).to_comp.comp Computable.fst)
    (slots_pr.to_comp.comp Computable.fst) Computable.snd

private theorem sweep_effective (inverse : Bool) : Effective ltr (fun x => sweepLeaf x inverse) :=
  SweepBank.effective_command (Data.primrec_header 3).to_comp (Data.primrec_header 2).to_comp
    (Data.primrec_header 4).to_comp checks_pr.to_comp (Data.primrec_header 1).to_comp
    Data.primrec_modulusIndex.to_comp half_pr.to_comp (Computable.const inverse)

theorem correct_effective : Effective ltr correct := by
  have hpos : Computable (fun x : Data => List.range x.m) :=
    (Primrec.list_range.comp (Data.primrec_header 2)).to_comp
  have hr : Computable ranks := Generator.computable_rangeMap (Data.primrec_header 2).to_comp
    (Primrec.nat_add.to_comp.comp ((Data.primrec_header 3).to_comp.comp Computable.fst) Computable.snd).to₂
  have hi := computable_indices (Data.primrec_header 4).to_comp checks_pr.to_comp
  exact Correction.effective_nativeLeaf (Data.primrec_header 1).to_comp slots_pr.to_comp hr
    (Computable.const 0) hpos Data.primrec_modulusIndex.to_comp checks_pr.to_comp (Data.primrec_header 2).to_comp
    Data.primrec_repair.to_comp hi hi

theorem effective_commands : Effective ltr (fun z : Data × Leaf => commands z.1 z.2) := by
  apply effective_dispatch
  intro k
  cases k with
  | stage => exact stage_effective
  | correct => exact correct_effective
  | forward => exact sweep_effective false
  | backward => exact sweep_effective true
  | duplicate | extract | restore | copyCube | finish => exact matrix_effective _

/-- The register bound applies to every stored chart word and every input
size. The numerical capacities of the tapes are part of the execution bound. -/
theorem commands_within : ∃ R, 4 ≤ R ∧ ∀ x k, Within R (commands x k) := by
  obtain ⟨u,hu⟩ := OpcodeProgram.word_within
  obtain ⟨v,hv⟩ := Correction.nativeLeaf_within
  let R := max (max 4 u) (max v (max 3 Sweep.nativeRegs))
  have h4 : 4 ≤ R := by dsimp [R]; omega
  have hu' : u ≤ R := by dsimp [R]; omega
  have hv' : v ≤ R := by dsimp [R]; omega
  have hs : max 3 Sweep.nativeRegs ≤ R := by dsimp [R]; omega
  refine ⟨R,h4,?_⟩
  intro x k
  have mat (a) : Within R (matrixLeaf x a) :=
    RegisterSelect.within_mono h4 _ (LocalTable.Lift.command_within ..)
  have sw (inv) : Within R (sweepLeaf x inv) :=
    RegisterSelect.within_mono hs _ (SweepBank.command_within ..)
  cases k with
  | stage =>
    exact InterchangeROMStage.rawStage_within h4 _ _ _ _ _ _
      (fun w => RegisterSelect.within_mono hu' _ (hu _ _ w))
  | correct =>
    exact RegisterSelect.within_mono hv' _ (hv ..)
  | forward => exact sw false
  | backward => exact sw true
  | duplicate | extract | restore | copyCube | finish => exact mat _

theorem effective_program : Effective ltr program :=
  effective_repair effective_commands
    ((Primrec.nat_mul.comp (Data.primrec_header 4) rows_pr).to_comp)
    ((Sizes.primrec_pencilOrder.comp (Data.primrec_header 2)).to_comp)

theorem program_within : ∃ R, ∀ x, Within R (program x) := by
  obtain ⟨R,hR,h⟩ := commands_within
  exact ⟨R,fun x => Physical.command_within hR _ (h x) _⟩

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFamilyComponents
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binding the three physical center operations to the selected template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFamily

open IntegerMultiplication IntegerMultiplication.Code CommonRegisters GeneratorSyntax
  NearSquareRoot.Interchange NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeROMOuter NearSquareRoot.InterchangeROMRepair
  NearSquareRoot.InterchangeROMRepair.Physical

theorem effective_center {enter leave : Template.Data → Cmd}
    (he : Effective ltr enter) (hl : Effective ltr leave) : Effective ltr (center enter leave) :=
  effective_stage (Template.Data.primrec_header 1).to_comp (Template.Data.primrec_header 3).to_comp
    (Template.Data.primrec_header 2).to_comp he Selected.effective_program hl

theorem centered_registers {enter leave : Template.Data → Cmd} {E L : ℕ}
    (he : ∀ x, Within E (enter x)) (hl : ∀ x, Within L (leave x)) :
    ∃ R : ℕ, ∀ x, Within R (center enter leave x) := by
  obtain ⟨M,hm⟩ := Selected.program_within
  obtain ⟨S,hs⟩ := InterchangeROMStars.registers
  let R := max (max E L) (max (max 3 M) S)
  refine ⟨R,fun x => within_stage (by dsimp [R]; omega) ?_ ?_ ?_ ?_⟩
  · exact RegisterSelect.within_mono (by dsimp [R]; omega) _ (he x)
  · exact RegisterSelect.within_mono (by dsimp [R]; omega) _ (hm x)
  · exact RegisterSelect.within_mono (by dsimp [R]; omega) _ (hl x)
  · exact RegisterSelect.within_mono (by dsimp [R]; omega) _ (hs x.b x.a x.m)

theorem NativeFamily.ofComponents_q684_oai (F : InterchangeROMFront.Core) (enter leave : Template.Data → Cmd)
    (he : Effective ltr enter) (hl : Effective ltr leave)
    (E L : ℕ) (er : ∀ x, Within E (enter x)) (lr : ∀ x, Within L (leave x))
    (kb kc ku : ℕ) (c : ComponentRuns F enter leave kb kc ku) : Nonempty NativeFamily := by
  obtain ⟨k,exec⟩ := compile_native F
  obtain ⟨R,hr⟩ := centered_registers er lr
  refine ⟨NativeFamily.fromCenter F (center enter leave) R (max (F.degree+1) (stageDegree kb kc ku k))
    (effective_center he hl) hr (fun j t x legal => ?_)⟩
  obtain ⟨B,C,U,hn⟩ := c j t x legal
  have size := legal_width legal
  have guard := Template.Data.valid_contraction legal
  rw [← bank_width x] at guard
  have result := exec (p:=x.modulusIndex) (a:=x.a) (m:=x.m) (l:=x.labels) (n:=Raw.rowCount x.m)
    legal.1.2.2.1.two_le legal.1.2.2.2.2.2.1 size.1 size.2
    (Generator.targetExponent j) (by unfold Generator.targetExponent; positivity)
    x.calls B C U kb kc ku guard (enter x) (Selected.program x) (leave x) hn
  let degree := max (F.degree+1) (stageDegree kb kc ku k)
  let statement (p : ℕ) := InterchangeROMRecursion.Certified
    (InterchangeROMFrame.controller F.cmd (center enter leave x) x.b (positions x.a x.m))
    (fun i : ThickRequest (Packed (b:=x.b) (@value p)) degree =>
      ⌈(i.val.recordVolume : ℝ)*(i.val.width : ℝ)^Generator.targetExponent j⌉₊)
    (fun i => i.val.recordVolume) (fun i => (job x.b).issue i.val) (fun i => (job x.b).reply i.val)
  exact (congrArg statement (modulus legal)).mp result

end InterchangeROMFamily

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.InterchangeROMFamily.NativeFamily.ofComponents_q684_oai := @OAI.Computability.NearSquareRoot.InterchangeROMFamily.NativeFamily.ofComponents_q684_oai
