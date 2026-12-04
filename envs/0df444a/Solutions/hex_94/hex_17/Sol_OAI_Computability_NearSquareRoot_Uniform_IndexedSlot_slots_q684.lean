-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.slots_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:18.071262+00:00
-- url     : https://prove2.me/submissions/0c30c496-323b-41d3-989f-28256bddcd94

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_20.hex_8c.Def_OAIQ684N016
import Theorems.hex_3f.hex_d6.Thm_OAI_Computability_NearSquareRoot_Uniform_PublishedAttempt_slot_q684
import Theorems.hex_0e.hex_d7.Thm_OAI_Computability_NearSquareRoot_Uniform_SlotLayout_prepare_run_q684

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonTapes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a machine to a common set of physical tapes

Every extra head stays still and preserves the symbol under it. Thus embedding the old
tape indices preserves the exact step count. Each additional head contributes just its
initial position to the visited-cell count.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonTapes

open IntegerMultiplication TM
variable {A Q I J : Type} (e : I ↪ J)

theorem extend_off {B : Type} (f : I → B) (other : J → B) (j : J) (h : ¬ ∃ i, e i = j) :
    extend e f other j = other j := by simp [extend, h]

private theorem tape_skip (t : Tape A) : t.apply (t.view 0, .stay) = t := by
  cases t with
  | mk p v =>
    simp only [Tape.apply, Move.shift, add_zero, Tape.mk.injEq, true_and]
    funext i
    split <;> simp_all

theorem advance_config (m : Rule A Q I) (other : J → Tape A) (c : Config A Q I) :
    advance (rule e m) (config e other c) = (advance m c).map (config e other) := by
  simp only [advance, rule, config, Function.comp_def, extend_apply, Option.map_map]
  cases h : m c.pc (fun i => (c.tape i).view 0) with
  | none => rfl
  | some action =>
    rcases action with ⟨q, op⟩
    simp only [Option.map_some, Option.some.injEq, Config.mk.injEq, true_and]
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      simp only [extend_apply]
    · simp only [extend_off e _ _ _ h, tape_skip]

theorem trace (m : Rule A Q I) (other : J → Tape A) {c f : Config A Q I} {t : ℕ}
    (h : Trace (advance m) c t f) :
    Trace (advance (rule e m)) (config e other c) t (config e other f) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (by rw [advance_config, h]; rfl) ih

end CommonTapes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ShortWordSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prefix bounds for stack compilation

A uniform cap on the live height of a compiled stack gives one absolute
interval containing every physical head position, including the intermediate
step of the two-step compiler. Repeated visits consume no extra cells.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

section
variable {A Q I : Type} {m : TM.Rule A Q I} {lo hi : I → ℤ}
  {x y z : TM.Config A Q I} {s t : ℕ}

/-- Sequential calls on the same physical tapes share all previously visited cells
inside their common fences. Their clocks add. -/
theorem FencedRun.trans (left : FencedRun m lo hi x s y)
    (right : FencedRun m lo hi y t z) : FencedRun m lo hi x (s + t) z := by
  refine ⟨left.1.trans right.1, fun u hu c hx i => ?_⟩
  by_cases h : u ≤ s
  · exact left.2 u h c hx i
  obtain ⟨mid, first, last⟩ := trace_split hx (k := s) (by omega)
  have e := trace_endpoint_unique first left.1
  subst mid
  exact right.2 (u - s) (by omega) c last i

/-- Any record call of duration at most a local clock fits in that radius around its
starting heads. A new call can reuse these same intervals after restoring its heads. -/
theorem fencedRun_of_call_clock (run : Trace (TM.advance m) x t y) (clock : ℕ)
    (budget : t ≤ clock) (start : ∀ i,
      lo i + clock ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i - clock) :
    FencedRun m lo hi x t y := by
  refine ⟨run, fun u hu c hx i => ?_⟩
  obtain ⟨a, b⟩ := head_excursion hx i
  obtain ⟨c, d⟩ := start i
  omega

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSplitCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential fixed-tape machines

When the first rule halts, a single transition preserves all symbols and head
positions and enters the second machine. Both phases use the same tapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace TapeSequence

open IntegerMultiplication

variable {A Q R I : Type}

private theorem stay_same (T : TM.Tape A) : T.apply (T.view 0, .stay) = T := by
  cases T with
  | mk p v =>
    simp only [TM.Tape.apply, TM.Move.shift, add_zero, TM.Tape.mk.injEq, true_and]
    funext i
    split_ifs with h
    · rw [h]
    · rfl

variable (m : TM.Rule A Q I) (n : TM.Rule A R I) (entry : R)

private theorem first_step {c d : TM.Config A Q I} (h : TM.advance m c = some d) :
    TM.advance (rule m n entry) (relabel Sum.inl c) = some (relabel Sum.inl d) := by
  unfold TM.advance at *
  cases e : m c.pc (fun i => (c.tape i).view 0) with
  | none => simp [e] at h
  | some action =>
    rcases action with ⟨q, op⟩
    simp only [e, Option.map_some, Option.some.injEq] at h
    subst d
    simp [relabel, rule, e]

theorem first_trace {c d : TM.Config A Q I} {t : ℕ} (h : Trace (TM.advance m) c t d) :
    Trace (TM.advance (rule m n entry)) (relabel Sum.inl c) t (relabel Sum.inl d) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (first_step m n entry hs) ih

/-- Account for the transition that passes control between phases. -/
theorem handoff {c : TM.Config A Q I} (h : TM.advance m c = none) :
    TM.advance (rule m n entry) (relabel Sum.inl c) =
      some ⟨Sum.inr entry, c.tape⟩ := by
  have e : m c.pc (fun i => (c.tape i).view 0) = none := by
    simpa [TM.advance] using h
  simp [TM.advance, rule, relabel, e, stay_same]

private theorem second_step (c : TM.Config A R I) :
    TM.advance (rule m n entry) (relabel Sum.inr c) =
      (TM.advance n c).map (relabel Sum.inr) := by
  unfold TM.advance
  cases e : n c.pc (fun i => (c.tape i).view 0) <;> simp [relabel, rule, e]

theorem second_trace {c d : TM.Config A R I} {t : ℕ} (h : Trace (TM.advance n) c t d) :
    Trace (TM.advance (rule m n entry)) (relabel Sum.inr c) t (relabel Sum.inr d) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by rw [second_step, hs]; rfl) ih

/-- A complete run of the two machines, charging exactly one extra step.
The second starts with the absolute contents and head positions left by the first. -/
theorem run {a b : TM.Config A Q I} {c : TM.Config A R I} {s t : ℕ}
    (first : Trace (TM.advance m) a s b) (haltFirst : TM.advance m b = none)
    (second : Trace (TM.advance n) ⟨entry, b.tape⟩ t c) (haltSecond : TM.advance n c = none) :
    Trace (TM.advance (rule m n entry)) (relabel Sum.inl a) (s + 1 + t) (relabel Sum.inr c) ∧
      TM.advance (rule m n entry) (relabel Sum.inr c) = none := by
  refine ⟨((first_trace m n entry first).trans (.single (handoff m n entry haltFirst))).trans
    (second_trace m n entry second), ?_⟩
  rw [second_step, haltSecond]
  rfl

/-- Transport a fence through a control-only relabeling that preserves traces
up to their original terminal time. -/
private theorem relabel_fenced {S T : Type} {lo hi : I → ℤ}
    {p : TM.Rule A S I} {p' : TM.Rule A T I} (f : S → T)
    (liftTrace : ∀ {x y t}, Trace (TM.advance p) x t y →
      Trace (TM.advance p') (relabel f x) t (relabel f y))
    {x y t} (h : FencedRun p lo hi x t y) :
    FencedRun p' lo hi (relabel f x) t (relabel f y) := by
  refine ⟨liftTrace h.1, fun u hu c hx i => ?_⟩
  obtain ⟨d, hd, _⟩ := trace_split h.1 hu
  rw [trace_endpoint_unique hx (liftTrace hd)]
  exact h.2 u hu d hd i

/-- A common fence for both phases also bounds the handoff and the whole
composite trace, so its cell count is independent of the number of passes. -/
theorem run_fenced {lo hi : I → ℤ} {a b : TM.Config A Q I} {c : TM.Config A R I} {s t : ℕ}
    (first : FencedRun m lo hi a s b) (haltFirst : TM.advance m b = none)
    (second : FencedRun n lo hi ⟨entry, b.tape⟩ t c) :
    FencedRun (rule m n entry) lo hi (relabel Sum.inl a) (s + 1 + t) (relabel Sum.inr c) := by
  have switched := Trace.single (handoff m n entry haltFirst)
  have handoffs : FencedRun (rule m n entry) lo hi (relabel Sum.inl b) 1
      (relabel Sum.inr ⟨entry, b.tape⟩) := by
    refine ⟨switched, fun u hu d h i => ?_⟩
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
    · rw [trace_endpoint_unique h (.nil _)]
      exact first.2 s (by omega) b first.1 i
    · rw [trace_endpoint_unique h switched]
      exact first.2 s (by omega) b first.1 i
  exact ((relabel_fenced Sum.inl (first_trace m n entry) first).trans handoffs).trans
    (relabel_fenced Sum.inr (second_trace m n entry) second)

end TapeSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Time and radius of a physical trial slot

The alphabet and tape count are fixed. The raw tape widths and publication
length may grow with the input, while the two slot counters contribute only
their current offsets to the common radius.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotCost

variable (I : Type) [Fintype I]

/-- Charge both counter scans, both stationary handoffs, and the metered trial. -/
theorem time_le (i a : ℕ) :
    2*(i+a)+5+1+106*2^a+1+(2*(i+a)+5) ≤ 120*(2^a+i+a+1) := by omega

end Uniform.SlotCost

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotDispatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conditional phase dispatch for a physical scheduler slot

After preparing the workspace, run the trial on the same tapes. Acceptance
halts at the trial's output. A rejected trial passes the tapes to cleanup,
whose halting configuration is the completed retry.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotDispatch

open IntegerMultiplication TM
open TapeSequence (relabel)

variable {A P T C I : Type}

private theorem liftFenced {Q R : Type} {m : Rule A Q I} {M : Rule A R I} (f : Q → R)
    (step : ∀ x y, advance m x = some y → advance M (relabel f x) = some (relabel f y))
    {lo hi : I → ℤ} {x y t} (run : FencedRun m lo hi x t y) :
    FencedRun M lo hi (relabel f x) t (relabel f y) := by
  have lift {a b s} (h : Trace (advance m) a s b) : Trace (advance M) (relabel f a) s (relabel f b) := by
    induction h with
    | nil => exact .nil _
    | cons h _ ih => exact .cons (step _ _ h) ih
  refine ⟨lift run.1, fun j hj v prefixRun i => ?_⟩
  obtain ⟨w, hw, _⟩ := trace_split run.1 hj
  rw [trace_endpoint_unique prefixRun (lift hw)]
  exact run.2 j hj w hw i

section

variable (prep : Rule A P I) (trial : Rule A T I) (cleanup : Rule A C I)
    (beginTrial : T) (beginCleanup : C) (accept : T → Bool)
local notation "After" => after trial cleanup beginCleanup accept
local notation "Slot" => rule prep trial cleanup beginTrial beginCleanup accept

private theorem trial_advance (x : Config A T I) :
    advance After (relabel Sum.inl x) =
      match advance trial x with
      | some y => some (relabel Sum.inl y)
      | none => if accept x.pc then none else some ⟨Sum.inr beginCleanup, x.tape⟩ := by
  unfold advance
  cases h : trial x.pc (fun i => (x.tape i).view 0) with
  | some a => simp [after,relabel,h]
  | none =>
    cases e : accept x.pc <;> simp [after,relabel,h,e,SM.Action.apply_stay]

private theorem cleanup_advance (x : Config A C I) :
    advance After (relabel Sum.inr x) = (advance cleanup x).map (relabel Sum.inr) := by
  unfold advance
  cases h : cleanup x.pc (fun i => (x.tape i).view 0) <;> simp [after,relabel,h]

/-- Acceptance halts immediately after the trial. The sole extra tick
transfers control from preparation to the trial. -/
theorem run_accept {lo hi : I → ℤ} {x y : Config A P I} {z : Config A T I} {p t : ℕ}
    (pre : FencedRun prep lo hi x p y) (preHalt : advance prep y = none)
    (run : FencedRun trial lo hi ⟨beginTrial,y.tape⟩ t z)
    (stop : advance trial z = none) (ok : accept z.pc = true) :
    FencedRun Slot lo hi (relabel Sum.inl x) (p+1+t) ⟨.inr (.inl z.pc),z.tape⟩ ∧
      advance Slot ⟨.inr (.inl z.pc),z.tape⟩ = none := by
  have r := liftFenced (M := After) Sum.inl
    (fun a b h => by rw [trial_advance, h]) run
  have halt : advance After (relabel Sum.inl z) = none := by rw [trial_advance,stop,ok]; rfl
  exact ⟨TapeSequence.run_fenced _ _ _ pre preHalt r,
    (TapeSequence.run _ _ _ pre.1 preHalt r.1 halt).2⟩

/-- Rejection performs a second handoff to cleanup. All three phases and
both stationary handoff ticks stay inside the same per-tape fence. -/
theorem run_retry {lo hi : I → ℤ} {x y : Config A P I} {z : Config A T I} {w : Config A C I}
    {p t c : ℕ} (pre : FencedRun prep lo hi x p y) (preHalt : advance prep y = none)
    (run : FencedRun trial lo hi ⟨beginTrial,y.tape⟩ t z)
    (stop : advance trial z = none) (retry : accept z.pc = false)
    (clean : FencedRun cleanup lo hi ⟨beginCleanup,z.tape⟩ c w) (cleanHalt : advance cleanup w = none) :
    FencedRun Slot lo hi (relabel Sum.inl x) (p+1+t+1+c) ⟨.inr (.inr w.pc),w.tape⟩ ∧
      advance Slot ⟨.inr (.inr w.pc),w.tape⟩ = none := by
  have r := liftFenced (M := After) Sum.inl
    (fun a b h => by rw [trial_advance, h]) run
  have switched : advance After (relabel Sum.inl z) = some ⟨.inr beginCleanup,z.tape⟩ := by
    rw [trial_advance,stop,retry]; rfl
  have handoff : FencedRun After lo hi (relabel Sum.inl z) 1 ⟨.inr beginCleanup,z.tape⟩ := by
    refine ⟨.single switched,fun j hj v h i => ?_⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [trace_endpoint_unique h (.nil _)]
      exact run.2 t le_rfl z run.1 i
    · rw [trace_endpoint_unique h (.single switched)]
      exact run.2 t le_rfl z run.1 i
  have tail := liftFenced (M := After) Sum.inr
    (fun a b h => by rw [cleanup_advance,h]; rfl) clean
  have endHalt : advance After (relabel Sum.inr w) = none := by rw [cleanup_advance,cleanHalt]; rfl
  have full := (r.trans handoff).trans tail
  rw [show p+1+t+1+c = p+1+(t+1+c) by omega]
  exact ⟨TapeSequence.run_fenced _ _ _ pre preHalt full,
    (TapeSequence.run _ _ _ pre.1 preHalt full.1 endHalt).2⟩

end

end Uniform.SlotDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRoundExpose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exposing the round controller's head position as a unary word

Sweep the cursor left to its origin, writing one true bit per step. Then cross the
word in reverse while restoring the cursor. The blank just left of the word stops
the return sweep, leaving the unary output under its low-end head.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RoundExpose

open IntegerMultiplication TM

theorem faithful_output (n : ℕ) :
    (word n 0).view = SM.display (List.replicate n true) := by
  rw [word_at_zero, SM.display_loaded]

end RoundExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotTracks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running a physical transition table with a stationary auxiliary track

A cell's logical symbol is stored alongside address-dependent fence and snapshot
information. A local write updates both components, preserving any immutable
marks at the old address. Extending the rule to more heads costs no transitions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotTracks
open IntegerMultiplication TM
variable {A D Q J : Type}

private theorem update (write : A → D → D) (code : ℤ → A → D)
    (law : ∀ p a b, write b (code p a) = code p b) (t : Tape A) (a : A) (d : Move) :
    (tape code t).apply ((a,write a ((tape code t).view 0).2),d) = tape code (t.apply (a,d)) := by
  simp only [tape,Tape.apply,Tape.mk.injEq,true_and,add_zero]
  funext k
  split_ifs with h
  · rw [law]
    congr 2
    omega
  · congr 2
    omega

private theorem data_update {T : Type} (tag : ℤ → T) (t : Tape D) (v : D) (d : Move) :
    (dataTape tag t).apply ((((dataTape tag t).view 0).1,v),d) = dataTape tag (t.apply (v,d)) := by
  simp only [dataTape,Tape.apply,Tape.mk.injEq,true_and,add_zero]
  funext k
  split_ifs <;> congr 2 <;> omega

theorem advance_data {T : Type} (m : Rule D Q J) (tag : J → ℤ → T) (x : Config D Q J) :
    advance (dataRule m) (dataCfg tag x) = (advance m x).map (dataCfg tag) := by
  simp only [advance,dataRule,dataCfg,dataTape,Option.map_map]
  cases h : m x.pc (fun j => (x.tape j).view 0) with
  | none => rfl
  | some act =>
    obtain ⟨q,ops⟩ := act
    simp only [Option.map_some,Option.some.injEq,Function.comp_apply,dataCfg,Config.mk.injEq,true_and]
    funext j
    exact data_update (tag j) (x.tape j) (ops j).1 (ops j).2

theorem data_trace {T : Type} (m : Rule D Q J) (tag : J → ℤ → T) {x y t}
    (h : Trace (advance m) x t y) :
    Trace (advance (dataRule m)) (dataCfg tag x) t (dataCfg tag y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by rw [advance_data,hs];rfl) ih

end Uniform.SlotTracks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotErase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Erasing a scheduler tally and rewinding to its marked origin -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotErase
open IntegerMultiplication TM

variable {D : Type}

variable (clear : D → D) (origin : D → Bool) (code : ℤ → Option Bool → D)
    (hc : ∀ p b, clear (code p b) = code p none)
    (ho : ∀ p, origin (code p none) = decide (p=0))

include hc in
private theorem erase_step {k n : ℕ} (h : k<n) :
    advance (rule clear origin) (cfg code .scan k n k) = some (cfg code .scan (k+1) n (k+1 : ℕ)) := by
  simp only [advance,rule,cfg,SlotTracks.tape,interval,Int.add_zero,le_refl,Nat.cast_lt,
    h,and_self,ite_true, if_true,Option.isSome_some,Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
  funext j
  simp only [Tape.apply,Move.shift,Nat.cast_add,Nat.cast_one,Tape.mk.injEq,true_and,hc]
  funext d
  split_ifs <;> grind

private theorem turn (n : ℕ) :
    advance (rule clear origin) (cfg code .scan n n n) = some (cfg code .rewind n n n) := by
  unfold advance
  change Option.map _ (rule clear origin .scan _) = _
  simp only [rule,cfg,SlotTracks.tape,interval,Int.add_zero,lt_self_iff_false,and_false,ite_false, if_false,
    Option.isSome_none,Bool.false_eq_true,Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
  funext j
  simpa [cfg,SlotTracks.tape,interval] using SM.Action.apply_stay ((cfg code .scan n n n).tape ())

include ho in
private theorem back_step (k n : ℕ) :
    advance (rule clear origin) (cfg code .rewind n n (k+1 : ℕ)) = some (cfg code .rewind n n k) := by
  have absent (p : ℤ) : ¬ ((n : ℤ) ≤ p ∧ p < n) := by omega
  simp only [advance,rule,cfg,SlotTracks.tape,interval,absent,ite_false, if_false,Int.add_zero,ho,Nat.cast_add,
    Nat.cast_one,show (k : ℤ)+1 ≠ 0 by omega,
    decide_false,Bool.false_eq_true,Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
  funext j
  simp only [Tape.apply,Move.shift,Tape.mk.injEq]
  constructor
  · omega
  · funext d
    split_ifs <;> grind

include ho in
private theorem done_step (n : ℕ) :
    advance (rule clear origin) (cfg code .rewind n n 0) = some (cfg code .done n n 0) := by
  have absent (p : ℤ) : ¬ ((n : ℤ) ≤ p ∧ p < n) := by omega
  simp only [advance,rule,cfg,SlotTracks.tape,interval,absent,ite_false, if_false,Int.add_zero,ho,
    decide_true,ite_true, if_true,Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
  funext j
  simpa [cfg,SlotTracks.tape,interval,absent] using SM.Action.apply_stay ((cfg code .rewind n n 0).tape ())

include ho in
private theorem backwards (k n : ℕ) :
    Trace (advance (rule clear origin)) (cfg code .rewind n n k) (k+1) (cfg code .done n n 0) := by
  induction k with
  | zero => exact .single (done_step clear origin code ho n)
  | succ k ih => simpa [Nat.add_comm] using Trace.cons (back_step clear origin code ho k n) ih

include hc ho in
private theorem forwards (k d n : ℕ) (h : k+d=n) :
    Trace (advance (rule clear origin)) (cfg code .scan k n k) (d+1+(n+1)) (cfg code .done n n 0) := by
  induction d generalizing k with
  | zero => subst n; exact .cons (turn clear origin code _) (backwards clear origin code ho _ _)
  | succ d ih =>
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      (Trace.cons (erase_step clear origin code hc (show k<n by omega)) (ih (k+1) (by omega)))

include hc ho in
/-- The scan changes both the unary marks and the saved tally data, then returns
the head to its original position. The two changes of phase are charged. -/
theorem erase (n : ℕ) :
    Trace (advance (rule clear origin))
      ⟨.scan,fun _ => SlotTracks.tape code (RoundExpose.word n 0)⟩ (2*n+2)
      ⟨.done,fun _ => SlotTracks.tape code (RoundExpose.word 0 0)⟩ := by
  have H := forwards clear origin code hc ho 0 n n (by omega)
  have hz : interval n n 0 = RoundExpose.word 0 0 := by
    simp [interval,RoundExpose.word,Tape.mk.injEq]
    funext k; split_ifs <;> first | rfl | omega
  rw [show 2*n+2 = n+1+(n+1) by omega]
  have hi : interval 0 n 0 = RoundExpose.word n 0 := by simp [interval,RoundExpose.word]
  simpa only [cfg,Nat.cast_zero,hz,hi] using H

end Uniform.SlotErase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From distinct visited cells to fences for repeated attempts

Unit head movements force every intermediate address between the start and
current position to have been visited. A cardinal space bound thus gives fixed
intervals about the initial heads even when the individual visited sets differ
between attempts or input values.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform

open IntegerMultiplication TM

variable {A Q I : Type}

/-- A unit head visits every address between its initial and final positions. -/
theorem crosses {m : Rule A Q I} {x y : Config A Q I} {t : ℕ}
    (run : Trace (advance m) x t y) (i : I) (p : ℤ)
    (left : min (x.tape i).pos (y.tape i).pos ≤ p)
    (right : p ≤ max (x.tape i).pos (y.tape i).pos) :
    ∃ j ≤ t, ∃ z, Trace (advance m) x j z ∧ (z.tape i).pos = p := by
  induction run with
  | nil x => exact ⟨0, le_rfl, x, .nil _, by simpa using le_antisymm left right⟩
  | @cons x u y n step _ ih =>
    by_cases he : (x.tape i).pos = p
    · exact ⟨0,Nat.zero_le _,x,.nil _,he⟩
    · have hd := head_excursion (Trace.single step) i
      simp only [Nat.cast_one] at hd
      obtain ⟨k,hk,z,sub,hp⟩ := ih (by omega) (by omega)
      exact ⟨1+k,by omega,z,.cons step sub,hp⟩

/-- If at most `space` cells were visited, then each individual tape head
is always within that distance of its initial position. -/
theorem radius_of_visits {m : Rule A Q I} {x y : Config A Q I} {t k space : ℕ}
    (budget : VisitsAtMost m x t space) (hk : k ≤ t) (run : Trace (advance m) x k y) (i : I) :
    (x.tape i).pos - space ≤ (y.tape i).pos ∧ (y.tape i).pos ≤ (x.tape i).pos + space := by
  classical
  obtain ⟨v,hv,cover⟩ := budget
  let a := (x.tape i).pos
  let b := (y.tape i).pos
  let e := Function.Embedding.sectR i ℤ
  have hsub : (Finset.Icc (min a b) (max a b)).map e ⊆ v := by
    intro z hz
    obtain ⟨p,hp,hpz⟩ := Finset.mem_map.mp hz
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hp
    obtain ⟨j,hj,c,hc,hpos⟩ := crosses run i p hlo hhi
    subst z
    exact hpos ▸ cover j (hj.trans hk) c hc i
  have hc := (Finset.card_le_card hsub).trans hv
  rw [Finset.card_map, Int.card_Icc] at hc
  change a - space ≤ b ∧ b ≤ a + space
  omega

end Uniform

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_background _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_output _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scheduler cursor, unary candidate input, and binary clock tape layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM Timed
open _root_.OAI.Computability.NearSquareRoot.Uniform.Timed (mapTape)
variable {A Q I : Type} [DecidableEq I]

theorem clock_faithful (a : ℕ) :
    SM.faithful (ScheduleClock.cfg .initialize_ [] (List.replicate a true)).stack (clock a) := by
  intro b
  cases b
  · exact RoundExpose.faithful_output 0
  · exact RoundExpose.faithful_output a

theorem write_code (blank mark : A) (lit : PublishedAttempt.Symbol A) (l r : ℤ)
    (j : Bool × Bool) (p : ℤ) (u v : Option Bool) :
    write blank mark j v (code blank mark lit l r j p u) = code blank mark lit l r j p v := by
  obtain ⟨b,c⟩ := j
  cases b <;> cases c <;> rfl

theorem origin_code (blank mark : A) (lit : PublishedAttempt.Symbol A) (l r : ℤ)
    (b : Bool) (p : ℤ) : (code blank mark lit l r (b,true) p none).origin = decide (p=0) := rfl

section
variable (start : Q) (input : I → Tape A) (idx : I) (blank mark : A) (lit : PublishedAttempt.Symbol A)
    (lo hi : I → ℤ)
local notation "F" => frame start input idx blank mark lit lo hi
local notation "C" => code blank mark lit (lo idx) (hi idx)

theorem cursor_eq (i a u v : ℕ) (b : Bool) :
    F i a u v (.inl b) = SlotTracks.tape (C (b,false)) (RoundExpose.cursor (if b then a else i)) := by
  cases b <;> apply congrArg (Tape.mk _) <;> funext d
  · change (if decide ((i : ℤ)+d=0) then (some true,lit) else (none,lit)) =
      ((if decide ((i : ℤ)+d=0) then some true else none),lit)
    cases decide ((i : ℤ)+d=0) <;> rfl
  · change (if decide ((a : ℤ)+d=0) then (some true,lit) else (none,lit)) =
      ((if decide ((a : ℤ)+d=0) then some true else none),lit)
    cases decide ((a : ℤ)+d=0) <;> rfl

theorem tally_eq (i a u v : ℕ) (b : Bool) :
    F i a u v (.inr (tally idx b)) = SlotTracks.tape (C (b,true)) (RoundExpose.word (if b then v else u) 0) := by
  cases b <;>
    simp [frame,ScheduleMachine.counters,ScheduleMachine.mount,work,SlotTracks.dataCfg,SlotTracks.dataTape,
      tags,published,Release.active,Copy.beginCopy,Restart.start,Restart.active,Frontier.config,Frontier.tape,
      Rollback.snapshot,Rollback.origins,Tape.absolute,Attempt.entry,Timed.pack,Fence.marked,Fence.markedTape,
      tally,raw,clock,SlotTracks.tape,code,snapshotCell,mapTape,Tape.loaded]

theorem off_eq (i a u v u' v' : ℕ) (j : Axis I)
    (h : ¬ ∃ b : Bool, .inr (tally idx b) = j) : F i a u v j = F i a u' v' j := by
  cases j with
  | inl => rfl
  | inr j =>
    cases j with
    | none => rfl
    | some j =>
      cases j with
      | inl k =>
        have hne : k ≠ idx := fun e => h ⟨false, by rw [e]; rfl⟩
        simp [frame,ScheduleMachine.counters,ScheduleMachine.mount,work,SlotTracks.dataCfg,
          SlotTracks.dataTape,tags,published,Release.active,Copy.beginCopy,Restart.start,Restart.active,
          Frontier.config,Frontier.tape,Rollback.snapshot,Rollback.origins,Tape.absolute,Attempt.entry,
          Timed.pack,Fence.marked,raw,hne]
      | inr b =>
        cases b with
        | false => rfl
        | true => exact False.elim (h ⟨true,rfl⟩)

end
end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotPreparation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_background _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_output _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical preparation and retraction of both unary slot parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq I]

theorem extend_eq {B J K : Type} (e : J ↪ K) (f : J → B) (other g : K → B)
    (onPort : ∀ j, f j = g (e j)) (offPort : ∀ k, (¬∃ j, e j=k) → other k=g k) :
    CommonTapes.extend e f other = g := by
  funext k
  by_cases h : ∃ j, e j = k
  · obtain ⟨j,rfl⟩ := h
    rw [CommonTapes.extend_apply,onPort]
  · rw [CommonTapes.extend_off e _ _ _ h,offPort _ h]

variable (start : Q) (input : I → Tape A) (idx : I) (blank mark : A) (lit : PublishedAttempt.Symbol A)
    (lo hi : I → ℤ)
local notation "F" => frame start input idx blank mark lit lo hi
local notation "C" => code blank mark lit (lo idx) (hi idx)

private theorem remove_one (i a u v : ℕ) (b : Bool) :
    let n := if b then v else u
    let g := F i a (if b then u else 0) (if b then 0 else v)
    Trace (advance (removeOne idx blank mark b)) ⟨.scan,F i a u v⟩ (2*n+2) ⟨.done,g⟩ ∧
      advance (removeOne idx blank mark b) ⟨.done,g⟩ = none := by
  let n := if b then v else u
  let g := F i a (if b then u else 0) (if b then 0 else v)
  let e := one idx b
  let M := SlotErase.rule (write blank mark (b,true) none) Reset.Cell.origin
  let x : Config _ SlotErase.State Unit := ⟨.scan,fun _ => SlotTracks.tape (C (b,true)) (RoundExpose.word n 0)⟩
  let y : Config _ SlotErase.State Unit := ⟨.done,fun _ => SlotTracks.tape (C (b,true)) (RoundExpose.word 0 0)⟩
  let lift := CommonTapes.config (Q := SlotErase.State) e (F i a u v)
  have hx : lift x = ⟨.scan,F i a u v⟩ := by
    apply congrArg (Config.mk _)
    apply extend_eq
    · intro; exact (tally_eq start input idx blank mark lit lo hi i a u v b).symm
    · intro _ _; rfl
  have hy : lift y = ⟨.done,g⟩ := by
    apply congrArg (Config.mk _)
    apply extend_eq
    · intro k
      cases b
      · exact (tally_eq start input idx blank mark lit lo hi i a 0 v false).symm
      · exact (tally_eq start input idx blank mark lit lo hi i a u 0 true).symm
    · intro j h
      by_cases hh : ∃ c : Bool, Sum.inr (tally idx c) = j
      · obtain ⟨c,rfl⟩ := hh
        have ne : b ≠ c := fun he => h ⟨(),by rw [←he];rfl⟩
        dsimp only [g]
        rw [tally_eq,tally_eq]
        cases b <;> cases c <;> simp_all
      · exact off_eq start input idx blank mark lit lo hi _ _ _ _ _ _ _ hh
  change Trace (advance (CommonTapes.rule e M)) _ _ _ ∧ _
  rw [←hx,←hy]
  refine ⟨CommonTapes.trace _ _ _ (SlotErase.erase _ _ _ (fun p d => write_code _ _ _ _ _ _ p d none)
    (origin_code blank mark lit (lo idx) (hi idx) b) n),?_⟩
  change advance (CommonTapes.rule e M) (CommonTapes.config e (F i a u v) y) = none
  rw [CommonTapes.advance_config]
  rfl

theorem remove_run (i a : ℕ) :
    Trace (advance (remove idx blank mark)) ⟨.inl .scan,F i a i a⟩ (2*(i+a)+5)
      ⟨.inr .done,F i a 0 0⟩ ∧ advance (remove idx blank mark) ⟨.inr .done,F i a 0 0⟩ = none := by
  obtain ⟨first,hfirst⟩ := remove_one start input idx blank mark lit lo hi i a i a false
  obtain ⟨second,hsecond⟩ := remove_one start input idx blank mark lit lo hi i a 0 a true
  rw [show 2*(i+a)+5=(2*i+2)+1+(2*a+2) by omega]
  exact TapeSequence.run _ _ .scan first hfirst second hsecond

end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotLift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_background _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_output _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running a published attempt on the scheduler's physical tapes

The two cursor heads remain parked throughout the middle phase. The other
heads run the trial under an immutable tally track, including the published
output at the untagged output port.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLift

open IntegerMultiplication TM SlotLayout

variable {I D Q : Type}

variable (m : Rule D Q (Bank I)) (frame : Axis I → Tape (Option Bool × D))
    (tag : Bank I → ℤ → Option Bool)

@[simp] theorem mount_cursor (x : Config D Q (Bank I)) (b : Bool) :
    (mount frame tag x).tape (.inl b) = frame (.inl b) := by
  apply CommonTapes.extend_off
  simp [bankPort]

theorem mount_output {x : Config D Q (Bank I)} (blank : D) (bit : Bool → D) (z : List Bool)
    (outputTag : ∀ p, tag none p = none) (out : whole blank (z.map bit) (x.tape none)) :
    whole (none,blank) (z.map fun b => (none,bit b)) ((mount frame tag x).tape (.inr none)) := by
  rw [mount_bank]
  funext p
  change (tag none _,(x.tape none).absolute p) = _
  rw [outputTag,congrFun out p]
  cases p with
  | negSucc => rfl
  | ofNat k =>
    simp only [Tape.absolute,Tape.loaded,Int.sub_zero,List.getElem?_map]
    cases z[k]? <;> rfl

theorem fenced_run {x y : Config D Q (Bank I)} {t U R : ℕ}
    (run : Trace (advance m) x t y) (halt : advance m y = none)
    (space : VisitsAtMost m x t U) (hU : U ≤ R) (origin : ∀ j, (x.tape j).pos = 0)
    (parked : ∀ b : Bool, -(R : ℤ) ≤ (frame (.inl b)).pos ∧ (frame (.inl b)).pos ≤ R) :
    FencedRun (trial m) (fun _ => -(R : ℤ)) (fun _ => (R : ℤ)) (mount frame tag x) t (mount frame tag y) ∧
      advance (trial m) (mount frame tag y) = none := by
  have hist {x' : Config D Q (Bank I)} {k} (h : Trace (advance m) x k x') :
      Trace (advance (trial m)) (mount frame tag x) k (mount frame tag x') :=
    CommonTapes.trace _ _ _ (SlotTracks.data_trace _ _ h)
  refine ⟨⟨hist run, ?_⟩, ?_⟩
  · intro k hk c hc j
    obtain ⟨v,hv,_⟩ := trace_split run hk
    rw [trace_endpoint_unique hc (hist hv)]
    cases j with
    | inl b => simpa only [mount_cursor] using parked b
    | inr j =>
      rw [mount_bank]
      have hh := radius_of_visits space hk hv j
      rw [origin j] at hh
      change -(R : ℤ) ≤ (v.tape j).pos ∧ (v.tape j).pos ≤ R
      omega
  · unfold trial mount
    rw [CommonTapes.advance_config,SlotTracks.advance_data,halt]
    rfl

section

variable {A U : Type} [DecidableEq I]
variable (start : U) (input : I → Tape A) (idx : I) (blank mark : A)
    (lit : PublishedAttempt.Symbol A) (lo hi : I → ℤ) (i a : ℕ)
local notation "F" => SlotLayout.frame start input idx blank mark lit lo hi i a i a
local notation "X" => published start input idx blank mark lit lo hi i a

theorem mount_start : mount F (tags idx i a) X = ⟨(X).pc,F⟩ := by
  apply congrArg (Config.mk (X).pc)
  funext j
  cases j with
  | inl b => exact mount_cursor _ _ _ b
  | inr j => exact mount_bank _ _ _ j

theorem mount_reject {V : Type} (y : Config (PublishedAttempt.Symbol A) V (Bank I))
    (restore : y.tape = (X).tape) : (mount F (tags idx i a) y).tape = F := by
  funext j
  cases j with
  | inl b => exact mount_cursor _ _ _ b
  | inr j => rw [mount_bank,restore]; rfl

theorem cursor_range (R : ℕ) (hi' : i ≤ R) (ha : a ≤ R) (b : Bool) :
    -(R : ℤ) ≤ (F (.inl b)).pos ∧ (F (.inl b)).pos ≤ R := by
  rw [cursor_eq]
  cases b
  · change -(R : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) ≤ R
    omega
  · change -(R : ℤ) ≤ (a : ℤ) ∧ (a : ℤ) ≤ R
    omega

end

end Uniform.SlotLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotOrigins
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_background _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_output _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common fences for the physical tally passes and the prepared trial -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq I]
variable (start : Q) (input : I → Tape A) (idx : I) (blank mark : A) (lit : PublishedAttempt.Symbol A)
    (lo hi : I → ℤ)
local notation "F" => frame start input idx blank mark lit lo hi

theorem raw_origins (inputOrigin : ∀ j, (input j).pos=0) (i : ℕ) (j : I) :
    ((raw start input idx blank mark i).tape j).pos=0 := by
  simp only [raw]
  split <;> simp [inputOrigin]

theorem published_origins (inputOrigin : ∀ j, (input j).pos=0) (i a : ℕ) (j : Bank I) :
    ((published start input idx blank mark lit lo hi i a).tape j).pos=0 := by
  obtain _ | (j|b) := j
  · rfl
  · exact raw_origins start input idx blank mark inputOrigin i j
  · rfl

theorem frame_pos (inputOrigin : ∀ j, (input j).pos=0) (i a u v : ℕ) (j : Axis I) :
    0 ≤ (F i a u v j).pos ∧ (F i a u v j).pos ≤ (i+a : ℕ) := by
  cases j with
  | inl b =>
    rw [cursor_eq]
    cases b <;> simp [SlotTracks.tape,RoundExpose.cursor,RoundControl.cursor]
  | inr j =>
    have h := published_origins start input idx blank mark lit lo hi inputOrigin u v j
    change 0 ≤ ((published start input idx blank mark lit lo hi u v).tape j).pos ∧ _
    change _ ∧ ((published start input idx blank mark lit lo hi u v).tape j).pos ≤ (i+a : ℕ)
    simp [h]
    omega

theorem tally_fenced {P : Type} (m : Rule (Letter A) P (Axis I)) (inputOrigin : ∀ j, (input j).pos=0)
    (i a u v : ℕ) {s y R} (run : Trace (advance m) ⟨s,F i a u v⟩ (2*(i+a)+5) y)
    (room : 3*(i+a)+5 ≤ R) :
    FencedRun m (fun _ => -(R : ℤ)) (fun _ => R) ⟨s,F i a u v⟩ (2*(i+a)+5) y := by
  apply fencedRun_of_call_clock run _ le_rfl
  intro j
  obtain ⟨h1,h2⟩ := frame_pos start input idx blank mark lit lo hi inputOrigin i a u v j
  dsimp
  omega

end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_background _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_output _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One restarting scheduler executor, from a single indexed candidate machine

The candidate receives its index in unary on an ordinary data tape. Generation
and interpretation of the indexed code run under the binary budget clock.
At an unsuccessful return the input, both scheduler cursors, all scratch
tapes, and every absolute fence and snapshot mark equal their entry values.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot
open IntegerMultiplication TM SlotLayout
variable {A Q I : Type} [Fintype I] [DecidableEq I]

/-- A concrete instance of the per-slot scheduler interface. The input layout
and static fence widths depend only on the original multiplication input. -/
theorem slots_q684_oai [Finite A] (m : Rule A Q I) (start : Q) (input : I → Tape A)
    (idx src : I) (distinct : src ≠ idx) (blank mark : A) (rawBit : Bool → A)
    (lit : PublishedAttempt.Symbol A) (bit : Bool → PublishedAttempt.Symbol A)
    (decode : A → Option Bool) (empty : decode blank = none) (digits : ∀ b, decode (rawBit b) = some b)
    (lo hi : I → ℤ) (inputOrigin : ∀ j, (input j).pos = 0) (fits : ∀ j, lo j ≤ 0 ∧ 0 ≤ hi j)
    (pristine : (input src).absolute = fun _ => blank) (P : List Bool → Prop) (N : ℕ)
    (i a : ℕ) (correct : ∀ {t y}, Trace (advance m) (_root_.OAI.Computability.NearSquareRoot.Uniform.SlotLayout.raw start input idx blank mark i) t y →
      advance m y = none → ∃ z : List Bool, z.length ≤ N ∧ P z ∧ whole blank (z.map rawBit) (y.tape src)) :
    let R := SlotCost.radius I (∑ j, (hi j+1-lo j).toNat) N i a
    ScheduleMachine.AttemptReturns (none,lit) (some true,lit) entry
      (executor m start idx src blank mark decode bit) accepted
      (work start input idx blank mark lit lo hi 0 0) (fun _ => -(R : ℤ)) (fun _ => R)
      (fun _ y => ∃ z, P z ∧ whole (none,lit) (z.map fun b => (none,bit b)) (y.tape (.inr none)))
      (answer m start input idx blank mark lo hi) (fun j e => 120*(2^e+j+e+1)) i a := by
  let x := _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLayout.raw start input idx blank mark i
  let p := published start input idx blank mark lit lo hi i a
  let M := PublishedAttempt.rule m blank src decode bit
  let F := frame start input idx blank mark lit lo hi i a
  let W := ∑ j, (hi j+1-lo j).toNat
  let S := SlotCost.space I W a
  let U := S+1+Fintype.card (Bank I)*(8*S+2*N+7)
  let R := SlotCost.radius I W N i a
  let e := List.replicate a true
  let V := tags idx i a
  let mount := SlotLift.mount (Q := TrialPC Q I) (F i a) V
  have origin := raw_origins start input idx blank mark inputOrigin i
  have within : Fence.within lo hi x := fun j => by dsimp only [x]; rw [origin]; exact fits j
  have zero : (x.tape src).absolute = fun _ => blank := by simpa [x,_root_.OAI.Computability.NearSquareRoot.Uniform.SlotLayout.raw,distinct] using pristine
  obtain ⟨t,ht,y,tr,stop,cells,branch⟩ := PublishedAttempt.slot_q684 m blank rawBit src lo hi x within
    (origin src) e (clock a) zero (clock_faithful a) decode empty digits lit bit P N (fun h k => correct h k)
  have elen : e.length = a := List.length_replicate
  rw [elen] at ht cells branch
  change Trace (advance M) p t y at tr
  change VisitsAtMost M p t U at cells
  change (answer m start input idx blank mark lo hi i (2^a) = none ∧ _ ∧ y.tape=p.tape) ∨
    ((answer m start input idx blank mark lo hi i (2^a)).isSome ∧ _ ∧ _) at branch
  have room : 3*(i+a)+5 ≤ R := Nat.le_max_left _ _
  have fitsU : U ≤ R := Nat.le_max_right _ _
  have init : mount p = ⟨trialStart start,F i a⟩ :=
    SlotLift.mount_start start input idx blank mark lit lo hi i a
  obtain ⟨mid,halt⟩ := SlotLift.fenced_run M (F i a) V tr stop cells fitsU
    (published_origins start input idx blank mark lit lo hi inputOrigin i a)
    (SlotLift.cursor_range start input idx blank mark lit lo hi i a R (by omega) (by omega))
  change FencedRun _ _ _ (mount p) t (mount y) at mid
  rw [init] at mid
  obtain ⟨pre,prehalt⟩ := prepare_run_q684 start input idx blank mark lit lo hi i a
  have preF := tally_fenced start input idx blank mark lit lo hi _ inputOrigin i a 0 0 pre room
  have charge := SlotCost.time_le i a
  rcases branch with ⟨bad,reject,restored⟩ | ⟨ok,accept,z,hz,output⟩
  · have restore : (mount y).tape = F i a :=
      SlotLift.mount_reject start input idx blank mark lit lo hi i a y restored
    obtain ⟨clean,cleanhalt⟩ := remove_run start input idx blank mark lit lo hi i a
    have cleanF := tally_fenced start input idx blank mark lit lo hi _ inputOrigin i a i a clean room
    change FencedRun (remove idx blank mark) _ _ ⟨.inl .scan,F i a⟩ _ _ at cleanF
    rw [←restore] at cleanF
    obtain ⟨run,done⟩ := SlotDispatch.run_retry _ _ _ _ _ PublishedAttempt.accepted preF prehalt mid
      halt reject cleanF cleanhalt
    refine ⟨_,_,by dsimp only; omega,run,done,?_⟩
    rw [bad]
    exact ⟨rfl,rfl⟩
  · obtain ⟨run,done⟩ := SlotDispatch.run_accept _ _ _ _ (.inl .scan : Prep)
      PublishedAttempt.accepted preF prehalt mid halt accept
    refine ⟨_,_,by dsimp only; omega,run,done,?_⟩
    cases h : answer m start input idx blank mark lo hi i (2^a) with
    | none => simp [h] at ok
    | some v =>
      refine ⟨accept,z,hz,?_⟩
      exact SlotLift.mount_output (F i a) V lit bit z (fun _ => rfl) output

end Uniform.IndexedSlot

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.slots_q684_oai := @OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.slots_q684_oai
