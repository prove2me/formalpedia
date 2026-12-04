-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.StagingFallback.runs_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:23.740483+00:00
-- url     : https://prove2.me/submissions/240eb23c-8c37-47eb-a10a-e9af242c41d1

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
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
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_38.hex_30.Def_OAIQ684N018
import Definitions.hex_a4.hex_c7.Def_OAIQ684N021

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single tape measures the unsigned distance of an arbitrary physical head -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM

/-- The old sign is relevant only away from the origin sentinel. -/
theorem folded (p : ℤ) (neg : Bool) (known : p ≠ 0 → neg = decide (p<0)) (d : Move) :
    (p.natAbs : ℤ)+(foldMove (decide (p=0)) neg d).shift = ((p+d.shift).natAbs : ℤ) ∧
      (p+d.shift ≠ 0 → foldSign (decide (p=0)) neg d = decide (p+d.shift<0)) := by
  by_cases hz : p = 0
  · subst p
    cases d <;> decide +revert
  rw [known hz]
  constructor
  · by_cases hn : p < 0
    · cases d <;> simp [foldMove,Move.shift,flip,hz,hn,
        abs_of_nonpos (by omega : p ≤ 0), abs_of_nonpos (by omega : p + -1 ≤ 0),
        abs_of_nonpos (by omega : p+1 ≤ 0)] <;> omega
    · cases d <;> simp [foldMove,Move.shift,hz,hn,
        abs_of_nonneg (by omega : 0 ≤ p), abs_of_nonneg (by omega : 0 ≤ p + -1),
        abs_of_nonneg (by omega : 0 ≤ p+1)]
  · intro h
    simp only [foldSign, decide_eq_false hz, Bool.false_eq_true, ite_false, if_false]
    apply Bool.decide_congr
    cases d <;> simp [Move.shift] at * <;> omega

theorem side_natAbs (p : ℤ) (neg : Bool) (h : p ≠ 0 → neg = decide (p<0)) :
    side neg p.natAbs = p := by
  by_cases hp : p=0
  · subst p; cases neg <;> rfl
  · rw [h hp]
    cases p <;> simp [side]
    omega

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterReset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact erase-and-rewind trace on a marked visited interval. Static tracks
(such as previously installed fences) are carried unchanged. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Reset

open IntegerMultiplication IntegerMultiplication.TM

variable {A F : Type}

theorem atHead_apply {C : Type} (p : ℤ) (f : ℤ → C) (v : C) (d : Move) :
    (atHead p f).apply (v, d) =
      atHead (p + d.shift) (Function.update f p v) := by
  unfold atHead Tape.apply
  congr 1
  funext i
  simp only [Function.update_apply]
  by_cases h : i + d.shift = 0
  · simp [h, show p + d.shift + i = p by omega]
  · simp [h, show p + d.shift + i ≠ p by omega, show p + (i + d.shift) = p + d.shift + i by omega]

end Reset

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlign
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Following the absolute distance of a head with one physical tape -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM
variable {A Q I : Type}

theorem asAtHead (t : Tape A) : Reset.atHead t.pos t.absolute = t := by
  cases t with
  | mk p f => simp [Reset.atHead, Tape.absolute]

theorem stay (t : Tape A) : t.apply (t.view 0,.stay) = t := by
  generalize h : t.view 0 = v
  rw [← asAtHead t] at h ⊢
  simp only [Reset.atHead,add_zero] at h
  rw [← h, Reset.atHead_apply, Function.update_eq_self]
  simp [Move.shift]

theorem here (blank marker : A) (hne : blank ≠ marker) (p : ℤ) :
    (counter blank marker p.natAbs).view 0 = marker ↔ p = 0 := by
  by_cases h : p=0 <;> simp [counter,Reset.atHead,mark,h,hne]

theorem start [DecidableEq A] [DecidableEq I] (out : I) (blank marker : A)
    (m : Rule A Q I) (x : Config A Q I) (atZero : (x.tape out).pos = 0) :
    advance (rule out blank marker x.pc m) (initial x blank) =
      some (running out blank marker false x) := by
  change some _ = some _
  congr 1
  dsimp only [running,initial]
  rw [Config.mk.injEq]
  refine ⟨rfl,?_⟩
  funext i
  cases i with
  | some i => exact stay _
  | none =>
    change (Tape.loaded blank []).apply (marker,.stay) = counter blank marker (x.tape out).pos.natAbs
    rw [atZero]
    simp only [counter, Reset.atHead, Tape.loaded, Tape.apply, Move.shift, Int.natAbs_zero,
      Nat.cast_zero, add_zero, zero_add, Tape.mk.injEq, true_and]
    funext p
    cases p <;> simp [mark]

theorem tick [DecidableEq A] [DecidableEq I] (out : I) (blank marker : A) (hne : blank ≠ marker)
    (entry : Q) (m : Rule A Q I) {x y : Config A Q I} (old : advance m x = some y)
    (neg : Bool) (known : (x.tape out).pos ≠ 0 → neg = decide ((x.tape out).pos < 0)) :
    ∃ neg', ( (y.tape out).pos ≠ 0 → neg' = decide ((y.tape out).pos < 0)) ∧
      advance (rule out blank marker entry m) (running out blank marker neg x) =
        some (running out blank marker neg' y) := by
  cases h : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance,h] at old
  | some o =>
    rcases o with ⟨q',op⟩
    simp [advance,h] at old
    subst y
    let p := (x.tape out).pos
    let d := (op out).2
    obtain ⟨move,sgn⟩ := folded p neg known d
    refine ⟨_,sgn,?_⟩
    have hm := Bool.decide_congr (here blank marker hne (x.tape out).pos)
    change ((rule out blank marker entry m) (.run x.pc neg) _).map _ = _
    simp only [rule,running,banks,h,Option.map_some,Option.some.injEq,Config.mk.injEq]
    refine ⟨congrArg (fun b => Phase.run q' (foldSign b neg d)) hm,?_⟩
    funext i
    cases i with
    | some _ => rfl
    | none =>
      change (counter blank marker p.natAbs).apply
        ((counter blank marker p.natAbs).view 0,foldMove (decide ((counter blank marker p.natAbs).view 0 = marker)) neg d) =
          counter blank marker (p+d.shift).natAbs
      rw [hm]
      simp only [counter,Reset.atHead,add_zero]
      change (Reset.atHead _ _).apply _ = Reset.atHead _ _
      rw [Reset.atHead_apply,Function.update_eq_self,move]

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignRewind
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Returning the physical output head and clearing its distance counter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM

variable {A Q I : Type} [DecidableEq I]

private theorem readMove (p : ℤ) (f : ℤ → A) (d : Move) :
    (Reset.atHead p f).apply ((Reset.atHead p f).view 0,d) = Reset.atHead (p+d.shift) f := by
  change (Reset.atHead p f).apply (f (p+0),d) = _
  rw [add_zero,Reset.atHead_apply,Function.update_eq_self]

variable [DecidableEq A] (out : I) (blank marker : A) (entry : Q) (m : Rule A Q I)
local notation "M" => rule out blank marker entry m

/-- The first physical transition following a candidate halt selects output rewind. -/
theorem dispatch (neg : Bool) (x : Config A Q I) (halt : advance m x = none)
    (sign : (x.tape out).pos ≠ 0 → neg = decide ((x.tape out).pos < 0)) :
    advance M (running out blank marker neg x) =
      some (ret out blank marker neg x (x.tape out).pos.natAbs) := by
  simp [advance] at halt
  unfold advance rule running
  simp only [banks, halt, Option.map_some, Option.some.injEq]
  simp only [ret, Config.mk.injEq, true_and]
  funext i
  cases i with
  | none => exact stay _
  | some i =>
    simp only [banks, stay, outputAt]
    split
    · next h => subst i; rw [side_natAbs _ _ sign,asAtHead]
    · rfl

/-- One physical transition moves both the output and the folded distance counter
one cell toward the origin. Every other tape remains parked. -/
theorem rewindStep (hne : blank ≠ marker) (neg : Bool) (x : Config A Q I) (n : ℕ) :
    advance M (ret out blank marker neg x (n+1)) =
      some (ret out blank marker neg x n) := by
  have unmarked : (counter blank marker (n+1)).view 0 ≠ marker := by
    simp [counter,Reset.atHead,mark,hne]
    omega
  unfold advance ret rule
  simp only [banks,unmarked, decide_false, Bool.false_eq_true, ↓reduceIte,
    Option.map_some,Option.some.injEq]
  simp only [Config.mk.injEq, true_and]
  funext i
  cases i with
  | none =>
    change (counter blank marker (n+1)).apply ((counter blank marker (n+1)).view 0,.left) = _
    unfold counter
    rw [readMove]
    simp [banks,Move.shift]
  | some i =>
    by_cases h : i = out
    · subst i
      simp only [banks, outputAt, ↓reduceIte, readMove, side_step]
    · simp [banks, outputAt, h, stay]

/-- At distance zero the final transition erases the sentinel. -/
theorem finishStep (neg : Bool) (x : Config A Q I) :
    advance M (ret out blank marker neg x 0) = some (final out blank x) := by
  have atMarker : (counter blank marker 0).view 0 = marker := by
    simp [counter,Reset.atHead,mark]
  unfold advance rule ret
  simp only [banks,atMarker,decide_true, ↓reduceIte, Option.map_some,Option.some.injEq]
  simp only [final, Config.mk.injEq, true_and]
  funext i
  cases i with
  | none =>
    change (counter blank marker 0).apply (blank,.stay) = Tape.loaded blank []
    unfold counter
    rw [Reset.atHead_apply]
    simp only [Nat.cast_zero,Move.shift,add_zero,Reset.atHead,Tape.loaded,Tape.mk.injEq,true_and]
    funext k
    cases k <;> simp [mark,Function.update]
    tauto
  | some i =>
    change (outputAt out x (side neg 0) i).apply ((outputAt out x (side neg 0) i).view 0,.stay) =
      outputAt out x 0 i
    simp [stay, side]

theorem unwind (hne : blank ≠ marker) (neg : Bool) (x : Config A Q I) (n : ℕ) :
    Trace (advance M) (ret out blank marker neg x n) (n+1) (final out blank x) := by
  induction n with
  | zero => exact .single (finishStep out blank marker entry m neg x)
  | succ n ih =>
    simpa only [Nat.add_comm 1 (n+1)] using
      (Trace.cons (rewindStep out blank marker entry m hne neg x n) ih)

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact logical checkpoints of the folded-distance machine -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq A] [DecidableEq I]

theorem sim (out : I) (blank marker : A) (hne : blank ≠ marker) (entry : Q) (m : Rule A Q I)
    {x y : Config A Q I} {n : ℕ} (run : Trace (advance m) x n y) (neg : Bool) (known : Known out x neg) :
    ∃ neg', Known out y neg' ∧ Trace (advance (rule out blank marker entry m))
      (running out blank marker neg x) n (running out blank marker neg' y) := by
  induction run generalizing neg with
  | nil => exact ⟨neg,known,.nil _⟩
  | cons first _ ih =>
    obtain ⟨mid,hm,hs⟩ := tick out blank marker hne entry m first neg known
    obtain ⟨last,hl,tail⟩ := ih mid hm
    exact ⟨last,hl,.cons hs tail⟩

theorem checkpoint (out : I) (blank marker : A) (hne : blank ≠ marker) (m : Rule A Q I)
    {x y : Config A Q I} {n : ℕ} (zero : (x.tape out).pos=0) (run : Trace (advance m) x n y) :
    ∃ neg, Known out y neg ∧ Trace (advance (rule out blank marker x.pc m)) (initial x blank)
      (n+1) (running out blank marker neg y) := by
  obtain ⟨b,hb,actual⟩ := sim out blank marker hne x.pc m run false (by simp [Known,zero])
  exact ⟨b,hb,by simpa only [Nat.add_comm 1] using Trace.cons (start out blank marker m x zero) actual⟩

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignComplete
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Returning a halted output head to zero on the same public alphabet -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq A] [DecidableEq I]

/-- One setup step, one halt-dispatch step, one leftward step of the folded counter
per cell of distance, and one final step erasing the sentinel. -/
theorem complete (out : I) (blank marker : A) (hne : blank ≠ marker) (m : Rule A Q I)
    {x y : Config A Q I} {n : ℕ} (zero : (x.tape out).pos=0)
    (run : Trace (advance m) x n y) (halt : advance m y=none) :
    Trace (advance (rule out blank marker x.pc m)) (initial x blank)
      (n+(y.tape out).pos.natAbs+3) (final out blank y) := by
  obtain ⟨neg,sign,first⟩ := checkpoint out blank marker hne m zero run
  have last := (Trace.single (dispatch out blank marker x.pc m neg y halt sign)).trans
    (unwind out blank marker x.pc m hne neg y (y.tape out).pos.natAbs)
  convert first.trans last using 1
  all_goals try with_reducible_and_instances rfl
  omega

theorem time {G P J : Type} {m : Rule G P J} {x y : Config G P J} {n : ℕ}
    (out : J) (zero : (x.tape out).pos=0) (run : Trace (advance m) x n y) :
    n+(y.tape out).pos.natAbs+3 ≤ 2*n+3 := by
  obtain ⟨lo,hi⟩ := head_excursion run out
  rw [zero] at lo hi
  have h : (y.tape out).pos.natAbs ≤ n := by
    have h' : ((y.tape out).pos.natAbs : ℤ) ≤ n := by
      rw [Int.natCast_natAbs,abs_le]
      constructor <;> omega
    exact_mod_cast h'
  omega

theorem loaded {B P J : Type} [DecidableEq J] (out : J) (blank : B)
    (x : Config B P J) (z : List B) (data : whole blank z (x.tape out)) :
    ((final out blank x).tape (some out)) = Tape.loaded blank z := by
  change outputAt out x 0 out = _
  simp only [outputAt,↓reduceIte]
  rw [show (x.tape out).absolute = (Tape.loaded blank z).absolute from data]
  exact asAtHead (Tape.loaded blank z)

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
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
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Visited space of a folded follower and a return to the origin

Mapping every address on the designated tape to its absolute value covers the
follower head. A rewind that moves the two heads toward zero remains in these
same sets of addresses. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align
open IntegerMultiplication TM

variable {A B Q R I : Type}

/-- During an emulated transition all original head positions are preserved and
the follower head is exactly the distance of the designated head from zero. -/
theorem tracks_exact (out : I) (v : Config A Q I) (z : Config B R (Option I))
    (heads : ∀ i, (z.tape (some i)).pos = (v.tape i).pos)
    (follower : (z.tape none).pos = ((v.tape out).pos.natAbs : ℤ)) : Tracks out v z := by
  refine ⟨fun i _ => heads i, ?_, ?_, ?_, ?_⟩
  · rw [heads]; exact min_le_right _ _
  · rw [heads]; exact le_max_right _ _
  · rw [follower]; exact_mod_cast Nat.zero_le _
  · exact follower.le

/-- Original projected cells and absolute addresses of original cells cover
the alignment wrapper, including setup and all motion during the rewind. -/
theorem visits_of_prefixes {m : Rule A Q I} {machine : Rule B R (Option I)}
    {x : Config A Q I} {start : Config B R (Option I)} {n t cells : ℕ}
    (out : I) (origin : (x.tape out).pos = 0) (space : VisitsAtMost m x n cells)
    (prefixes : ∀ j ≤ t, ∀ z, Trace (advance machine) start j z →
      ∃ k ≤ n, ∃ v, Trace (advance m) x k v ∧ Tracks out v z) :
    VisitsAtMost machine start t (2*cells) := by
  classical
  obtain ⟨old,limit,cover⟩ := space
  let data : I × ℤ → Option I × ℤ := fun p => (some p.1,p.2)
  let folded : I × ℤ → Option I × ℤ := fun p => (none,p.2.natAbs)
  refine ⟨old.image data ∪ old.image folded, ?_, ?_⟩
  · have h₁ := Finset.card_union_le (old.image data) (old.image folded)
    have h₂ := Finset.card_image_le (s := old) (f := data)
    have h₃ := Finset.card_image_le (s := old) (f := folded)
    omega
  · intro j hj z run i
    obtain ⟨k,hk,v,sub,h⟩ := prefixes j hj z run
    have inside (p : ℤ) (h₁ : min 0 (v.tape out).pos ≤ p) (h₂ : p ≤ max 0 (v.tape out).pos) :
        (out,p) ∈ old := by
      obtain ⟨a,ha,w,run',hw⟩ := Uniform.crosses sub out p (origin ▸ h₁) (origin ▸ h₂)
      rw [← hw]
      exact cover a (ha.trans hk) w run' out
    cases i with
    | some i =>
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      by_cases hi : i = out
      · subst i
        exact ⟨_,inside _ h.output_lo h.output_hi,rfl⟩
      · exact ⟨_,cover k hk v sub i,by simp [data,h.parked i hi]⟩
    | none =>
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      let p := (z.tape none).pos
      have h₁ : 0 ≤ p := h.follower_lo
      have h₂ : p ≤ |(v.tape out).pos| := by simpa only [Int.natCast_natAbs] using h.follower_hi
      by_cases side : 0 ≤ (v.tape out).pos
      · rw [abs_of_nonneg side] at h₂
        exact ⟨_,inside p (by omega) (by omega),by simp [folded,abs_of_nonneg h₁,p]⟩
      · rw [abs_of_neg (by omega)] at h₂
        exact ⟨_,inside (-p) (by omega) (by omega),by simp [folded,abs_of_nonneg h₁,p]⟩

/-- To cover an exact simulation, it suffices to supply its checkpoints and
verify the rewind relative to its final running state. Time one is the first
logical checkpoint, after a stationary setup transition. -/
theorem visits_of_segments {m : Rule A Q I} {machine : Rule B R (Option I)}
    {x y : Config A Q I} {start last : Config B R (Option I)} {n back cells : ℕ}
    (out : I) (origin : (x.tape out).pos = 0) (space : VisitsAtMost m x n cells)
    (run : Trace (advance m) x n y) (setup : Tracks out x start)
    (logical : ∀ k ≤ n, ∃ v z, Trace (advance m) x k v ∧
      Trace (advance machine) start (k+1) z ∧ Tracks out v z)
    (finalCheckpoint : Trace (advance machine) start (n+1) last)
    (unwind : ∀ k ≤ back, ∀ z, Trace (advance machine) last k z → Tracks out y z) :
    VisitsAtMost machine start (n+1+back) (2*cells) := by
  apply visits_of_prefixes out origin space
  intro j hj z physical
  cases j with
  | zero =>
    have he := trace_endpoint_unique physical (.nil start)
    exact ⟨0,Nat.zero_le _,x,.nil _,he ▸ setup⟩
  | succ k =>
    by_cases h : k ≤ n
    · obtain ⟨v,expected,hr,hs,ht⟩ := logical k h
      exact ⟨k,h,v,hr,trace_endpoint_unique physical hs ▸ ht⟩
    · obtain ⟨mid,first,tail⟩ := trace_split physical (k := n+1) (by omega)
      obtain rfl := trace_endpoint_unique first finalCheckpoint
      exact ⟨n,le_rfl,y,run,unwind _ (by omega) _ tail⟩

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetAlignVisited
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct physical space for the folded output-position wrapper -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Align

open IntegerMultiplication TM
variable {A Q I : Type}
variable (out : I) (blank marker : A)

private theorem tracks_running (neg : Bool) (x : Config A Q I) :
    Tracks out x (running out blank marker neg x) :=
  tracks_exact _ _ _ (fun _ => rfl) rfl

variable [DecidableEq I]

private theorem tracks_ret (neg : Bool) (x : Config A Q I)
    (sign : (x.tape out).pos ≠ 0 → neg = decide ((x.tape out).pos < 0))
    (n : ℕ) (hn : n ≤ (x.tape out).pos.natAbs) :
    Tracks out x (ret out blank marker neg x n) := by
  have endPos := side_natAbs (x.tape out).pos neg sign
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · simp [ret,banks,outputAt,hi]
  · simp only [ret,banks,outputAt,↓reduceIte,Reset.atHead]
    cases neg <;> simp only [side, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  · simp only [ret,banks,outputAt,↓reduceIte,Reset.atHead]
    cases neg <;> simp only [side, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  · exact Int.natCast_nonneg _
  · exact Int.ofNat_le.mpr hn

private theorem tracks_final (x : Config A Q I) : Tracks out x (final out blank x) := by
  exact ⟨fun i hi => by simp [final,banks,outputAt,hi],
    by simp [final,banks,outputAt,Reset.atHead],
    by simp [final,banks,outputAt,Reset.atHead],le_rfl,Int.natCast_nonneg _⟩

variable [DecidableEq A] (entry : Q) (m : Rule A Q I)
local notation "M" => rule out blank marker entry m

/-- A partial rewind uses exactly as many steps as its decrease in unsigned distance. -/
theorem rewind_prefix (hne : blank ≠ marker) (neg : Bool) (v : Config A Q I) (n k : ℕ) (hk : k ≤ n) :
    Trace (advance M) (ret out blank marker neg v n) k (ret out blank marker neg v (n-k)) := by
  induction k generalizing n with
  | zero => simpa only [Nat.sub_zero] using Trace.nil (step := advance M) (ret out blank marker neg v n)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simpa only [Nat.succ_sub_succ_eq_sub, Nat.add_comm 1] using
        Trace.cons (rewindStep out blank marker entry m hne neg v n) (ih n (by omega))

/-- After the old machine halts, each prefix charges the other tapes to their
final old cells and charges the two moving heads to the old output path. -/
theorem tracks_unwind (hne : blank ≠ marker) (neg : Bool) (v : Config A Q I) (halt : advance m v = none)
    (sign : (v.tape out).pos ≠ 0 → neg = decide ((v.tape out).pos < 0))
    {k : ℕ} {z} (hk : k ≤ (v.tape out).pos.natAbs+2)
    (tr : Trace (advance M) (running out blank marker neg v) k z) : Tracks out v z := by
  cases k with
  | zero =>
    obtain rfl := trace_endpoint_unique tr (.nil _)
    exact tracks_running out blank marker neg v
  | succ k =>
    have enter := dispatch out blank marker entry m neg v halt sign
    by_cases going : k ≤ (v.tape out).pos.natAbs
    · have sub := rewind_prefix out blank marker entry m hne neg v _ k going
      obtain rfl := trace_endpoint_unique tr (by simpa only [Nat.add_comm 1] using Trace.cons enter sub)
      exact tracks_ret out blank marker neg v sign _ (Nat.sub_le ..)
    · obtain rfl : k = (v.tape out).pos.natAbs+1 := by omega
      have done := unwind out blank marker entry m hne neg v (v.tape out).pos.natAbs
      obtain rfl := trace_endpoint_unique tr (by simpa only [Nat.add_comm 1] using Trace.cons enter done)
      exact tracks_final out blank v

/-- The whole physical boot, execution, rewind and sentinel cleanup occupy at
most twice the number of distinct cells visited by the original machine. -/
theorem visits (hne : blank ≠ marker) (m : Rule A Q I) {x y : Config A Q I} {n cells : ℕ}
    (zero : (x.tape out).pos = 0) (run : Trace (advance m) x n y) (halt : advance m y = none)
    (space : VisitsAtMost m x n cells) :
    VisitsAtMost (rule out blank marker x.pc m) (initial x blank)
      (n+(y.tape out).pos.natAbs+3) (2*cells) := by
  obtain ⟨neg,sign,checkLast⟩ := checkpoint out blank marker hne m zero run
  have cover := visits_of_segments (machine := rule out blank marker x.pc m) out zero space run
    (start := initial x blank) (last := running out blank marker neg y)
    (back := (y.tape out).pos.natAbs+2)
    (tracks_exact _ _ _ (fun _ => rfl) (by change (0 : ℤ) = _; rw [zero]; rfl)) (fun k hk => ?_)
    checkLast
    (fun _ hk _ tail => tracks_unwind out blank marker x.pc m hne neg y halt sign hk tail)
  · convert cover using 1
    all_goals try with_reducible_and_instances rfl
    omega
  · obtain ⟨v,old,_⟩ := trace_split run hk
    obtain ⟨sn,_,steps⟩ := checkpoint out blank marker hne m zero old
    exact ⟨v,_,old,steps,tracks_running _ _ _ sn _⟩

end CommonAlphabet.Align

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetCode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-width encoding of finite tape alphabets

Every source symbol occupies a nonempty block over the three-symbol tape
alphabet `Option Bool`. A source blank occupies an entirely blank block.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet

namespace Code

variable {A : Type} (c : Code A)

/-- Physical address `q * width + j` carries digit `j` of source symbol `q`. -/
theorem getElem?_encodeList (xs : List A) (q : ℕ) (hq : q < xs.length) (j : Fin c.width) :
    (c.encodeList xs)[q * c.width + j.val]? = some (c.enc xs[q] j) := by
  induction xs generalizing q with
  | nil => simp at hq
  | cons x xs ih =>
    cases q with
    | zero =>
      simp only [encodeList_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero,
        List.getElem?_append_left (by simp : j.val < (c.block x).length)]
      simp [block]
    | succ q =>
      have ge : (c.block x).length ≤ (q+1) * c.width + j.val := by
        rw [length_block, Nat.succ_mul]
        omega
      rw [encodeList_cons, List.getElem?_append_right ge, length_block,
        Nat.succ_mul, show q * c.width + c.width + j.val - c.width = q * c.width + j.val by omega]
      exact ih _ (Nat.lt_of_succ_lt_succ hq)

end Code
end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Block contents on a bi-infinite physical tape -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A : Type} (c : Code A)

theorem address_injective (p q : ℤ) (d e : Fin c.width) :
    p * c.width + d.val = q * c.width + e.val ↔ p = q ∧ d = e := by
  have div (p : ℤ) (d : Fin c.width) : (p * c.width + d.val) / c.width = p := by
    rw [add_comm, Int.add_mul_ediv_right _ _ (by exact_mod_cast c.pos.ne'),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast d.isLt), zero_add]
  constructor
  · intro he
    have hp : p = q := by rw [← div p d, he, div]
    subst q
    exact ⟨rfl, Fin.ext (by exact_mod_cast add_left_cancel he)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem tape_read {G : Type} (T : TM.Tape G) : T.absolute T.pos = T.view 0 := by
  simp [TM.Tape.absolute]

theorem idleWrite {G : Type} (S : TM.Tape G) (m : TM.Move) (p : ℤ) :
    (S.apply (S.view 0,m)).absolute p = S.absolute p := by
  rw [TM.Tape.absolute_apply]
  split
  · next he => rw [he, tape_read]
  · rfl

theorem written_zero {S T} (h : SameCells c S T) (a : A) : Written c S T a 0 := by
  intro p d
  simpa using h p d

theorem written_succ {S T a} (j : Fin c.width) (h : Written c S T a j.val)
    (headAt : S.pos = T.pos * c.width + j.val) :
    Written c (S.apply (c.enc a j, .right)) T a (j.val+1) := by
  intro p d
  simp only [TM.Tape.absolute_apply, headAt, address_injective]
  rw [h p d]
  by_cases hp : p = T.pos
  · subst p
    by_cases he : d = j
    · subst d; simp
    · simp only [he, and_false, ite_false, if_false, true_and]
      split <;> split <;> simp_all [Fin.ext_iff] <;> omega
  · simp [hp]

theorem written_full {S T a} (h : Written c S T a c.width) (m : TM.Move) :
    SameCells c S (T.apply (a,m)) := by
  intro p d
  rw [h, TM.Tape.absolute_apply]
  by_cases e : p = T.pos <;> simp [e, d.isLt]

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetMachine
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit physical controller for fixed-width alphabet blocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type}

variable (c : Code A)

theorem aligned (a : TM.Move) :
    1 + (turn₁ a).shift + (turn₂ a).shift = a.shift := by cases a <;> rfl

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetSweep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building a physical trace of a block sweep from its individual transitions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {G P I : Type}

theorem sweep (m : TM.Rule G P I) (n : ℕ) (stage : ℕ → P)
    (Inv : ℕ → (I → TM.Tape G) → Prop) (S : I → TM.Tape G) (start : Inv 0 S)
    (step : ∀ j, j < n → ∀ T, Inv j T → ∃ T',
      TM.advance m ⟨stage j,T⟩ = some ⟨stage (j+1),T'⟩ ∧ Inv (j+1) T') :
    ∃ T', Trace (TM.advance m) ⟨stage 0,S⟩ n ⟨stage n,T'⟩ ∧ Inv n T' := by
  suffices h : ∀ j ≤ n, ∃ T', Trace (TM.advance m) ⟨stage 0,S⟩ j ⟨stage j,T'⟩ ∧ Inv j T' from
    h n le_rfl
  intro j hj
  induction j with
  | zero => exact ⟨S, .nil _, start⟩
  | succ j ih =>
    obtain ⟨T,run,hT⟩ := ih (by omega)
    obtain ⟨T',next,hT'⟩ := step j (by omega) T hT
    exact ⟨T',run.trans (.single next),hT'⟩

theorem sweepAt {w : ℕ} (hw : 0 < w) (m : TM.Rule G P I) (stage : Fin w → P) (done : P)
    (Inv : ℕ → (I → TM.Tape G) → Prop) (S : I → TM.Tape G) (start : Inv 0 S)
    (step : ∀ j : Fin w, ∀ T, Inv j.val T → ∃ T',
      TM.advance m ⟨stage j,T⟩ = some ⟨atIndex w stage done (j.val+1),T'⟩ ∧ Inv (j.val+1) T') :
    ∃ T', Trace (TM.advance m) ⟨stage ⟨0,hw⟩,S⟩ w ⟨done,T'⟩ ∧ Inv w T' := by
  have h := sweep m w (atIndex w stage done) Inv S start fun j hj T hT => by
    simpa only [atIndex, hj, ↓reduceDIte] using step ⟨j,hj⟩ T hT
  simpa only [atIndex, hw, ↓reduceDIte, Nat.lt_irrefl] using h

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetExpand
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Expanding a physical input stream into fixed-width alphabet blocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Expand
open IntegerMultiplication TM
variable {A B : Type}

theorem word_nat (blank : B) (xs : List B) (j : ℕ) :
    word blank xs j = xs[j]?.getD blank := by simp [word, Tape.loaded, Tape.absolute]

theorem word_neg (blank : B) (xs : List B) : word blank xs (-1) = blank := rfl

theorem marked_step (blank : B) (xs : List B) (j : ℕ) (v : B) (read : word blank xs j = v) :
    Function.update (marked blank xs j) (j:ℤ) v = marked blank xs (j+1) := by
  funext p
  by_cases he : p = j
  · subst p
    simp [marked,read]
  · by_cases hl : p < j
    · simp [Function.update, marked, he, hl, show p ≤ (j : ℤ) by omega]
    · simp [Function.update, marked, he, hl, show ¬p ≤ (j : ℤ) by omega]

@[simp] theorem marked_all (blank : B) (xs : List B) : marked blank xs xs.length = word blank xs := by
  funext p
  by_cases hp : p < xs.length
  · simp [marked, hp]
  · have hg := (Nat.cast_nonneg xs.length : (0:ℤ) ≤ xs.length)
    lift p to ℕ using (by omega)
    simp [marked, hp, word_nat, List.getElem?_eq_none (by omega : xs.length ≤ p)]

theorem step {P : Type} (m : Rule B P Bool) (q q' : P) (s d : ℤ) (f g : ℤ → B)
    (v : B) (a b : Move)
    (h : m q (pair (f s) (g d)) = some (q', pair (f s,a) (v,b))) :
    advance m (cfg q s d f g) =
      some (cfg q' (s+a.shift) (d+b.shift) f (Function.update g d v)) := by
  unfold advance
  have hread : (fun i => ((cfg q s d f g).tape i).view 0) = pair (f s) (g d) := by
    funext i
    cases i <;> simp [cfg,pair,Reset.atHead]
  rw [hread]
  change (m q (pair (f s) (g d))).map _ = _
  rw [h]
  simp only [Option.map_some, Option.some.injEq, cfg, Config.mk.injEq, true_and]
  funext i
  cases i <;> simp [pair,Reset.atHead_apply,Function.update_eq_self]

theorem move {P : Type} (m : Rule B P Bool) (q q' : P) (s d : ℤ) (f g : ℤ → B)
    (a b : Move)
    (h : m q (pair (f s) (g d)) = some (q', pair (f s,a) (g d,b))) :
    advance m (cfg q s d f g) = some (cfg q' (s+a.shift) (d+b.shift) f g) := by
  simpa only [Function.update_eq_self] using step m q q' s d f g (g d) a b h

/-- A complete fixed-length scan between two known configurations, assembled from unit moves. -/
theorem steps {G P I : Type} (m : Rule G P I) (F : ℕ → Config G P I) (n : ℕ)
    (h : ∀ j, j < n → advance m (F j) = some (F (j+1))) :
    Trace (advance m) (F 0) n (F n) := by
  induction n with
  | zero => exact .nil _
  | succ k ih => exact (ih fun j hj => h j (by omega)).trans (.single (h k (by omega)))

end CommonAlphabet.Expand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetExpandRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact run and return-to-origin theorem for stream expansion -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Expand
open IntegerMultiplication TM
variable {A B : Type} (c : Code A) (parse : B → Option A) (put : Option Bool → B)

private theorem emit (blank : B) (xs : List A) (i : ℕ) (hi : i < xs.length) (f : ℤ → B) :
    let out := (c.encodeList xs).map put
    Trace (advance (rule c parse put))
      (cfg (.emit xs[i] (first c)) (i+1 : ℕ) (i*c.width : ℕ) f (marked blank out (i*c.width)))
      c.width (cfg .scan (i+1 : ℕ) ((i+1)*c.width : ℕ) f (marked blank out ((i+1)*c.width))) := by
  let out := (c.encodeList xs).map put
  let F (k : ℕ) : Config B (Phase A c.width) Bool := cfg (atIndex c.width (.emit xs[i]) .scan k)
    (i+1 : ℕ) (i*c.width+k : ℕ) f (marked blank out (i*c.width+k))
  have run := steps (rule c parse put) F c.width fun k hk => by
    let j : Fin c.width := ⟨k,hk⟩
    have get : word blank out (i*c.width+k : ℕ) = put (c.enc xs[i] j) := by
      rw [word_nat]
      simp only [out, List.getElem?_map]
      change ((c.encodeList xs)[i*c.width+j.val]?.map put).getD blank = _
      rw [c.getElem?_encodeList xs i hi j]
      rfl
    have one := step (rule c parse put) (.emit xs[i] j) (atIndex c.width (.emit xs[i]) .scan (k+1))
      (i+1 : ℕ) (i*c.width+k : ℕ) f (marked blank out (i*c.width+k)) (put (c.enc xs[i] j))
      .stay .right rfl
    rw [marked_step blank out _ _ get] at one
    simpa [F, atIndex, hk, j, Move.shift, add_assoc] using one
  simpa [F, atIndex, c.pos, first, Nat.succ_mul, out] using run

private theorem forward (blank : B) (xs : List A) (f : ℤ → B)
    (read : ∀ j : ℕ, parse (f j) = xs[j]?) (j : ℕ) (hj : j ≤ xs.length) :
    let out := (c.encodeList xs).map put
    Trace (advance (rule c parse put)) (cfg .scan 0 0 f (fun _ => blank)) ((c.width+1)*j)
      (cfg .scan j (j*c.width : ℕ) f (marked blank out (j*c.width))) := by
  intro out
  induction j with
  | zero => simp [out]; exact .nil _
  | succ j ih =>
    have hj' : j < xs.length := by omega
    have get : parse (f j) = some xs[j] := (read j).trans (List.getElem?_eq_getElem hj')
    have start := move (rule c parse put) .scan (.emit xs[j] (first c)) j (j*c.width : ℕ)
      f (marked blank out (j*c.width)) .right .stay (by simp [rule, pair, get])
    have h := (ih (by omega)).trans ((Trace.single (by simpa [Move.shift] using start)).trans
      (emit c parse put blank xs j hj' f))
    simpa only [Nat.mul_succ, Nat.add_comm 1 c.width] using h

private theorem skip (u d : ℤ) (f g : ℤ → B) :
    Trace (advance (rule c parse put)) (cfg (.skip (first c)) u d f g)
      c.width (cfg .back u (d-c.width) f g) := by
  let F (k : ℕ) : Config B (Phase A c.width) Bool := cfg (atIndex c.width .skip .back k) u (d-k) f g
  have run := steps (rule c parse put) F c.width fun k hk => by
    let j : Fin c.width := ⟨k,hk⟩
    have one := move (rule c parse put) (.skip j) (atIndex c.width .skip .back (k+1))
      u (d-k) f g .stay .left rfl
    simpa [F, atIndex, hk, j, Move.shift, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using one
  simpa [F, atIndex, c.pos, first] using run

private theorem backward (xs : List A) (f g : ℤ → B)
    (read : ∀ j : ℕ, parse (f j) = xs[j]?) (stop : parse (f (-1)) = none)
    (j : ℕ) (hj : j ≤ xs.length) :
    Trace (advance (rule c parse put)) (cfg .back ((j:ℤ)-1) (j*c.width : ℕ) f g)
      ((c.width+1)*j+1) (cfg .done 0 0 f g) := by
  induction j with
  | zero =>
    have h := move (rule c parse put) .back .done (-1) 0 f g .right .stay
      (by simp [rule,pair,stop])
    simpa [Move.shift] using Trace.single h
  | succ j ih =>
    have hj' : j < xs.length := by omega
    have get : parse (f j) = some xs[j] := (read j).trans (List.getElem?_eq_getElem hj')
    have h := move (rule c parse put) .back (.skip (first c)) j ((j+1)*c.width : ℕ) f g
      .left .stay (by simp [rule,pair,get])
    have sk := skip c parse put ((j:ℤ)-1) ((j+1)*c.width : ℕ) f g
    have t := (Trace.single (by simpa [Move.shift, sub_eq_add_neg] using h)).trans
      ((by simpa [Nat.succ_mul,sub_eq_add_neg,add_mul] using sk : Trace _ _ _ _).trans (ih (by omega)))
    convert t using 1 <;> first | (with_reducible_and_instances rfl) | (simp [Nat.mul_succ])
    omega

/-- A public letter stream can use ordinary zero, one and separator symbols. The decoder of
a legal source cell determines its block. Blank is the scan delimiter in both directions.
The final source and destination are *loaded* tapes with both heads back at zero. -/
theorem run (blank : B) (xs : List A) (input : List B) (empty : parse blank = none)
    (read : ∀ j : ℕ, parse (word blank input j) = xs[j]?) :
    let m := rule c parse put
    let start : Config B (Phase A c.width) Bool :=
      ⟨.scan, pair (Tape.loaded blank input) (Tape.loaded blank [])⟩
    let finish : Config B (Phase A c.width) Bool :=
      ⟨.done, pair (Tape.loaded blank input) (Tape.loaded blank ((c.encodeList xs).map put))⟩
    Trace (advance m) start (2*(c.width+1)*xs.length+2) finish ∧ advance m finish = none := by
  let f := word blank input
  let out := (c.encodeList xs).map put
  have len : out.length = xs.length*c.width := by simp [out]
  have sim := forward c parse put blank xs f read xs.length le_rfl
  change Trace (advance (rule c parse put)) _ _ (cfg .scan _ _ f (marked blank out _)) at sim
  rw [← len, marked_all] at sim
  have get : parse (f xs.length) = none := by simpa using read xs.length
  have pivot := move (rule c parse put) .scan .back xs.length (xs.length*c.width : ℕ) f
    (word blank out) .left .stay (by simp [rule,pair,get])
  have back := backward c parse put xs f (word blank out) read
    (by simpa [f,word_neg] using empty) xs.length le_rfl
  have trace := sim.trans ((Trace.single (by simpa [← len, Move.shift, sub_eq_add_neg] using pivot)).trans
    (by simpa [← len, sub_eq_add_neg] using back : Trace _ _ _ _))
  have atZero (v : List B) : Reset.atHead 0 (word blank v) = Tape.loaded blank v := by
    simp [Reset.atHead, word, Tape.loaded, Tape.absolute]
  have blankAt : Reset.atHead 0 (fun _ : ℤ => blank) = Tape.loaded blank [] := by
    suffices word blank [] = fun _ : ℤ => blank by rw [← this, atZero]
    funext p
    cases p <;> simp [word,Tape.loaded,Tape.absolute]
  refine ⟨?_, rfl⟩
  convert trace using 1 <;> first | simp [cfg, f, out, atZero, blankAt] | ring

end CommonAlphabet.Expand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIO
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_done _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_emit _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_prev _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A two-tape fixed-width decoder

Each scan reads a complete code block from tape `false` and advances once per
cell. A decoded bit is written on tape `true`. After the terminal block, the
contiguous output bits guide the return of both physical heads to the origin.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Compact

open IntegerMultiplication TM

variable {A B : Type} (c : Code A)

variable (digit : B → Option Bool) (decode : A → Option Bool) (bit : Bool → B)
    (isBlank : B → Bool)

local notation "M" => rule c digit decode bit isBlank

private theorem writeStep {q q' : Phase c.width} {f g : ℤ → B} {p h : ℤ}
    (v : B) (s d : Move)
    (hh : ∀ a : Bool → B, a false = f p → a true = g h →
      M q a = some (q',ops (a false,s) (v,d))) :
    advance M (config q f g p h) =
      some (config q' f (Function.update g h v) (p+s.shift) (h+d.shift)) := by
  let a (i : Bool) := ((tapes f g p h) i).view 0
  have hs : a false = f p := by simp [a,tapes,Reset.atHead]
  have hd : a true = g h := by simp [a,tapes,Reset.atHead]
  change (M q a).map _ = _
  rw [hh a hs hd]
  simp only [Option.map_some, Option.some.injEq]
  congr 1
  funext i
  cases i
  · simpa [config,tapes,ops,hs,Function.update_eq_self] using
      Reset.atHead_apply p f (a false) s
  · exact Reset.atHead_apply h g v d

private theorem moveStep {q q' : Phase c.width} {f g : ℤ → B} {p h : ℤ}
    (s d : Move)
    (hh : ∀ a : Bool → B, a false = f p → a true = g h →
      M q a = some (q',ops (a false,s) (a true,d))) :
    advance M (config q f g p h) = some (config q' f g (p+s.shift) (h+d.shift)) := by
  simpa only [Function.update_eq_self] using writeStep c digit decode bit isBlank (q := q) (q' := q')
    (p := p) (h := h) (f := f) (g := g) (g h) s d
    (by intro a hx hy; rw [← hy]; exact hh a hx hy)

private theorem walk {γ : Type} {step : γ → Option γ} (n : ℕ) (x : ℕ → γ)
    (next : ∀ j, j < n → step (x j) = some (x (j+1))) : Trace step (x 0) n (x n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact (ih (fun j hj => next j (by omega))).trans (.single (next n (by omega)))

private theorem buf_update (word : Letters c.width) (j : Fin c.width) :
    Function.update (buf c word j.val) j (word j) = buf c word (j.val+1) := by
  funext d
  by_cases hd : d = j
  · subst d; simp [buf]
  · have hn : d.val ≠ j.val := fun e => hd (Fin.ext e)
    have hl : d.val < j.val + 1 ↔ d.val < j.val := by omega
    simp [buf,Function.update_of_ne hd,hl]

/-- One scan reads all the digits and enters the output phase carrying the decoded bit. -/
theorem readBlock (f g : ℤ → B) (p h : ℤ) (word : Letters c.width)
    (read : ∀ j : Fin c.width, digit (f (p + j.val)) = word j) :
    Trace (advance M) (config (start c) f g p h) c.width
      (config (.emit (decode (c.dec word))) f g (p+c.width) h) := by
  let inner (d : Fin c.width) := Phase.scan (buf c word d.val) d
  let emitState := Phase.emit (w := c.width) (decode (c.dec word))
  let x (j : ℕ) := config (atIndex c.width inner emitState j) f g (p+j) h
  have step (j : ℕ) (hj : j < c.width) : advance M (x j) = some (x (j+1)) := by
    let d : Fin c.width := ⟨j,hj⟩
    have full : buf c word c.width = word := by funext v; simp [buf,v.isLt]
    have instr : ∀ a : Bool → B, a false = f (p+j) → a true = g h →
        M (inner d) a = some (atIndex c.width inner emitState (j+1),
          ops (a false,.right) (a true,.stay)) := by
      intro a ha _
      have hd : digit (f (p+j)) = word d := read d
      simp only [rule,inner,ha,hd,buf_update]
      by_cases hn : j+1 < c.width
      · simp [atIndex,d,hn]
      · have he : j+1 = c.width := by omega
        simp [atIndex,d,he,full,emitState]
    simpa [x,atIndex,hj,d,Move.shift,add_assoc] using
      moveStep c digit decode bit isBlank .right .stay instr
  have hist := walk c.width x step
  have empty : buf c word 0 = fun _ => none := by funext d; simp [buf]
  simpa [x,inner,emitState,atIndex,c.pos,empty,start,first] using hist

/-- The counted inverse sweep moves only the encoded source head. -/
theorem backBlock (f g : ℤ → B) (p h : ℤ) :
    Trace (advance M) (config (.back (first c)) f g (p+c.width) h) c.width
      (config .prev f g p h) := by
  let x (j : ℕ) := config (atIndex c.width .back .prev j) f g (p+c.width-j) h
  have step (j : ℕ) (hj : j < c.width) : advance M (x j) = some (x (j+1)) := by
    let d : Fin c.width := ⟨j,hj⟩
    have hist := moveStep c digit decode bit isBlank (q := .back d)
      (q' := atIndex c.width .back .prev (j+1)) (f := f) (g := g)
      (p := p+c.width-j) (h := h) .left .stay (by intro a _ _; rfl)
    have hp : p+c.width-j+Move.left.shift = p+c.width-(j+1:ℕ) := by simp [Move.shift]; omega
    rw [hp] at hist
    simpa [x,atIndex,hj,d,Move.shift] using hist
  simpa [x,atIndex,first,c.pos] using walk c.width x step

theorem emitBit (f g : ℤ → B) (p h : ℤ) (b : Bool) :
    advance M (config (.emit (some b)) f g p h) =
      some (config (start c) f (Function.update g h (bit b)) p (h+1)) := by
  simpa [Move.shift] using writeStep c digit decode bit isBlank (p := p) (h := h)
    (f := f) (g := g) (q := .emit (some b)) (q' := start c) (bit b) .stay .right
    (by intro a _ _; rfl)

theorem emitEnd (f g : ℤ → B) (p h : ℤ) :
    advance M (config (.emit none) f g p h) = some (config (.back (first c)) f g p (h-1)) := by
  simpa [Move.shift,sub_eq_add_neg] using moveStep c digit decode bit isBlank (p := p) (h := h)
    (f := f) (g := g) (q := .emit none) (q' := .back (first c)) .stay .left (by intro a _ _; rfl)

theorem prevBit (f g : ℤ → B) (p h : ℤ) (hh : isBlank (g h) = false) :
    advance M (config .prev f g p h) = some (config (.back (first c)) f g p (h-1)) := by
  simpa [Move.shift,sub_eq_add_neg] using moveStep c digit decode bit isBlank (p := p) (h := h)
    (f := f) (g := g) (q := .prev) (q' := .back (first c)) .stay .left
    (by intro a _ hd; simp [rule,hd,hh])

theorem prevEnd (f g : ℤ → B) (p h : ℤ) (hh : isBlank (g h) = true) :
    advance M (config .prev f g p h) = some (config .done f g p (h+1)) := by
  simpa [Move.shift] using moveStep c digit decode bit isBlank (p := p) (h := h)
    (f := f) (g := g) (q := .prev) (q' := .done) .stay .right
    (by intro a _ hd; simp [rule,hd,hh])

end CommonAlphabet.Compact

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetLoaded
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Whole-tape semantics of fixed-width symbol blocks

Absolute integer coordinates split into a source address and a physical
offset. A blank-preserving code agrees on both infinite blank tails of a
loaded tape as well as on the finite interval containing its data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Code

open IntegerMultiplication

variable {A : Type} (c : Code A)

theorem block_coordinate (z : ℤ) :
    z / (c.width : ℤ) * c.width + ((c.offset z).val : ℤ) = z := by
  have hw : 0 < (c.width : ℤ) := by exact_mod_cast c.pos
  rw [offset, Int.toNat_of_nonneg (Int.emod_nonneg _ hw.ne'), Int.ediv_mul_add_emod]

private theorem absolute_loaded_nat {B : Type} (blank : B) (xs : List B) (n : ℕ) :
    (TM.Tape.loaded blank xs).absolute (n : ℤ) = xs[n]?.getD blank := by
  simp [TM.Tape.loaded, TM.Tape.absolute]

private theorem absolute_loaded_neg {B : Type} (blank : B) (xs : List B) (z : ℤ) (hz : z < 0) :
    (TM.Tape.loaded blank xs).absolute z = blank := by
  cases z with
  | ofNat n => exact False.elim ((Int.not_lt.mpr (Int.natCast_nonneg n)) hz)
  | negSucc => rfl

/-- One cell of a loaded physical tape represents the corresponding block
digit of the loaded source tape, even outside the input interval. -/
theorem loaded_absolute_block (blank : A) (hb : c.enc blank = fun _ => none)
    (xs : List A) (q : ℤ) (j : Fin c.width) :
    (TM.Tape.loaded none (c.encodeList xs)).absolute (q * c.width + j.val) =
      c.enc ((TM.Tape.loaded blank xs).absolute q) j := by
  cases q with
  | ofNat n =>
    change (TM.Tape.loaded _ _).absolute ((n : ℤ) * (c.width : ℤ) + j.val) =
      c.enc ((TM.Tape.loaded blank xs).absolute (n : ℤ)) j
    rw [← Nat.cast_mul, ← Nat.cast_add, absolute_loaded_nat, absolute_loaded_nat]
    by_cases hn : n < xs.length
    · rw [c.getElem?_encodeList xs n hn, List.getElem?_eq_getElem hn]
      rfl
    · have hge : xs.length ≤ n := Nat.le_of_not_gt hn
      have hl : (c.encodeList xs).length ≤ n * c.width + j.val := by
        rw [c.length_encodeList]
        exact (Nat.mul_le_mul_right _ hge).trans (Nat.le_add_right ..)
      rw [List.getElem?_eq_none hl, List.getElem?_eq_none hge]
      exact (congrFun hb j).symm
  | negSucc n =>
    have hq : Int.negSucc n ≤ -1 := by omega
    have hw : 0 ≤ (c.width : ℤ) := by positivity
    have hj : (j.val : ℤ) < c.width := by exact_mod_cast j.isLt
    have hz : Int.negSucc n * c.width + j.val < 0 := by
      have hm := mul_le_mul_of_nonneg_right hq hw
      linarith
    rw [absolute_loaded_neg _ _ _ hz, absolute_loaded_neg _ _ _ (Int.negSucc_lt_zero n), hb]

/-- Equivalent absolute-coordinate form of the block representation. -/
theorem loaded_absolute (blank : A) (hb : c.enc blank = fun _ => none)
    (xs : List A) (z : ℤ) :
    (TM.Tape.loaded none (c.encodeList xs)).absolute z =
      c.enc ((TM.Tape.loaded blank xs).absolute (z / (c.width : ℤ))) (c.offset z) := by
  simpa only [c.block_coordinate z] using
    c.loaded_absolute_block blank hb xs (z / (c.width : ℤ)) (c.offset z)

/-- The aligned heads and the contents of the two fully loaded tapes agree. -/
theorem represents_loaded (blank : A) (hb : c.enc blank = fun _ => none) (xs : List A) :
    Represents c (TM.Tape.loaded none (c.encodeList xs)) (TM.Tape.loaded blank xs) :=
  ⟨by simp [TM.Tape.loaded], c.loaded_absolute_block blank hb xs⟩

/-- Exact output including all the physical blanks follows from the virtual
whole-output property and the representation of the destination tape. -/
theorem whole_of_represents (blank : A) (hb : c.enc blank = fun _ => none)
    {xs : List A} {T : TM.Tape A} {S : TM.Tape (Option Bool)}
    (ht : TM.whole blank xs T) (hs : Represents c S T) :
    TM.whole none (c.encodeList xs) S := by
  funext z
  have h := hs.2 (z / c.width) (c.offset z)
  rw [c.block_coordinate, congrFun ht] at h
  exact h.trans (c.loaded_absolute blank hb xs z).symm

end CommonAlphabet.Code

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterCopy
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying the successful tentative product to the literal output tape

The source has frontier and origin marks. Its head first finds the left frontier,
then the original zero position. From there both heads move to the right once per
decoded product bit. Other work tapes stay still. The dedicated output tape
starts blank and ends with the exact bit string at addresses starting at zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Copy

open IntegerMultiplication TM

variable {A I : Type} [DecidableEq I]

theorem written_zero (blank : A) (bit : Bool → A) (z : List Bool) :
    written blank bit z 0 = fun _ => blank := by
  funext p
  cases p <;> simp [written, rendering, Tape.absolute, Tape.loaded]

theorem written_succ (blank : A) (bit : Bool → A) (z : List Bool) (k : ℕ) (hk : k < z.length) :
    Function.update (written blank bit z k) (k:ℤ) (bit z[k]) = written blank bit z (k+1) := by
  funext p
  by_cases he : p = k
  · subst p
    simp [written, rendering, Tape.absolute, Tape.loaded, Function.update, List.getElem?_eq_getElem hk]
  · by_cases hl : p < k
    · simp [written, Function.update, he, hl, show p ≤ (k : ℤ) by omega]
    · simp [written, Function.update, he, hl, show ¬p ≤ (k : ℤ) by omega]

theorem written_all (blank : A) (bit : Bool → A) (z : List Bool) :
    written blank bit z z.length = rendering blank bit z := by
  funext p
  by_cases hl : p < z.length
  · simp [written,hl]
  · have hp := (Nat.cast_nonneg z.length : (0:ℤ) ≤ z.length)
    lift p to ℕ using (by omega)
    simp [written, hl, rendering, Tape.absolute, Tape.loaded,
      List.getElem?_eq_none (by omega : z.length ≤ p)]

end Uniform.Copy

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOCompact
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_done _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_emit _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_prev _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact time and tape contents of output compaction

A complete blank code block terminates the forward pass. The return pass
counts the contiguous literal output bits, moving the encoded head back by
one block for each bit and for the terminating block.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Compact

open IntegerMultiplication TM
open NearSquareRoot.Uniform

variable {A B : Type} (c : Code A) (digit : B → Option Bool) (decode : A → Option Bool)
    (bit : Bool → B) (isBlank : B → Bool) (blank : B)

local notation "M" => rule c digit decode bit isBlank

private theorem address_succ (k : ℕ) :
    address c (k+1) = address c k + c.width := by simp [address,add_mul]

private theorem emits (z : List Bool) (f : ℤ → B)
    (read : ∀ j : ℕ, decode (c.dec (fun d => digit (f (address c j + d.val)))) = z[j]?) :
    ∀ k ≤ z.length, Trace (advance M) (config (start c) f (fun _ => blank) 0 0)
      ((c.width+1)*k) (config (start c) f (Copy.written blank bit z k) (address c k) k) := by
  intro k hk
  induction k with
  | zero => simpa [Copy.written_zero,address] using
      (Trace.nil (step := advance M) (config (start c) f (fun _ => blank) 0 0))
  | succ k ih =>
    have hl : k < z.length := by omega
    let g := Copy.written blank bit z k
    have scan := readBlock c digit decode bit isBlank f g (address c k) k
      (fun d => digit (f (address c k + d.val))) (fun _ => rfl)
    rw [read k, List.getElem?_eq_getElem hl] at scan
    have put := emitBit c digit decode bit isBlank f g (address c k+c.width) k z[k]
    rw [show Function.update g (k:ℤ) (bit z[k]) = Copy.written blank bit z (k+1) from
      Copy.written_succ blank bit z k hl] at put
    have both := (ih (by omega)).trans (scan.trans (.single put))
    simpa only [Nat.mul_succ,address_succ,Nat.cast_add_one] using both

private theorem returns (z : List Bool) (f : ℤ → B)
    (hb : isBlank blank = true) (hbit : ∀ b, isBlank (bit b) = false) :
    ∀ k ≤ z.length, Trace (advance M)
      (config (.back (first c)) f (Copy.rendering blank bit z) (address c k+c.width) ((k:ℤ)-1))
      ((c.width+1)*(k+1)) (config .done f (Copy.rendering blank bit z) 0 0) := by
  intro k hk
  let g := Copy.rendering blank bit z
  induction k with
  | zero =>
    have scan := backBlock c digit decode bit isBlank f g 0 (-1)
    have turn := prevEnd c digit decode bit isBlank f g 0 (-1)
      (by exact hb)
    simpa [address] using scan.trans (.single turn)
  | succ k ih =>
    have hl : k < z.length := by omega
    have byte : isBlank (g (k:ℤ)) = false := by
      simpa [g,Copy.rendering,Tape.loaded,Tape.absolute,List.getElem?_eq_getElem hl] using hbit z[k]
    have scan := backBlock c digit decode bit isBlank f g (address c (k+1)) k
    have turn := prevBit c digit decode bit isBlank f g (address c (k+1)) k byte
    have rest := ih (by omega)
    rw [← address_succ] at rest
    have both := (scan.trans (.single turn)).trans rest
    simpa [Nat.mul_succ,add_comm (c.width+1),Nat.cast_add_one] using both

/-- Read the complete string and its end block, and return both heads to zero
without modifying the encoded source. No bit value indicates the end. -/
theorem run (z : List Bool) (f : ℤ → B) (hb : isBlank blank = true)
    (hbit : ∀ b, isBlank (bit b) = false)
    (read : ∀ j : ℕ, decode (c.dec (fun d => digit (f ((j:ℤ)*c.width + d.val)))) = z[j]?) :
    Trace (advance M) (config (start c) f (fun _ => blank) 0 0)
      (2*((c.width+1)*(z.length+1))) (config .done f (Copy.rendering blank bit z) 0 0) ∧
      advance M (config .done f (Copy.rendering blank bit z) 0 0) = none := by
  have all := emits c digit decode bit isBlank blank z f read z.length le_rfl
  rw [Copy.written_all] at all
  let g := Copy.rendering blank bit z
  have scan := readBlock c digit decode bit isBlank f g (address c z.length) z.length
    (fun d => digit (f (address c z.length + d.val))) (fun _ => rfl)
  rw [show decode (c.dec (fun d => digit (f (address c z.length + d.val)))) = none by
    simpa [address] using read z.length] at scan
  have endStep := emitEnd c digit decode bit isBlank f g (address c z.length+c.width) z.length
  have back := returns c digit decode bit isBlank blank z f hb hbit z.length le_rfl
  refine ⟨?_,rfl⟩
  convert ((all.trans scan).trans (.single endStep)).trans back using 1
  all_goals try with_reducible_and_instances rfl
  ring

private theorem map_loaded {D : Type} (emb : D → B) (base : D) (xs : List D) (p : ℤ) :
    (Tape.loaded (emb base) (xs.map emb)).absolute p =
      emb ((Tape.loaded base xs).absolute p) := by
  cases p with
  | ofNat k =>
    simp only [Tape.loaded,Tape.absolute,sub_zero,List.getElem?_map]
    cases xs[k]? <;> rfl
  | negSucc => rfl

/-- Whole encoded candidate output supplies the per-block decoding condition
even when the first output bits are zero or the word is empty. -/
theorem read_encoded (emb : Option Bool → B) (digit_emb : ∀ d, digit (emb d) = d)
    (srcBlank : A) (srcBit : Bool → A) (hblank : c.enc srcBlank = fun _ => none)
    (decodeBlank : decode srcBlank = none) (decodeBit : ∀ b, decode (srcBit b) = some b)
    (z : List Bool) (f : ℤ → B)
    (raw : f = (Tape.loaded (emb none) ((c.encodeList (z.map srcBit)).map emb)).absolute)
    (j : ℕ) :
    decode (c.dec (fun d => digit (f ((j:ℤ)*c.width + d.val)))) = z[j]? := by
  have codes : (fun d : Fin c.width => digit (f ((j:ℤ)*c.width + d.val))) =
      c.enc ((Tape.loaded srcBlank (z.map srcBit)).absolute j) := by
    funext d
    rw [raw,map_loaded,digit_emb,c.loaded_absolute_block srcBlank hblank]
  rw [codes,c.decode_encode]
  simp only [Tape.loaded,Tape.absolute,sub_zero,List.getElem?_map]
  cases z[j]? <;> simp [decodeBlank,decodeBit]

/-- Canonical invocation over two physical tapes, both with their heads at the
origin. Tape `false` holds the encoded word; tape `true` holds the literal bits. -/
theorem run_encoded (emb : Option Bool → B) (digit_emb : ∀ d, digit (emb d) = d)
    (srcBlank : A) (srcBit : Bool → A) (hblank : c.enc srcBlank = fun _ => none)
    (decodeBlank : decode srcBlank = none) (decodeBit : ∀ b, decode (srcBit b) = some b)
    (hb : isBlank blank = true) (hbit : ∀ b, isBlank (bit b) = false) (z : List Bool) :
    let src := Tape.loaded (emb none) ((c.encodeList (z.map srcBit)).map emb)
    let input : Bool → Tape B := fun i => if i then Tape.loaded blank [] else src
    let output : Bool → Tape B := fun i => if i then Tape.loaded blank (z.map bit) else src
    Trace (advance M) ⟨start c,input⟩ (2*((c.width+1)*(z.length+1))) ⟨.done,output⟩ ∧
      advance M ⟨.done,output⟩ = none := by
  let src := Tape.loaded (emb none) ((c.encodeList (z.map srcBit)).map emb)
  have hist := run c digit decode bit isBlank blank z src.absolute hb hbit
    (read_encoded c digit decode emb digit_emb srcBlank srcBit hblank decodeBlank decodeBit z _ rfl)
  have loaded_at {D : Type} (d : D) (xs : List D) :
      Reset.atHead 0 (Tape.loaded d xs).absolute = Tape.loaded d xs := by
    simp [Reset.atHead,Tape.absolute,Tape.loaded]
  have clean : Reset.atHead 0 (fun _ : ℤ => blank) = Tape.loaded blank [] := by
    unfold Reset.atHead Tape.loaded
    congr 1
    funext x
    cases x <;> simp
  have inputT : tapes src.absolute (fun _ => blank) 0 0 =
      (fun i : Bool => if i then Tape.loaded blank [] else src) := by
    funext i
    cases i <;> simp [tapes,src,loaded_at,clean]
  have outputT : tapes src.absolute (Copy.rendering blank bit z) 0 0 =
      (fun i : Bool => if i then Tape.loaded blank (z.map bit) else src) := by
    funext i
    cases i
    · exact loaded_at _ _
    · exact loaded_at _ _
  simpa only [config,inputT,outputT] using hist

end CommonAlphabet.Compact

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonTapes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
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

theorem reflectTrace (m : Rule A Q I) (other : J → Tape A) {c : Config A Q I}
    {f : Config A Q J} {t : ℕ} (h : Trace (advance (rule e m)) (config e other c) t f) :
    ∃ g, Trace (advance m) c t g ∧ config e other g = f := by
  generalize eq : config e other c = x at h
  induction h generalizing c with
  | nil => exact ⟨c, .nil _, eq⟩
  | cons step _ ih =>
    rw [← eq, advance_config] at step
    cases hv : advance m c with
    | none => simp [hv] at step
    | some c' =>
      obtain ⟨g, rest, rfl⟩ := ih (c := c') (by simpa [hv] using step)
      exact ⟨g, .cons hv rest, rfl⟩

theorem visits [Fintype J] (m : Rule A Q I) (other : J → Tape A) (c : Config A Q I) (t s : ℕ)
    (h : VisitsAtMost m c t s) :
    VisitsAtMost (rule e m) (config e other c) t (s + Fintype.card J) := by
  classical
  obtain ⟨v, hv, mem⟩ := h
  let f : I × ℤ → J × ℤ := fun z => (e z.1, z.2)
  let extra : J → J × ℤ := fun j => (j, (other j).pos)
  refine ⟨v.image f ∪ Finset.univ.image extra, ?_, ?_⟩
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans hv)
      (by simpa using (Finset.card_image_le (s := (Finset.univ : Finset J)) (f := extra))))
  · intro u hu x hx j
    obtain ⟨g, hg, rfl⟩ := reflectTrace e m other hx
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      apply Finset.mem_union_left
      simpa [config, f] using Finset.mem_image_of_mem f (mem u hu g hg i)
    · apply Finset.mem_union_right
      simp [config, extend_off e _ _ _ h, extra, Finset.mem_image]


end CommonTapes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOPipelineRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective routing for the literal input and output adapters

Each route has an executable partial inverse. An operation on a tape outside
the route writes back its current symbol and leaves its head still.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Pipeline
open IntegerMultiplication TM

namespace Route
variable {A Q I J D : Type} (r : Route I J)

theorem put_eq (localData : I → D) (other : J → D) :
    r.put localData other = CommonTapes.extend r.index localData other := by
  funext j
  cases h : r.localIndex j with
  | none =>
    rw [CommonTapes.extend_off]
    · simp [put,h]
    · rintro ⟨i,hi⟩
      have := (r.exactIndex i j).mpr hi
      simp [h] at this
  | some i =>
    obtain rfl := (r.exactIndex i j).mp h
    simp [put,h]

theorem rule_eq (m : Rule A Q I) : r.rule m = CommonTapes.rule r.index m := by
  funext q read
  simp [rule,CommonTapes.rule,put_eq]

theorem lift (m : Rule A Q I) (other : J → Tape A)
    {q q' : Q} {s u : I → Tape A} {n cells : ℕ}
    (run : Trace (advance m) ⟨q,s⟩ n ⟨q',u⟩) (halt : advance m ⟨q',u⟩ = none)
    [Fintype J] (space : VisitsAtMost m ⟨q,s⟩ n cells) :
    Trace (advance (r.rule m)) ⟨q,r.put s other⟩ n ⟨q',r.put u other⟩ ∧
      advance (r.rule m) ⟨q',r.put u other⟩ = none ∧
      VisitsAtMost (r.rule m) ⟨q,r.put s other⟩ n (cells + Fintype.card J) := by
  rw [rule_eq,put_eq,put_eq]
  exact ⟨CommonTapes.trace _ _ _ run, (CommonTapes.advance_config _ _ _ _).trans
    (by rw [halt]), CommonTapes.visits _ _ _ _ _ _ space⟩

end Route

variable {I : Type} [DecidableEq I]

omit [DecidableEq I] in
theorem core_store {D : Type} (input output : D) (s t : I → D) :
    (coreRoute I).put t (store input output s) = store input output t := by
  funext j
  rcases j with (b | i)
  · cases b <;> rfl
  · rfl

end CommonAlphabet.Pipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetMotion
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Alignment and rewind of the simulated heads -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type} (c : Code A) (m : TM.Rule A Q I)

/-- Rewriting the scanned symbols and moving for a whole block preserves each tape's contents. -/
private theorem hold_sweep (stage : Fin c.width → PC A Q I c.width)
    (done : PC A Q I c.width) (moves : I → TM.Move) (S : I → TM.Tape (Option Bool))
    (transition : ∀ j a, rule c m (stage j) a =
      some (atIndex c.width stage done (j.val+1), hold a moves)) :
    ∃ T, Trace (TM.advance (rule c m)) ⟨stage (first c), S⟩ c.width ⟨done, T⟩ ∧
      ∀ i, (T i).absolute = (S i).absolute ∧ (T i).pos = (S i).pos + c.width * (moves i).shift := by
  apply sweepAt c.pos (rule c m) stage done
    (fun n T => ∀ i, (T i).absolute = (S i).absolute ∧
      (T i).pos = (S i).pos + n * (moves i).shift) S
  · simp
  · intro j T hT
    refine ⟨fun i => (T i).apply ((T i).view 0, moves i), ?_, ?_⟩
    · simp [TM.advance, transition, hold]
    · intro i
      refine ⟨(funext fun p => idleWrite (T i) (moves i) p).trans (hT i).1, ?_⟩
      change (T i).pos + (moves i).shift = _
      rw [(hT i).2, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

/-- After writing a block, the two alignment sweeps move each tape to the first bit of
the block selected by its virtual head movement. -/
theorem align_run (q : Q) (op : I → A × TM.Move) (T : I → TM.Tape A)
    (S : I → TM.Tape (Option Bool)) (h : ∀ i, (S i).pos = (T i).pos * c.width + c.width) :
    ∃ S', Trace (TM.advance (rule c m)) ⟨.work q op .align₁ (first c), S⟩ (2*c.width)
        ⟨readStart c q, S'⟩ ∧
      ∀ i, (S' i).absolute = (S i).absolute ∧
        (S' i).pos = (T i).pos * c.width + (op i).2.shift * c.width := by
  obtain ⟨U,run₁,hU⟩ := hold_sweep c m (.work q op .align₁) (.work q op .align₂ (first c))
    (fun i => turn₁ (op i).2) S (fun _ _ => rfl)
  obtain ⟨V,run₂,hV⟩ := hold_sweep c m (.work q op .align₂) (readStart c q)
    (fun i => turn₂ (op i).2) U (fun _ _ => rfl)
  refine ⟨V, by simpa [two_mul] using run₁.trans run₂, fun i => ⟨(hV i).1.trans (hU i).1, ?_⟩⟩
  rw [(hV i).2, (hU i).2, h i, ← aligned (op i).2]
  ring

/-- After reading a block, the rewind restores the heads to its first bit. -/
theorem rewind_run (q : Q) (cached : I → A) (S : I → TM.Tape (Option Bool)) :
    ∃ S', Trace (TM.advance (rule c m)) ⟨.rewind q cached (first c), S⟩ c.width
        ⟨.ready q cached, S'⟩ ∧
      ∀ i, (S' i).absolute = (S i).absolute ∧ (S' i).pos = (S i).pos - c.width := by
  obtain ⟨T,run,hT⟩ := hold_sweep c m (.rewind q cached) (.ready q cached) (fun _ => .left)
    S (fun _ _ => rfl)
  refine ⟨T,run,fun i => ⟨(hT i).1, ?_⟩⟩
  simpa [TM.Move.shift, sub_eq_add_neg] using (hT i).2

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetRead
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a fixed-width code block

Each physical transition reads one cell on every tape, stores that column in
the finite control, and moves right. After exactly one block, decoding the
buffer supplies all symbols under the source heads. The entire sweep leaves
the tape contents unchanged.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type} (c : Code A)

private theorem stash_bufferAt (T : I → TM.Tape A) (j : Fin c.width) (bits : I → Option Bool)
    (h : ∀ i, bits i = c.enc ((T i).view 0) j) :
    stash (bufferAt c T j.val) j bits = bufferAt c T (j.val+1) := by
  funext i d
  by_cases hd : d = j
  · subst d
    simp [stash, bufferAt, h]
  · have hval : d.val ≠ j.val := fun hh => hd (Fin.ext hh)
    have he : d.val < j.val + 1 ↔ d.val < j.val := by omega
    simp [stash, bufferAt, Function.update_of_ne hd, he]

private theorem decode_full (T : I → TM.Tape A) :
    (fun i => c.dec (bufferAt c T c.width i)) = fun i => (T i).view 0 := by
  funext i
  have hf : bufferAt c T c.width i = c.enc ((T i).view 0) := by
    funext d
    simp [bufferAt, d.isLt]
  rw [hf, c.decode_encode]

/-- Read the aligned source symbols in exactly one block of physical steps. -/
theorem readSweep (m : TM.Rule A Q I) (q : Q)
    (S : I → TM.Tape (Option Bool)) (T : I → TM.Tape A) (h : ∀ i, Represents c (S i) (T i)) :
    ∃ U, Trace (TM.advance (rule c m)) ⟨readStart c q,S⟩ c.width
        ⟨.rewind q (fun i => (T i).view 0) (first c),U⟩ ∧
      (∀ i, SameCells c (U i) (T i)) ∧
      (∀ i, (U i).pos = (T i).pos * c.width + c.width) ∧
      (∀ i, (U i).absolute = (S i).absolute) := by
  let stage (j : Fin c.width) : PC A Q I c.width := .readBlock q (bufferAt c T j.val) j
  let done : PC A Q I c.width := .rewind q (fun i => (T i).view 0) (first c)
  let Inv (j : ℕ) (U : I → TM.Tape (Option Bool)) :=
    (∀ i, (U i).pos = (T i).pos * c.width + j) ∧ (∀ i, (U i).absolute = (S i).absolute)
  have init : Inv 0 S := ⟨fun i => by simpa using (h i).1, fun _ => rfl⟩
  have step (j : Fin c.width) (U) (hj : Inv j.val U) :
      ∃ U', TM.advance (rule c m) ⟨stage j,U⟩ =
        some ⟨atIndex c.width stage done (j.val+1),U'⟩ ∧ Inv (j.val+1) U' := by
    let rd (i : I) := (U i).view 0
    let U' (i : I) := (U i).apply (rd i, .right)
    have read (i : I) : rd i = c.enc ((T i).view 0) j := by
      change (U i).view 0 = _
      rw [← tape_read (U i), hj.1 i, hj.2 i, (h i).2 (T i).pos j, tape_read]
    have buf := stash_bufferAt c T j rd read
    have targets :
        atIndex c.width (.readBlock q (bufferAt c T (j.val+1)))
          (.rewind q (fun i => c.dec (bufferAt c T (j.val+1) i)) (first c)) (j.val+1) =
            atIndex c.width stage done (j.val+1) := by
      by_cases hn : j.val + 1 < c.width
      · simp [atIndex, stage, hn]
      · have hw : j.val + 1 = c.width := by have := j.isLt; omega
        simp [atIndex, hw, done, decode_full c T]
    refine ⟨U', ?_, ?_, ?_⟩
    · change some (TM.Config.mk
        (atIndex (R := PC A Q I c.width) c.width
          (.readBlock q (stash (bufferAt c T j.val) j rd))
          (.rewind q (fun i => c.dec (stash (bufferAt c T j.val) j rd i)) (first c))
          (j.val + 1)) U') = _
      rw [buf, targets]
    · intro i
      change (U i).pos + 1 = _
      rw [hj.1 i, Nat.cast_add_one, add_assoc]
    · intro i
      funext z
      exact (idleWrite (U i) .right z).trans (congrFun (hj.2 i) z)
  obtain ⟨U, run, hu⟩ := sweepAt c.pos (rule c m) stage done Inv S init step
  have hs : stage ⟨0,c.pos⟩ = readStart c q := by
    have e : bufferAt c T 0 = emptyBuffer (I := I) c := by funext i d; simp [bufferAt,emptyBuffer]
    simp [stage, readStart, first, e]
  refine ⟨U, hs ▸ run, ?_, hu.1, hu.2⟩
  intro i p d
  rw [hu.2 i]
  exact (h i).2 p d

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Visited cells of a fixed-width tape serialization

A code of width `w` represents logical address `p` at physical address
`p * w` on the same tape. The simulator may leave this block during a
microprogram. We cover every visited logical cell by one physical interval
large enough for a complete microprogram, independently of the total number
of simulated steps.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication

variable {A B Q R I : Type}
  {m : TM.Rule A Q I} {machine : TM.Rule B R I}
  {x : TM.Config A Q I} {start : TM.Config B R I} {n steps cells : ℕ}

/-- Expand the finite set of visited logical cells by a fixed physical
radius. Different logical cells' intervals may overlap. -/
theorem visitsAtMost_of_scaled_neighborhoods (width radius : ℕ)
    (space : VisitsAtMost m x n cells)
    (locality : ∀ t ≤ steps, ∀ y, Trace (TM.advance machine) start t y → ∀ i : I,
      ∃ p : ℤ, (i,p) ∈ visitedCells m x n ∧
        p * width - radius ≤ (y.tape i).pos ∧ (y.tape i).pos ≤ p * width + radius) :
    VisitsAtMost machine start steps ((2 * radius + 1) * cells) := by
  classical
  obtain ⟨cover,hcard,hcover⟩ := space
  let neighborhood (p : I × ℤ) : Finset (I × ℤ) :=
    (Finset.Icc (p.2 * width - radius) (p.2 * width + radius)).map (Function.Embedding.sectR p.1 ℤ)
  have count (p : I × ℤ) : (neighborhood p).card = 2 * radius + 1 := by
    simp only [neighborhood, Finset.card_map, Int.card_Icc]
    omega
  refine ⟨cover.biUnion neighborhood, ?_, ?_⟩
  · calc
      _ ≤ ∑ p ∈ cover, (neighborhood p).card := Finset.card_biUnion_le
      _ = (2*radius+1) * cover.card := by simp [count, Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hcard
  · intro t ht y hy i
    obtain ⟨p,hp,lo,hi⟩ := locality t ht y hy i
    obtain ⟨k,hk,z,hz,hpos⟩ := hp
    have hc := hcover k hk z hz i
    change (z.tape i).pos = p at hpos
    rw [hpos] at hc
    exact Finset.mem_biUnion.mpr ⟨(i,p), hc, Finset.mem_map.mpr
      ⟨(y.tape i).pos, Finset.mem_Icc.mpr ⟨lo,hi⟩, rfl⟩⟩

private theorem checkpoint_before (clock : ℕ → ℕ) (radius n t : ℕ)
    (hg : ∀ k < n, clock (k+1) ≤ clock k + radius)
    (h0 : clock 0 ≤ t) (hstop : t ≤ clock n) :
    ∃ k ≤ n, clock k ≤ t ∧ t - clock k ≤ radius := by
  induction n with
  | zero => exact ⟨0, le_rfl, h0, by omega⟩
  | succ n ih =>
    by_cases ht : t ≤ clock n
    · obtain ⟨k,hk,hle,hbound⟩ := ih (fun j hj => hg j (Nat.lt_succ_of_lt hj)) ht
      exact ⟨k, Nat.le_succ_of_le hk, hle, hbound⟩
    · have := hg n (Nat.lt_succ_self _)
      exact ⟨n, Nat.le_succ _, by omega, by omega⟩

/-- At each checkpoint the physical and logical head positions agree after
scaling by `width`. This includes a potentially nonempty initialization
phase preceding checkpoint zero. All of its visited cells are charged. -/
theorem visitsAtMost_of_clocked_simulation (width radius : ℕ) (clock : ℕ → ℕ)
    (space : VisitsAtMost m x n cells)
    (initial : clock 0 ≤ radius)
    (between : ∀ k < n, clock (k+1) ≤ clock k + radius)
    (aligned : ∀ k ≤ n, ∃ old current,
      Trace (TM.advance m) x k old ∧ Trace (TM.advance machine) start (clock k) current ∧
      ∀ i : I, (current.tape i).pos = (old.tape i).pos * width) :
    VisitsAtMost machine start (clock n) ((2 * radius + 1) * cells) := by
  apply visitsAtMost_of_scaled_neighborhoods width radius space
  intro t ht y hy i
  by_cases h : clock 0 ≤ t
  · obtain ⟨k,hk,hle,hnear⟩ := checkpoint_before clock radius n t between h ht
    obtain ⟨old,current,ho,hc,hs⟩ := aligned k hk
    obtain ⟨mid,hm,tail⟩ := trace_split hy hle
    have he := trace_endpoint_unique hm hc
    subst mid
    obtain ⟨lo,hi⟩ := head_excursion tail i
    rw [hs i] at lo hi
    exact ⟨(old.tape i).pos, ⟨k,hk,old,ho,rfl⟩, by omega, by omega⟩
  · obtain ⟨old,current,ho,hc,hs⟩ := aligned 0 (Nat.zero_le _)
    obtain ⟨mid,hm,tail⟩ := trace_split hc (by omega : t ≤ clock 0)
    have he := trace_endpoint_unique hm hy
    subst mid
    obtain ⟨lo,hi⟩ := head_excursion tail i
    rw [hs i] at lo hi
    exact ⟨(old.tape i).pos, ⟨0,Nat.zero_le _,old,ho,rfl⟩, by omega, by omega⟩

/-- Distinct visited cells for the block serializer whose initial scan takes
at most `2 * width` transitions and whose microprogram takes at most
`1 + 5 * width` transitions per source step. -/
theorem visitsAtMost_of_checkpoints (width : ℕ) (clock : ℕ → ℕ)
    (space : VisitsAtMost m x n cells)
    (initial : clock 0 ≤ 2 * width)
    (between : ∀ k < n, clock (k+1) ≤ clock k + (1 + 5 * width))
    (aligned : ∀ k ≤ n, ∃ old current,
      Trace (TM.advance m) x k old ∧ Trace (TM.advance machine) start (clock k) current ∧
      ∀ i : I, (current.tape i).pos = (old.tape i).pos * width) :
    VisitsAtMost machine start (clock n) ((2 * (1 + 5 * width) + 1) * cells) :=
  visitsAtMost_of_clocked_simulation width (1 + 5 * width) clock space (by omega) between aligned

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetWrite
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Writing all serialized blocks in one physical sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type}

theorem writeSweep (c : Code A) (m : TM.Rule A Q I) (q : Q) (op : I → A × TM.Move)
    (T : I → TM.Tape A) (S : I → TM.Tape (Option Bool))
    (repr : ∀ i, Represents c (S i) (T i)) :
    ∃ S', Trace (TM.advance (rule c m)) ⟨.work q op .write (first c),S⟩ c.width
        ⟨.work q op .align₁ (first c),S'⟩ ∧
      (∀ i, SameCells c (S' i) ((T i).apply (op i))) ∧
      (∀ i, (S' i).pos = (T i).pos * c.width + c.width) := by
  let inv (r : ℕ) (Z : I → TM.Tape (Option Bool)) :=
    (∀ i, Written c (Z i) (T i) (op i).1 r) ∧
    (∀ i, (Z i).pos = (T i).pos * c.width + r)
  have h₀ : inv 0 S := ⟨fun i => written_zero _ (repr i).2 _, fun i => by simpa using (repr i).1⟩
  obtain ⟨S', run, hw, hp⟩ := sweepAt c.pos (rule c m) (.work q op .write)
    (.work q op .align₁ (first c)) inv S h₀ fun j Z ⟨hw, hp⟩ => by
      let Z' (i : I) := (Z i).apply (c.enc (op i).1 j, .right)
      refine ⟨Z', rfl, fun i => written_succ c j (hw i) (hp i), fun i => ?_⟩
      change (Z i).pos + 1 = _
      rw [hp]
      push_cast
      ring
  exact ⟨S', run, fun i => written_full c (hw i) (op i).2, hp⟩

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetSimulation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact physical trace of a block-serialized multitape machine -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet
open IntegerMultiplication
variable {A Q I : Type} (c : Code A) (m : TM.Rule A Q I)

/-- Read every block and rewind, charging the initialization of the symbol cache. -/
theorem initializeCache (x : TM.Config A Q I) (S : PhysicalTapes I)
    (repr : ∀ i, Represents c (S i) (x.tape i)) :
    ∃ S', Trace (TM.advance (rule c m)) (initial c x S) (2*c.width) (boundary c x S') ∧
      ∀ i, Represents c (S' i) (x.tape i) := by
  obtain ⟨R, read, cells, pos, _⟩ := readSweep c m x.pc S x.tape repr
  obtain ⟨S', rewind, endT⟩ := rewind_run c m x.pc _ R
  refine ⟨S', by simpa only [two_mul, initial, boundary] using read.trans rewind, fun i => ⟨?_, fun p d => ?_⟩⟩
  · rw [(endT i).2, pos, add_sub_cancel_right]
  · rw [(endT i).1]
    exact cells i p d

/-- One source transition, including writing its new symbols, aligning the independent
heads, reading the new blocks, and rewinding to the new instruction boundary. -/
theorem simulate_one {x y : TM.Config A Q I} (step : TM.advance m x = some y)
    (S : PhysicalTapes I) (repr : ∀ i, Represents c (S i) (x.tape i)) :
    ∃ S', Trace (TM.advance (rule c m)) (boundary c x S) (1+5*c.width) (boundary c y S') ∧
      ∀ i, Represents c (S' i) (y.tape i) := by
  cases inst : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [TM.advance, inst] at step
  | some cmd =>
    obtain ⟨q,op⟩ := cmd
    simp only [TM.advance, inst, Option.map_some, Option.some.injEq] at step
    subst y
    let T := fun i => (x.tape i).apply (op i)
    let next : TM.Config A Q I := ⟨q,T⟩
    have dispatch : TM.advance (rule c m) (boundary c x S) =
        some ⟨.work q op .write (first c), S⟩ := by
      simp [TM.advance, boundary, rule, inst, hold, SM.Action.apply_stay]
    obtain ⟨U, writeRun, writeCells, writePos⟩ := writeSweep c m q op x.tape S repr
    obtain ⟨V, alignRun, alignT⟩ := align_run c m q op x.tape U writePos
    have nextRepr (i : I) : Represents c (V i) (next.tape i) := by
      constructor
      · rw [(alignT i).2]
        change _ = ((x.tape i).pos + (op i).2.shift)*c.width
        rw [add_mul]
      · intro p d
        rw [(alignT i).1]
        exact writeCells i p d
    obtain ⟨S', readRun, finish⟩ := initializeCache c m next V nextRepr
    refine ⟨S', ?_, finish⟩
    have all := (((Trace.single dispatch).trans writeRun).trans alignRun).trans readRun
    convert all using 1
    all_goals try with_reducible_and_instances rfl
    omega

theorem simulate_halt {x : TM.Config A Q I} (halt : TM.advance m x = none) (S : PhysicalTapes I) :
    TM.advance (rule c m) (boundary c x S) = none := by
  have h : m x.pc (fun i => (x.tape i).view 0) = none := by simpa [TM.advance] using halt
  simp [TM.advance, rule, boundary, h]

/-- Concatenate all microsteps from a cached instruction boundary. -/
theorem from_boundary {x y : TM.Config A Q I} {n : ℕ}
    (run : Trace (TM.advance m) x n y) (S : PhysicalTapes I)
    (repr : ∀ i, Represents c (S i) (x.tape i)) :
    ∃ S', Trace (TM.advance (rule c m)) (boundary c x S) ((1+5*c.width)*n) (boundary c y S') ∧
      ∀ i, Represents c (S' i) (y.tape i) := by
  induction run generalizing S with
  | nil => exact ⟨S, by simp only [Nat.mul_zero]; exact .nil _, repr⟩
  | cons step _ ih =>
    obtain ⟨R, one, hr⟩ := simulate_one c m step S repr
    obtain ⟨S', rest, hs⟩ := ih R hr
    exact ⟨S', by simpa only [Nat.mul_add, Nat.mul_one] using one.trans rest, hs⟩

/-- Actual initialization and all source transitions, ending in a configuration which
represents the entire virtual tape contents and every head position. -/
theorem simulate {x y : TM.Config A Q I} {n : ℕ} (run : Trace (TM.advance m) x n y)
    (S : PhysicalTapes I) (repr : ∀ i, Represents c (S i) (x.tape i)) :
    ∃ S', Trace (TM.advance (rule c m)) (initial c x S) (clock c n) (boundary c y S') ∧
      ∀ i, Represents c (S' i) (y.tape i) := by
  obtain ⟨R,setup,hR⟩ := initializeCache c m x S repr
  obtain ⟨S',body,hS⟩ := from_boundary c m run R hR
  exact ⟨S', setup.trans body, hS⟩

/-- Count distinct physical cells of the same run, through all partial sweeps. -/
theorem simulate_space {x y : TM.Config A Q I} {n cells : ℕ} (run : Trace (TM.advance m) x n y)
    (space : VisitsAtMost m x n cells) (S : PhysicalTapes I)
    (repr : ∀ i, Represents c (S i) (x.tape i)) :
    VisitsAtMost (rule c m) (initial c x S) (clock c n) ((2*(1+5*c.width)+1)*cells) := by
  apply visitsAtMost_of_checkpoints c.width (clock c) space (by simp [clock])
    (by intro k _; simp [clock, Nat.mul_succ, Nat.add_assoc])
  intro k hk
  obtain ⟨z, h, _⟩ := trace_split run hk
  obtain ⟨S', sim, align⟩ := simulate c m h S repr
  exact ⟨z, boundary c z S', h, sim, fun i => (align i).1⟩

end CommonAlphabet

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterCommonBlank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A common blank for independently coded tape banks

A distinguished symbol `none` represents the local blank on each bank. Reading
and writing use the tape index in finite control. This coding preserves every
head position and every halting time, and sends loaded or completed tapes to
the literal representation with the same single blank on every tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.CommonBlank

open IntegerMultiplication TM

variable {A Q I : Type} [DecidableEq A]

private theorem tape_apply (b : A) (t : Tape A) (o : A × Move) :
    (tape b t).apply (encode b o.1,o.2) = tape b (t.apply o) := by
  unfold Tape.apply tape
  congr 1
  funext i
  simp only [Function.comp_apply]
  split <;> rfl

theorem advance_config (b : I → A) (m : Rule A Q I) (x : Config A Q I) :
    advance (rule b m) (config b x) = (advance m x).map (config b) := by
  cases h : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance, config, tape, rule,h]
  | some z =>
    obtain ⟨q,o⟩ := z
    simp [advance, config, tape, rule,h]
    funext i
    exact tape_apply _ _ _

theorem trace (b : I → A) (m : Rule A Q I) {x y : Config A Q I} {k : ℕ}
    (h : Trace (advance m) x k y) : Trace (advance (rule b m)) (config b x) k (config b y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by simp [advance_config, hs]) ih

theorem reflect (b : I → A) (m : Rule A Q I) {x : Config A Q I} {w : Config (Option A) Q I} {k : ℕ}
    (h : Trace (advance (rule b m)) (config b x) k w) :
    ∃ y, Trace (advance m) x k y ∧ w = config b y := by
  generalize he : config b x = start at h
  induction h generalizing x with
  | nil => exact ⟨_, .nil _,he.symm⟩
  | @cons start u w n hs _ ih =>
    subst start
    rw [advance_config] at hs
    cases step : advance m x with
    | none => simp [step] at hs
    | some y =>
      obtain ⟨z,tr,hw⟩ := ih (show config b y = u by simpa [step] using hs)
      exact ⟨z,.cons step tr,hw⟩

theorem visits_iff (b : I → A) (m : Rule A Q I) (x : Config A Q I) (k s : ℕ) :
    VisitsAtMost (rule b m) (config b x) k s ↔ VisitsAtMost m x k s := by
  constructor
  · rintro ⟨cells,hs,cover⟩
    exact ⟨cells,hs,fun j hj z h i => cover j hj _ (trace b m h) i⟩
  · rintro ⟨cells,hs,cover⟩
    refine ⟨cells,hs,fun j hj w h i => ?_⟩
    obtain ⟨z,hz,hw⟩ := reflect b m h
    subst w
    exact cover j hj z hz i

theorem loaded (b : A) (s : List A) :
    tape b (Tape.loaded b s) = Tape.loaded none (s.map (encode b)) := by
  simp only [tape,Tape.loaded,Tape.mk.injEq,true_and]
  funext i
  cases i with
  | negSucc => simp [encode]
  | ofNat n => cases h : s[n]? <;> simp [h,encode]

theorem whole_tape (b : A) (s : List A) (x : Tape A) (h : whole b s x) :
    whole none (s.map (encode b)) (tape b x) := by
  rw [whole, ← loaded]
  funext i
  exact congrArg (encode b) (congrFun h i)

end Uniform.CommonBlank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetPublic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Pipeline.digit_emb _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common alphabet with literal input bits, separator, and blank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Public
open IntegerMultiplication TM

/-- Input expansion on literal public words. Bits that happen to be zero are expanded
in the same way at every position, including leading positions. -/
theorem expandInput {A : Type} (c : Code A) (varBit : Bool → A) (varSep : A)
    (x y : List Bool) :
    let input := x.map bit ++ sep :: y.map bit
    let data := x.map varBit ++ varSep :: y.map varBit
    let machine := Expand.rule c (parse varBit varSep) emb
    let start : Config Letter (Expand.Phase A c.width) Bool :=
      ⟨.scan, Expand.pair (Tape.loaded none input) (Tape.loaded none [])⟩
    let finish : Config Letter (Expand.Phase A c.width) Bool :=
      ⟨.done, Expand.pair (Tape.loaded none input) (Tape.loaded none ((c.encodeList data).map emb))⟩
    Trace (advance machine) start (2*(c.width+1)*(x.length+1+y.length)+2) finish ∧
      advance machine finish = none := by
  let source := x.map bit ++ sep :: y.map bit
  let virtual := x.map varBit ++ varSep :: y.map varBit
  have matched : source.map (parse varBit varSep) = virtual.map some := by
    simp [source, virtual, List.map_map, Function.comp_def, bit,sep,parse]
  have read (j : ℕ) : parse varBit varSep (Expand.word none source j) = virtual[j]? := by
    have eq := congrArg (fun l : List (Option A) => l[j]?) matched
    simp only [List.getElem?_map] at eq
    rw [Expand.word_nat]
    cases v : source[j]? <;> cases w : virtual[j]? <;> simp_all [parse]
  have run := Expand.run c (parse varBit varSep) emb none virtual source rfl read
  simpa [virtual,source,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run

variable {A Q I : Type}

/-- The three-letter serializer executes unchanged over the four-letter public interface.
The alphabet lift makes one transition for each serializer transition and preserves
the complete visited set. -/
theorem execute (c : Code A) (m : Rule A Q I) (q : Q) (blank : A)
    (hb : c.enc blank = fun _ => none) (s : I → List A) (n cells : ℕ)
    (y : Config A Q I) (out : I) (z : List A)
    (run : Trace (advance m) (loadedConfig q blank s) n y) (halt : advance m y = none)
    (result : whole blank z (y.tape out)) (space : VisitsAtMost m (loadedConfig q blank s) n cells) :
    let machine := Uniform.CommonBlank.rule (fun _ : I => (none : Option Bool)) (CommonAlphabet.rule c m)
    let start := loadedConfig (readStart (I := I) c q) (none : Letter)
      (fun i => (c.encodeList (s i)).map emb)
    ∃ finish, Trace (advance machine) start (clock c n) finish ∧ advance machine finish = none ∧
      whole none ((c.encodeList z).map emb) (finish.tape out) ∧
      VisitsAtMost machine start (clock c n) ((2*(1+5*c.width)+1)*cells) := by
  let blanks := fun _ : I => (none : Option Bool)
  let S (i : I) := Tape.loaded none (c.encodeList (s i))
  have rep (i : I) : Represents c (S i) ((loadedConfig q blank s).tape i) :=
    c.represents_loaded blank hb (s i)
  obtain ⟨R,actual,hr⟩ := simulate c m run S rep
  have lifted := Uniform.CommonBlank.trace blanks (CommonAlphabet.rule c m) actual
  have stop := Uniform.CommonBlank.advance_config blanks (CommonAlphabet.rule c m) (boundary c y R)
  rw [simulate_halt c m halt R] at stop
  have cover := (Uniform.CommonBlank.visits_iff blanks (CommonAlphabet.rule c m) _ _ _).2
    (simulate_space c m run space S rep)
  have rend := Uniform.CommonBlank.whole_tape none _ _ (c.whole_of_represents blank hb result (hr out))
  have initial :
      Uniform.CommonBlank.config blanks (initial c (loadedConfig q blank s) S) =
        loadedConfig (readStart (I := I) c q) (none : Letter) (fun i => (c.encodeList (s i)).map emb) := by
    apply congrArg (Config.mk (readStart (I := I) c q))
    funext i
    exact Uniform.CommonBlank.loaded none _
  rw [initial] at lifted cover
  exact ⟨_, lifted, stop, rend, cover⟩

end CommonAlphabet.Public

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSplitVisits
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space charge for linear-time scans

Across `t` transitions a tape contributes at most one cell at each of the
`t+1` instants. Summing this bound over the fixed family of tapes applies to
the complete run, including setup, rewinds, and cleanup.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

/-- Each tape contributes at most one visited cell per instant. -/
theorem visitsAtMost_of_step_count {A Q I : Type} [Fintype I] (m : TM.Rule A Q I)
    (init : TM.Config A Q I) (steps : ℕ) :
    VisitsAtMost m init steps (Fintype.card I * (steps + 1)) := by
  classical
  let endpoint (u : Fin (steps + 1)) : TM.Config A Q I :=
    if h : ∃ c, Trace (TM.advance m) init u.val c then h.choose else init
  let position (p : I × Fin (steps + 1)) := (p.1, ((endpoint p.2).tape p.1).pos)
  refine ⟨Finset.univ.image position, ?_, ?_⟩
  · simpa using Finset.card_image_le (s := Finset.univ) (f := position)
  · intro u hu c hc i
    let v : Fin (steps + 1) := ⟨u, by omega⟩
    have h : ∃ d, Trace (TM.advance m) init v.val d := ⟨c, hc⟩
    have he : endpoint v = c := by
      dsimp only [endpoint]
      rw [dite_eq_left h]
      exact trace_endpoint_unique h.choose_spec hc
    exact Finset.mem_image.mpr ⟨(i, v), Finset.mem_univ _, by simp [position, he]⟩

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSplitCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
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

end TapeSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramLoaderRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct cells across table installation and interpretation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace TapeSequence

open IntegerMultiplication

/-- Handoff leaves all head positions fixed. The union of two per-machine
physical cell covers contains every position in the composite run. -/
theorem visitsAtMost {A Q R I : Type} (m : TM.Rule A Q I) (n : TM.Rule A R I) (entry : R)
    {a b : TM.Config A Q I} {z : TM.Config A R I} {s t S T : ℕ}
    (first : Trace (TM.advance m) a s b) (halt : TM.advance m b = none)
    (second : Trace (TM.advance n) ⟨entry,b.tape⟩ t z)
    (firstSpace : VisitsAtMost m a s S) (secondSpace : VisitsAtMost n ⟨entry,b.tape⟩ t T) :
    VisitsAtMost (rule m n entry) (relabel Sum.inl a) (s+1+t) (S+T) := by
  classical
  obtain ⟨set₁,h₁,f₁⟩ := firstSpace
  obtain ⟨set₂,h₂,f₂⟩ := secondSpace
  refine ⟨set₁ ∪ set₂, le_trans (Finset.card_union_le _ _) (Nat.add_le_add h₁ h₂), ?_⟩
  intro u hu c hc i
  by_cases small : u ≤ s
  · obtain ⟨x,hx,_⟩ := trace_split first small
    have eq := trace_endpoint_unique hc (first_trace m n entry hx)
    rw [eq]
    exact Finset.mem_union_left _ (f₁ u small x hx i)
  · have past : s+1 ≤ u := by omega
    let v := u-(s+1)
    have hv : v ≤ t := by dsimp [v]; omega
    obtain ⟨y,hy,_⟩ := trace_split second hv
    have swap := (first_trace m n entry first).trans (Trace.single (handoff m n entry halt))
    have ht := swap.trans (second_trace m n entry hy)
    rw [show s+1+v = u by dsimp [v]; omega] at ht
    rw [trace_endpoint_unique hc ht]
    exact Finset.mem_union_right _ (f₂ v hv y hy i)

end TapeSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOPipeline
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_done _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_emit _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_prev _root_.OAI.Computability.NearSquareRoot.Generator.CompactRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single physical rule for expansion, simulation and compaction

The dedicated public input and output heads are parked throughout simulation.
The two adapters use the designated input and output tapes of the core. Each
change of phase consumes a physical transition. All rules operate on the same
four-letter alphabet.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Pipeline
open IntegerMultiplication TM
open Public (Letter)

variable {A I Q : Type} [DecidableEq I]

private theorem putInput {D : Type} (inp : I) (raw dst parked : D) (s : I → D) :
    (inputRoute inp).put (Expand.pair raw dst) (store raw parked s) =
      store raw parked (Function.update s inp dst) := by
  funext j
  rcases j with (b | i)
  · cases b <;> rfl
  · by_cases he : i = inp <;> simp [inputRoute,Route.put,Expand.pair,store,Function.update,he]

private theorem putOutput {D : Type} (out : I) (raw dst old : D) (s : I → D) :
    (outputRoute out).put (fun i : Bool => if i then dst else s out) (store raw old s) =
      store raw dst s := by
  funext j
  rcases j with (b | i)
  · cases b <;> rfl
  · by_cases he : i = out <;> simp [outputRoute,Route.put,store,he]

variable [Fintype I]

/-- An aligned, halted core with a certified encoded output yields a literal
input-to-output run. Both adapters and their two handoffs are charged. The
linear adapter cell covers add to the core's own space certificate. -/
theorem run (c : Code A) (srcBit : Bool → A) (srcSep srcBlank : A)
    (hb : c.enc srcBlank = fun _ => none) (decode : A → Option Bool)
    (empty : decode srcBlank = none) (digits : ∀ b, decode (srcBit b) = some b)
    (inp out : I) (core : Rule Letter Q I) (q : Q) (x y z : List Bool)
    {t cells : ℕ} (finish : Config Letter Q I)
    (hist : Trace (advance core) ⟨q,coreLoad c srcBit srcSep inp x y⟩ t finish)
    (halt : advance core finish = none)
    (result : finish.tape out = Tape.loaded none ((c.encodeList (z.map srcBit)).map Public.emb))
    (space : VisitsAtMost core ⟨q,coreLoad c srcBit srcSep inp x y⟩ t cells) :
    let m := machine c srcBit srcSep decode inp out core q
    let init := (⟨entry A Q c.width,publicLoad x y⟩ : Config Letter (Control A Q c.width) (Index I))
    let e := expandSteps c.width x y
    let d := compactSteps c.width z
    let K := Fintype.card (Index I)
    let stop := ⟨Sum.inr Compact.Phase.done,
      store (Tape.loaded none (rawWord x y)) (Tape.loaded none (z.map Public.bit)) finish.tape⟩
    Trace (advance m) init (e+1+t+1+d) stop ∧ advance m stop = none ∧
      VisitsAtMost m init (e+1+t+1+d) (2*(e+1)+K+(cells+K)+(2*(d+1)+K)) := by
  let raw := Tape.loaded none (rawWord x y)
  let clean := Tape.loaded none ([] : List Letter)
  let data := Tape.loaded none ((c.encodeList (srcWord srcBit srcSep x y)).map Public.emb)
  let prod := Tape.loaded none (z.map Public.bit)
  let bank := coreLoad c srcBit srcSep inp x y
  let ef := Expand.rule c (Public.parse srcBit srcSep) Public.emb
  let cf := Compact.rule c digit decode Public.bit Option.isNone
  let em := (inputRoute inp).rule ef
  let cm := (outputRoute out).rule cf
  let mid := (coreRoute I).rule core
  let ei := expandSteps c.width x y
  let di := compactSteps c.width z
  let K := Fintype.card (Index I)
  have er := Public.expandInput c srcBit srcSep x y
  have eh : Trace (advance ef) ⟨.scan,Expand.pair raw clean⟩ ei ⟨.done,Expand.pair raw data⟩ := er.1
  have es := visitsAtMost_of_step_count ef (⟨.scan,Expand.pair raw clean⟩) ei
  have eall := (inputRoute inp).lift ef (store raw clean (fun _ => clean)) eh er.2 es
  rw [putInput,putInput,Function.update_eq_self] at eall
  change Trace (advance em) ⟨.scan,publicLoad x y⟩ ei ⟨.done,store raw clean bank⟩ ∧
    advance em ⟨.done,store raw clean bank⟩ = none ∧
    VisitsAtMost em ⟨.scan,publicLoad x y⟩ ei (Fintype.card Bool*(ei+1)+K) at eall
  have mall := (coreRoute I).lift core (store raw clean bank) hist halt space
  rw [core_store,core_store] at mall
  have cr := Compact.run_encoded c digit decode Public.bit Option.isNone none Public.emb digit_emb
    srcBlank srcBit hb empty digits rfl (fun _ => rfl) z
  let input : Bool → Tape Letter := fun i => if i then clean else finish.tape out
  let output : Bool → Tape Letter := fun i => if i then prod else finish.tape out
  have eqIn : (fun i : Bool => if i then clean else finish.tape out) =
      (fun i : Bool => if i then clean else Tape.loaded (Public.emb none)
        ((c.encodeList (z.map srcBit)).map Public.emb)) := by rw [result]; rfl
  have eqOut : (fun i : Bool => if i then prod else finish.tape out) =
      (fun i : Bool => if i then prod else Tape.loaded (Public.emb none)
        ((c.encodeList (z.map srcBit)).map Public.emb)) := by rw [result]; rfl
  have ch : Trace (advance cf) ⟨Compact.start c,input⟩ di ⟨.done,output⟩ := by
    simpa only [input,output,eqIn,eqOut,cf,di,compactSteps,clean,prod] using cr.1
  have cs := visitsAtMost_of_step_count cf (⟨Compact.start c,input⟩) di
  have call := (outputRoute out).lift cf (store raw clean finish.tape) ch (by rfl) cs
  dsimp only [input,output] at call
  rw [putOutput,putOutput] at call
  let partialM := TapeSequence.rule em mid q
  obtain ⟨prefixRun,prefixHalt⟩ := TapeSequence.run em mid q eall.1 eall.2.1 mall.1 mall.2.1
  have preSpace := TapeSequence.visitsAtMost em mid q eall.1 eall.2.1 mall.1 eall.2.2 mall.2.2
  obtain ⟨fullRun,fullHalt⟩ := TapeSequence.run partialM cm (Compact.start c)
    prefixRun prefixHalt call.1 call.2.1
  have allSpace := TapeSequence.visitsAtMost partialM cm (Compact.start c)
    prefixRun prefixHalt call.1 preSpace call.2.2
  exact ⟨fullRun,fullHalt,by simpa [K,ei,di,machine,partialM,em,mid,cm,ef,cf,TapeSequence.relabel,entry] using allSpace⟩

end CommonAlphabet.Pipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetPublicAligned
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Public serialization with a charged and physically aligned output interface -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Public
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq I]

theorem executeAligned (c : Code A) (m : Rule A Q I) (q : Q) (blank : A)
    (hb : c.enc blank = fun _ => none) (s : I → List A) (n cells : ℕ)
    (y : Config A Q I) (out : I) (z : List A)
    (run : Trace (advance m) (loadedConfig q blank s) n y) (halt : advance m y = none)
    (result : whole blank z (y.tape out)) (space : VisitsAtMost m (loadedConfig q blank s) n cells) :
    let machine := alignedRule c m out q
    let start := loadedConfig (.boot : Align.Phase (PC A Q I c.width)) (none : Letter)
      (fun j : Option I => match j with | none => [] | some i => (c.encodeList (s i)).map emb)
    ∃ t finish, t ≤ 2*clock c n+3 ∧ Trace (advance machine) start t finish ∧
      advance machine finish = none ∧
      finish.tape (some out) = Tape.loaded none ((c.encodeList z).map emb) ∧
      VisitsAtMost machine start t (2*((2*(1+5*c.width)+1)*cells)) := by
  let old := Uniform.CommonBlank.rule (fun _ : I => (none : Option Bool)) (CommonAlphabet.rule c m)
  let x := loadedConfig (readStart (I := I) c q) (none : Letter) (fun i => (c.encodeList (s i)).map emb)
  obtain ⟨v,actual,stop,data,cover⟩ := execute c m q blank hb s n cells y out z run halt result space
  have zero : (x.tape out).pos=0 := rfl
  have distinct : (none : Letter) ≠ sep := by decide
  have positioned := Align.complete out none sep distinct old zero actual stop
  have budget := Align.visits out none sep distinct old zero actual stop cover
  have eq : Align.initial x none = loadedConfig (.boot : Align.Phase (PC A Q I c.width)) (none : Letter)
      (fun j : Option I => match j with | none => [] | some i => (c.encodeList (s i)).map emb) := by
    apply congrArg (Config.mk (.boot : Align.Phase (PC A Q I c.width)))
    funext j
    cases j <;> rfl
  rw [eq] at positioned budget
  exact ⟨_,_, Align.time out zero actual, positioned, rfl, Align.loaded out none v _ data, budget⟩

end CommonAlphabet.Public

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOPipelineSource
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a variable-alphabet source with literal binary I/O

The program table depends on the finite source machine and its enumerations.
The two literal input words and the result are run data. One auxiliary head
repositions the designated output before the two-tape compactor reads it.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonAlphabet.Pipeline
open IntegerMultiplication TM
open Public (Letter)

variable {A I Q : Type} [DecidableEq I]

private theorem input_eq {R : Type} (pc : R) (c : Code A) (srcBit : Bool → A)
    (srcSep : A) (inp : I) (x y : List Bool) :
    loadedConfig pc (none : Letter)
      (fun j : Option I => match j with
        | none => []
        | some i => (c.encodeList (sourceLoad srcBit srcSep inp x y i)).map Public.emb) =
      ⟨pc,coreLoad c srcBit srcSep (some inp) x y⟩ := by
  apply congrArg (Config.mk pc)
  funext i
  cases i with
  | none => simp [coreLoad,load,Function.update]
  | some i =>
    by_cases e : i = inp <;> simp [sourceLoad,coreLoad,load,Function.update,e]

/-- Run the raw four-letter candidate directly. A scheduler may fence, clock or
compose this physical machine before constructing its common transition ROM. -/
theorem literal_from_source [Fintype I] (c : Code A) (srcBit : Bool → A) (srcSep srcBlank : A)
    (hb : c.enc srcBlank = fun _ => none) (decode : A → Option Bool)
    (empty : decode srcBlank = none) (digits : ∀ b, decode (srcBit b) = some b)
    (inp out : I) (m : Rule A Q I) (q : Q) (x y z : List Bool)
    {n cells : ℕ} (finish : Config A Q I)
    (hist : Trace (advance m) (loadedConfig q srcBlank (sourceLoad srcBit srcSep inp x y)) n finish)
    (halt : advance m finish = none) (result : whole srcBlank (z.map srcBit) (finish.tape out))
    (space : VisitsAtMost m (loadedConfig q srcBlank (sourceLoad srcBit srcSep inp x y)) n cells) :
    let candidate := sourceMachine c srcBit srcSep decode inp out m q
    let init := (⟨sourceEntry A Q I c.width,publicLoad x y⟩ : Config Letter _ (Index (Option I)))
    let e := expandSteps c.width x y
    let d := compactSteps c.width z
    let H := Fintype.card (Index (Option I))
    let coreSpace := 2*((2*(1+5*c.width)+1)*cells)
    ∃ ticks stop, ticks ≤ e+1+(2*clock c n+3)+1+d ∧ Trace (advance candidate) init ticks stop ∧
      advance candidate stop = none ∧ stop.tape (.inl true) = Tape.loaded none (z.map Public.bit) ∧
      VisitsAtMost candidate init ticks (2*(e+1)+H+(coreSpace+H)+(2*(d+1)+H)) := by
  obtain ⟨t,w,ht,run,done,word,cells'⟩ := Public.executeAligned c m q srcBlank hb
    (sourceLoad srcBit srcSep inp x y) n cells finish out (z.map srcBit) hist halt result space
  let start : Config Letter (Align.Phase (PC A Q I c.width)) (Option I) :=
    ⟨.boot,coreLoad c srcBit srcSep (some inp) x y⟩
  have hstart := input_eq (Align.Phase.boot : Align.Phase (PC A Q I c.width)) c srcBit srcSep inp x y
  have actual : Trace (advance (Public.alignedRule c m out q)) start t w := by
    dsimp only [start]
    rw [← hstart]
    exact run
  have cover' : VisitsAtMost (Public.alignedRule c m out q) start t
      (2*((2*(1+5*c.width)+1)*cells)) := by
    dsimp only [start]
    rw [← hstart]
    exact cells'
  obtain ⟨trace,stopped,cover⟩ := Pipeline.run c srcBit srcSep srcBlank hb decode empty digits
    (some inp) (some out) (Public.alignedRule c m out q) .boot x y z w actual done word cover'
  exact ⟨_,_,by omega,trace,stopped,rfl,cover⟩

end CommonAlphabet.Pipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductCanonical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniqueness of the full-width, most-significant-first product word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication

/-- The bit-level postcondition in the independent machine specification singles
out precisely the canonical padded word of the P192 multiplication interface. -/
theorem product_postcondition_iff {n : ℕ} (x y z : List Bool) (hx : x.length = n) (hy : y.length = n) :
    z.length = 2*n ∧ bitValue z = bitValue x * bitValue y ↔ z = Lea.answer (x,y) := by
  have both : x.length = y.length := hx.trans hy.symm
  have hlen := Lea.date_length (x,y)
  have hval := Lea.value_answer (j := (x,y)) both
  change (Lea.answer (x,y)).length = 2*x.length at hlen
  change bitValue (Lea.answer (x,y)) = bitValue x * bitValue y at hval
  rw [hx] at hlen
  constructor
  · rintro ⟨hl,hv⟩
    apply List.reverse_inj.mp
    apply Bits.word_inject
    · simpa only [List.length_reverse] using hl.trans hlen.symm
    · simpa only [← endianness] using hv.trans hval.symm
  · rintro rfl
    exact ⟨hlen, hval⟩

end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotLift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_background _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_output _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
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

end Uniform.SlotLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMultiplicationInputs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite input families and the scheduler's absolute linear space radius -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine

private theorem ofFn_get_cast (x : List Bool) {n : ℕ} (hx : x.length = n) :
    List.ofFn (fun k : Fin n => x.get (k.cast hx.symm)) = x := by
  subst n
  exact List.ofFn_get x

@[simp] theorem xbits_inputOfLists (n : ℕ) (hn : 0 < n) (x y : List Bool) (hx : x.length = n)
    (hy : y.length = n) : xbits (inputOfLists n hn x y hx hy) = x := ofFn_get_cast x hx

@[simp] theorem ybits_inputOfLists (n : ℕ) (hn : 0 < n) (x y : List Bool) (hx : x.length = n)
    (hy : y.length = n) : ybits (inputOfLists n hn x y hx hy) = y := ofFn_get_cast y hy

theorem exists_input (n : ℕ) (hn : 0 < n) (x y : List Bool) (hx : x.length = n) (hy : y.length = n) :
    ∃ u : Input n, xbits u = x ∧ ybits u = y :=
  ⟨inputOfLists n hn x y hx hy, xbits_inputOfLists .., ybits_inputOfLists ..⟩

end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running an active digit machine beside parked controller tapes

Each local tape can start at its own physical address. A fixed symbol
projection and update run the local rule while preserving persistent mark
tracks at their absolute addresses. Tapes outside the chosen bank retain
both their entire contents and their current head positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingBank

open IntegerMultiplication TM
open CommonAlphabet.Pipeline

variable {A B Q I J : Type}

variable {p : Track A B}

private theorem tape_apply (f : Frame p I) (i : I) (t : Tape A) (op : A × Move) :
    (tape f i t).apply (p.write ((tape f i t).view 0) op.1,op.2) = tape f i (t.apply op) := by
  rcases op with ⟨a,m⟩
  change Tape.mk _ _ = Tape.mk _ _
  rw [Tape.mk.injEq]
  refine ⟨by simp only [tape,Tape.apply,add_assoc],funext fun k => ?_⟩
  simp only [tape,Tape.apply,add_zero]
  split_ifs with h
  · rw [f.write_enc]
    congr 1
    omega
  · congr 1
    omega

theorem advance_config (p : Track A B) (f : Frame p I) (m : Rule A Q I) (x : Config A Q I) :
    advance (symbols p m) (config f x) = (advance m x).map (config f) := by
  have read : p.read ∘ (fun j => ((config f x).tape j).view 0) = fun j => (x.tape j).view 0 := by
    funext j
    exact f.read_enc ..
  unfold advance symbols
  rw [read,Option.map_map]
  dsimp only [config]
  cases h : m x.pc (fun i => (x.tape i).view 0) with
  | none => rfl
  | some op =>
    obtain ⟨q,act⟩ := op
    simp only [Option.map_some,Function.comp_apply,config,Option.some.injEq,Config.mk.injEq,
      true_and]
    exact funext fun i => tape_apply f i (x.tape i) (act i)

theorem trace (f : Frame p I) (m : Rule A Q I) {x y : Config A Q I} {n : ℕ}
    (h : Trace (advance m) x n y) :
    Trace (advance (symbols p m)) (config f x) n (config f y) := by
  induction h with
  | nil => exact .nil _
  | cons hh _ ih => exact .cons (by rw [advance_config,hh]; rfl) ih

private theorem parked_eq (r : Route I J) (f : Frame p I) (s : J → Tape B) (x : Config A Q I) :
    parked r f s x = CommonTapes.config r.index s (config f x) := by
  simp only [parked,CommonTapes.config,Route.put_eq,config]

theorem run (r : Route I J) (p : Track A B) (f : Frame p I) (s : J → Tape B)
    (m : Rule A Q I) {x y : Config A Q I} {n : ℕ} (h : Trace (advance m) x n y) :
    Trace (advance (rule r p m)) (parked r f s x) n (parked r f s y) := by
  simp only [rule,Route.rule_eq,parked_eq]
  exact CommonTapes.trace r.index _ s (trace f m h)

theorem halt (r : Route I J) (p : Track A B) (f : Frame p I) (s : J → Tape B)
    (m : Rule A Q I) {x : Config A Q I} (h : advance m x = none) :
    advance (rule r p m) (parked r f s x) = none := by
  rw [rule,Route.rule_eq,parked_eq,CommonTapes.advance_config,advance_config,h]
  rfl

theorem off (r : Route I J) (f : Frame p I) (s : J → Tape B) (x : Config A Q I)
    (j : J) (hj : ¬ ∃ i, r.index i = j) : (parked r f s x).tape j = s j := by
  rw [parked_eq]
  exact CommonTapes.extend_off r.index _ s j hj

theorem inside (r : Route I J) (f : Frame p I) (s : J → Tape B) (x : Config A Q I)
    (i : I) : (parked r f s x).tape (r.index i) = tape f i (x.tape i) := by
  rw [parked_eq]
  exact CommonTapes.extend_apply ..

/-- On every prefix the active heads move by precisely the displacement of
the corresponding isolated run. The bound uses no code-size factor on any
parked shelf. -/
theorem prefix_bounds (r : Route I J) (p : Track A B) (f : Frame p I) (s : J → Tape B)
    (m : Rule A Q I) {x y : Config A Q I} {n S : ℕ} (h : Trace (advance m) x n y)
    (hs : VisitsAtMost m x n S) {u : ℕ} (hu : u ≤ n) {z : Config B Q J}
    (hz : Trace (advance (rule r p m)) (parked r f s x) u z) :
    (∀ i, f.offset i + (x.tape i).pos - S ≤ (z.tape (r.index i)).pos ∧
      (z.tape (r.index i)).pos ≤ f.offset i + (x.tape i).pos + S) ∧
    ∀ j, (¬ ∃ i, r.index i = j) → z.tape j = s j := by
  obtain ⟨v,hv,_⟩ := trace_split h hu
  have eq := trace_endpoint_unique hz (run r p f s m hv)
  subst z
  refine ⟨fun i => ?_, fun j hj => off r f s v j hj⟩
  have h := Uniform.radius_of_visits hs hu hv i
  rw [inside]
  change _ ≤ f.offset i + (v.tape i).pos ∧ f.offset i + (v.tape i).pos ≤ _
  omega

end StagingBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingCall
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A physical public digit computation on the staged tapes

Only the candidate's four public letters are mapped into the controller's
fixed alphabet. Its output head starts at the translated register top.
The other controller shelves are preserved exactly while the digit executes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingCall

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline StagingPorts
open ChunkTask ChunkLoop Bits

variable {J I Q X : Type} [DecidableEq J]

theorem initial_heads (x y : Word) (i : Index I) : ((publicLoad x y) i).pos = 0 := by
  rcases i with b|j
  · cases b <;> rfl
  · rfl

end StagingCall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSource
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Converting a source digit rule only at the short-multiplication boundary -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSource

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline Bits
open ChunkLoop ChunkTask

variable {A Q I : Type} [DecidableEq I] [Fintype I]

/-- Both constants may depend on the *digit* alphabet. Only its local
operands, run and workspace pay those factors. -/
theorem computes (c : CommonAlphabet.Code A) (bit : Bool → A) (sep blank : A)
    (hb : c.enc blank = fun _ => none) (decode : A → Option Bool)
    (empty : decode blank = none) (digits : ∀ b, decode (bit b) = some b)
    (inp out : I) (m : Rule A Q I) (q : Q) (f : Operands → Word) (T S : ℕ → ℕ)
    (source : Computes m q blank sep bit inp out f T S)
    (width : ∀ a : EqualWords, (f a.val).length = 2*a.val.1.length) :
    let H := Fintype.card (Index (Option I))
    StagingCall.Computes (sourceMachine c bit sep decode inp out m q) (sourceEntry A Q I c.width) f
      (fun u => 32*(c.width+1)*(T u+u+1))
      (fun u => (48*(c.width+1)+3*H)*(S u+u+1)) := by
  dsimp only
  intro a
  obtain ⟨t,ht,z,path,halt,word,space⟩ := source a
  obtain ⟨ticks,stop,clocked,run,done,outWord,visited⟩ := literal_from_source c bit sep blank hb
    decode empty digits inp out m q a.val.1 a.val.2 (f a.val) z path halt word space
  have lengths : a.val.1.length = a.val.2.length := a.property.1
  have hw := width a
  let u := a.val.1.length
  let H := Fintype.card (Index (Option I))
  refine ⟨ticks,clocked.trans ?_,stop,run,done,outWord,?_⟩
  · simp only [expandSteps,compactSteps,clock,hw,← lengths]
    have h := Nat.mul_le_mul_left (1+5*c.width) ht
    nlinarith
  · obtain ⟨cells,cap,cover⟩ := visited
    refine ⟨cells,cap.trans ?_,cover⟩
    simp only [expandSteps,compactSteps,hw,← lengths]
    change _ ≤ (48*(c.width+1)+3*H)*(S u+u+1)
    change 2*(2*(c.width+1)*(u+1+u)+2+1)+H+
      (2*((2*(1+5*c.width)+1)*S u)+H)+(2*(2*((c.width+1)*(2*u+1))+1)+H) ≤ _
    nlinarith

end StagingSource

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFallback
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The schoolbook fallback on exactly the shared public ports and alphabet -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingFallback

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open ChunkTask ChunkLoop ScheduleMachine

noncomputable section
open scoped Classical

attribute [local instance] OAI.Computability.NearSquareRoot.StagingFallback.instFintypeASchool
attribute [local instance] OAI.Computability.NearSquareRoot.StagingFallback.instFintypeISchool
attribute [local instance] OAI.Computability.NearSquareRoot.StagingFallback.instDecidableEqISchool
private theorem empty : decodeSchool school.blank = none := by
  simp [decodeSchool,(school.bits.2.1 true).2.symm,(school.bits.2.1 false).2.symm]

private theorem digits (b : Bool) : decodeSchool (school.bit b) = some b := by
  cases b <;> simp [decodeSchool,school.bits.1.ne Bool.false_ne_true]

private theorem from_input (x y : List Bool) :
    initialConfig school.beginState school.inp school.bit school.sep school.blank x y =
    loadedConfig school.beginState school.blank (sourceLoad school.bit school.sep school.inp x y) := by
  apply congrArg (Config.mk _)
  funext j
  by_cases eq : j = school.inp <;>
    simp [sourceLoad,load,srcWord,eq]

private theorem raw : StagingSource.Computes school.machine school.beginState school.blank school.sep school.bit
    school.inp school.out Lea.answer (fun n => school.time*n^2) (fun n => school.space*n) := by
  intro a
  obtain ⟨u,hx,hy⟩ := exists_input a.val.1.length a.property.2 a.val.1 a.val.2 rfl a.property.1.symm
  obtain ⟨t,z,w,h,stop,out,width,val,ht,hs⟩ := school.runs _ u
  rw [hx,hy,from_input] at h hs
  rw [hx,hy] at val
  have word := (ProductRecovery.product_postcondition_iff a.val.1 a.val.2 w rfl a.property.1.symm).mp ⟨width,val⟩
  exact ⟨t,ht,z,h,stop,word ▸ out,hs⟩

private theorem literal (a : EqualWords) :
    ∃ t z, t+1 ≤ time*(a.val.1.length+1)^2 ∧
      Trace (advance publicMachine) ⟨start,publicLoad a.val.1 a.val.2⟩ t z ∧
      advance publicMachine z = none ∧ z.tape (.inl true) = Tape.loaded none ((Lea.answer a.val).map Public.bit) ∧
      VisitsAtMost publicMachine ⟨start,publicLoad a.val.1 a.val.2⟩ t (space*(a.val.1.length+1)) := by
  have c := StagingSource.computes code school.bit school.sep school.blank (oneHot_blank ..) decodeSchool empty digits
    school.inp school.out school.machine school.beginState Lea.answer _ _ raw (fun _ => Lea.date_length _)
  obtain ⟨t,ht,z,h,halt,out,vis⟩ := c a
  refine ⟨t,z,?_,h,halt,out,?_⟩
  · unfold time
    have h := Nat.mul_le_mul_left (32*(code.width+1))
      (show school.time*a.val.1.length^2+a.val.1.length+1 ≤ (school.time+3)*(a.val.1.length+1)^2 by nlinarith)
    rw [←Nat.mul_assoc] at h
    nlinarith
  · obtain ⟨cells,count,cover⟩ := vis
    refine ⟨cells,count.trans ?_,cover⟩
    unfold space
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)

private theorem mapped (d : Driver) (i : Pipeline.Index Private) (xs : List Public.Letter) :
    StagingBank.tape (frame d) i (Tape.loaded none xs) =
      Tape.loaded (StagingProtection.blank d) (xs.map (embed d)) := by
  change Tape.mk _ _ = Tape.mk _ _
  rw [Tape.mk.injEq]
  refine ⟨rfl,funext fun j => ?_⟩
  cases j with
  | negSucc => rfl
  | ofNat k =>
    change embed d (xs[k]?.getD none) = ((xs.map (embed d))[k]?).getD _
    rw [List.getElem?_map]
    cases xs[k]? <;> rfl

private theorem initial (d : Driver) (I : Type) (x y : List Bool) :
    parked d I ⟨start,publicLoad x y⟩ = initialConfig start (inp d I) (StagingProtection.bit d)
      (StagingSerialize.put d .sep) (StagingProtection.blank d) x y := by
  change Config.mk _ _ = Config.mk _ _
  rw [Config.mk.injEq]
  refine ⟨rfl,funext fun j => ?_⟩
  change ((parked d I ⟨start,publicLoad x y⟩).tape j) = (initialConfig start (inp d I) (StagingProtection.bit d) (StagingSerialize.put d .sep) (StagingProtection.blank d) x y).tape j
  by_cases active : ∃ i, (schoolRoute d I).index i = j
  · obtain ⟨i,rfl⟩ := active
    rw [parked,StagingBank.inside]
    rcases i with (_|_)|s
    · change StagingBank.tape _ _ (Tape.loaded none (rawWord x y)) = (initialConfig ..).tape (inp d I)
      simp only [initialConfig,ite_true, if_true,mapped,rawWord,List.map_append,List.map_cons,List.map_map,List.append_assoc,List.singleton_append]
      rfl
    · change StagingBank.tape _ _ (Tape.loaded none []) = (initialConfig ..).tape (out d I)
      simp [initialConfig,out,inp,mapped]
    · change StagingBank.tape _ _ (Tape.loaded none []) = (initialConfig ..).tape (Sum.inr s)
      simp [initialConfig,inp,mapped]
  · rw [parked,StagingBank.off _ _ _ _ _ active]
    have h : j ≠ inp d I := by rintro rfl; exact active ⟨.inl false,rfl⟩
    simp [initialConfig,h]

/-- The polynomial fallback starts on the same literal operands as every
generated positive candidate, with all other tapes blank. -/
theorem runs_q684_oai (d : Driver) (I : Type) (n : ℕ) (u : ScheduleMachine.Input n) :
    let p := ports d I
    let x := xbits u
    let y := ybits u
    ∃ t z, t+1 ≤ time*(n+1)^2 ∧ FencedRun (machine d I) (fun _ => -((space*(n+1):ℕ):ℤ))
        (fun _ => ((space*(n+1):ℕ):ℤ)) (initialConfig start p.inp p.bit p.sep p.blank x y) t z ∧
      advance (machine d I) z = none ∧ z.tape p.out = Tape.loaded p.blank ((Lea.answer (x,y)).map p.bit) := by
  let a : EqualWords := ⟨(xbits u,ybits u),by simp,by simpa using u.property⟩
  obtain ⟨t,z,ht,path,halt,outWord,vis⟩ := literal a
  have size : a.val.1.length = n := xbits_length u
  rw [size] at ht vis
  have tr := StagingBank.run (schoolRoute d I) (track d) (frame d)
    (fun _ => Tape.loaded (StagingProtection.blank d) []) publicMachine path
  have hf := StagingBank.halt (schoolRoute d I) (track d) (frame d)
    (fun _ => Tape.loaded (StagingProtection.blank d) []) publicMachine halt
  have init : parked d I ⟨start,publicLoad (xbits u) (ybits u)⟩ =
      initialConfig start (ports d I).inp (ports d I).bit (ports d I).sep (ports d I).blank (xbits u) (ybits u) :=
    initial d I _ _
  refine ⟨t,parked d I z,ht,⟨?_,?_⟩,hf,?_⟩
  · rw [← init]
    exact tr
  · intro k hk v prefixRun j
    rw [← init] at prefixRun
    obtain ⟨along,off⟩ := StagingBank.prefix_bounds (schoolRoute d I) (track d) (frame d)
      (fun _ => Tape.loaded (StagingProtection.blank d) []) publicMachine path vis hk prefixRun
    by_cases h : ∃ i, (schoolRoute d I).index i = j
    · obtain ⟨i,rfl⟩ := h
      simpa only [frame,StagingCall.initial_heads,Config.tape,zero_add,zero_sub] using along i
    · rw [off j h]
      change -((space*(n+1):ℕ):ℤ) ≤ 0 ∧ (0:ℤ) ≤ ((space*(n+1):ℕ):ℤ)
      have h : (0:ℤ) ≤ ((space*(n+1):ℕ):ℤ) := Int.natCast_nonneg _
      exact ⟨by omega,h⟩
  · change (parked d I z).tape ((schoolRoute d I).index (.inl true)) = _
    rw [parked,StagingBank.inside,outWord,mapped,List.map_map]
    rfl

end
end StagingFallback

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.StagingFallback.runs_q684_oai := @OAI.Computability.NearSquareRoot.StagingFallback.runs_q684_oai
