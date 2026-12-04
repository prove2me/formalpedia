-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.Generator.Staged.comparisons_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:24:11.896577+00:00
-- url     : https://prove2.me/submissions/5ac38182-f3bd-45be-8274-3da911f65939

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024
import Theorems.hex_8b.hex_70.Thm_OAI_Computability_NearSquareRoot_StagingFallback_runs_q684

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
-- module Solutions.OAIQ684N.NearSquareRoot_VisitedCells
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct physical cells visited by a deterministic multitape execution -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

/-- Two halting traces from the same start must take the same time and have the same endpoint. -/
theorem halting_trace_unique {X : Type*} {step : X → Option X} {x y z : X}
    {n m : ℕ} (hy : Trace step x n y) (halt_y : step y = none)
    (hz : Trace step x m z) (halt_z : step z = none) : n = m ∧ y = z := by
  induction hy generalizing m z with
  | nil x =>
    cases hz with
    | nil => exact ⟨rfl, rfl⟩
    | cons h _ => rw [halt_y] at h; contradiction
  | @cons x a y n hxa _ ih =>
    cases hz with
    | nil => rw [halt_z] at hxa; contradiction
    | @cons _ b _ k hxb hb =>
      have hab : a = b := Option.some.inj (hxa.symm.trans hxb)
      subst b
      obtain ⟨rfl, rfl⟩ := ih halt_y hb halt_z
      exact ⟨rfl, rfl⟩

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

end CommonTapes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetIOPipelineRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

end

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
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleFence
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit products inside a common space fence

The uniform multiplier splits each operand into a power-of-two number of
chunks before running a candidate on a pair of chunks. Padding is independent
of the values of the operands, so these estimates also apply to inputs with
leading zeros.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform

theorem chunkWidth_bounds {n r : ℕ} (hr : 0 < r) :
    n ≤ r * chunkWidth n r ∧ r * chunkWidth n r < n + r := by
  constructor
  · exact (ceilDiv_le_iff_le_mul hr).1 le_rfl
  · unfold chunkWidth
    rw [Nat.ceilDiv_eq_add_pred_div, mul_comm]
    have := Nat.div_mul_le_self (n + r - 1) r
    omega

/-- A fixed split preserves every eventual lower cutoff for the candidate
once the total length is at least the split count times that cutoff. -/
theorem cutoff_le_chunkWidth {m n r : ℕ} (hr : 0 < r) (hm : r * m ≤ n) :
    m ≤ chunkWidth n r :=
  Nat.le_of_mul_le_mul_left (hm.trans (chunkWidth_bounds hr).1) hr

/-- If a candidate needs at most `c*(u+1)` cells on `u`-bit operands,
one fixed split fits in the same `n`-cell fence at every large length. -/
theorem chunkWidth_fits {c n r : ℕ} (hr : 0 < r) (hc : 2 * c ≤ r)
    (hn : 2 * r ≤ n) : c * (chunkWidth n r + 1) ≤ n := by
  have hpad := (chunkWidth_bounds (n := n) hr).2
  have h := Nat.mul_le_mul_right (chunkWidth n r + 1) hc
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_add, Nat.mul_one] at h
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Every candidate with a linear space constant has a permissible dyadic split. -/
theorem exists_dyadic_split (c : ℕ) :
    ∃ k : ℕ, ∀ n ≥ 2 * 2 ^ k,
      2 ^ k ≤ n ∧ c * (chunkWidth n (2 ^ k) + 1) ≤ n := by
  refine ⟨2 * c, fun n hn => ⟨by omega, ?_⟩⟩
  exact chunkWidth_fits (by positivity) (Nat.le_of_lt (Nat.lt_two_pow_self)) hn

private theorem chunkExpansion (b x r : ℕ) :
    (∑ i ∈ Finset.range r, chunkDigit b x i * b ^ i) + x / b ^ r * b ^ r = x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ, ← Nat.div_div_eq_div_mul]
    unfold chunkDigit
    calc
      _ = (∑ i ∈ Finset.range r, x / b ^ i % b * b ^ i) +
          (x / b ^ r % b + b * (x / b ^ r / b)) * b ^ r := by ring
      _ = x := by rw [Nat.mod_add_div]; exact ih

theorem sum_chunkDigits {b x r : ℕ} (hx : x < b ^ r) :
    ∑ i ∈ Finset.range r, chunkDigit b x i * b ^ i = x := by
  simpa [Nat.div_eq_of_lt hx] using chunkExpansion b x r

/-- The exact value added to the accumulator by all the shifted digit products. -/
theorem sum_shifted_products {b x y r : ℕ} (hx : x < b ^ r) (hy : y < b ^ r) :
    ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
      chunkDigit b x i * chunkDigit b y j * b ^ (i + j) = x * y := by
  calc
    _ = (∑ i ∈ Finset.range r, chunkDigit b x i * b ^ i) *
        (∑ j ∈ Finset.range r, chunkDigit b y j * b ^ j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    _ = _ := by rw [sum_chunkDigits hx, sum_chunkDigits hy]

/-- The dyadic padded expansion computes the original product. Its magnitude
fits even in the original unpadded `2*n` output positions. -/
theorem padded_product {n r x y : ℕ} (hr : 0 < r) (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    let b := 2 ^ chunkWidth n r
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
        chunkDigit b x i * chunkDigit b y j * b ^ (i+j)) = x * y ∧
      x * y < 2 ^ (2 * n) := by
  dsimp only
  have hpow : 2 ^ n ≤ (2 ^ chunkWidth n r) ^ r := by
    rw [← pow_mul, Nat.mul_comm (chunkWidth n r)]
    exact Nat.pow_le_pow_right (by decide) (chunkWidth_bounds hr).1
  refine ⟨sum_shifted_products (hx.trans_le hpow) (hy.trans_le hpow), ?_⟩
  rw [two_mul, pow_add]
  calc x * y ≤ x * 2 ^ n := Nat.mul_le_mul_left _ hy.le
       _ < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_pos_right hx (by positivity)

end Uniform

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential digit operations for a fenced attempt

The chunk addresses and widths travel on tape as unary cursors. Each operation
uses one fixed P192 program for every cursor length.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkArithmetic

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

private theorem eq_tally_length (u : Tally) : u = tally u.length := by
  induction u with
  | nil => rfl
  | cons a l ih => simpa [List.length_cons] using congrArg (() :: ·) ih

private theorem value_drop (d : ℕ) (x : Word) : value (x.drop d) = value x / 2 ^ d := by
  induction d generalizing x with
  | zero => simp
  | succ k ih =>
    cases x with
    | nil => simp
    | cons a l =>
      rw [List.drop_succ_cons, ih, pow_succ', ← Nat.div_div_eq_div_mul, value_half]

theorem extract_length (o u : Tally) (x : Word) :
    (extract (o,u,x)).length = u.length := by
  change (resize (u, x.drop o.length)).reverse.length = u.length
  rw [List.length_reverse, show resize (u, x.drop o.length) = sized u.length (x.drop o.length)
    from congrArg (fun t => resize (t, x.drop o.length)) (eq_tally_length u), sized_length]

theorem extract_value (o u : Tally) (x : Word) :
    bitValue (extract (o,u,x)) = value x / 2 ^ o.length % 2 ^ u.length := by
  rw [endianness, extract, List.reverse_reverse]
  change value (resize (u, x.drop o.length)) = _
  rw [show resize (u, x.drop o.length) = sized u.length (x.drop o.length)
    from congrArg (fun t => resize (t, x.drop o.length)) (eq_tally_length u)]
  rw [sized_low, value_drop]

/-- At offset `i*u`, the input to the digit multiplier is exactly the digit
with index `i` in the base used by the reconstruction theorem. -/
theorem extract_chunkDigit (o u : Tally) (x : Word) (i : ℕ) (h : o.length = i*u.length) :
    bitValue (extract (o,u,x)) = Uniform.chunkDigit (2 ^ u.length) (value x) i := by
  rw [extract_value, Uniform.chunkDigit, ← pow_mul, h, Nat.mul_comm i]

private theorem accumulate_eq (o : Tally) (z a : Word) :
    accumulate (o,z,a) = sized a.length (add (a, shift (o,z.reverse))) := by
  change resize (ruler a, _) = _
  have h : ruler a = tally a.length := by simp [ruler, tally]
  rw [h]
  rfl

theorem accumulate_length (o : Tally) (z a : Word) :
    (accumulate (o,z,a)).length = a.length := by simp [accumulate_eq]

theorem accumulate_value (o : Tally) (z a : Word) :
    value (accumulate (o,z,a)) = (value a + 2 ^ o.length * bitValue z) % 2 ^ a.length := by
  rw [accumulate_eq, sized_low, add_val, shift_value, endianness]

end ChunkArithmetic

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Space fences on simulated multitape steps

A fence attaches two read-only bits to each symbol. At an endpoint an outward move
of any head causes the whole attempted transition to abort. The aborted state is
distinguishable from an ordinary halt. The test is performed by finite control
on the symbols under the physical heads and costs one transition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Fence

open IntegerMultiplication TM

variable {A Q I : Type}

private theorem permits_iff {lo hi p : ℤ} (hl : lo ≤ p) (hr : p ≤ hi) (d : Move) :
    permits (bits lo hi p) d = true ↔ lo ≤ p + d.shift ∧ p + d.shift ≤ hi := by
  cases d <;> simp [permits, bits, Move.shift] <;> omega

private theorem markedTape_apply (lo hi : ℤ) (x : Tape A) (o : A × Move) :
    (markedTape lo hi x).apply ((o.1, bits lo hi x.pos), o.2) =
      markedTape lo hi (x.apply o) := by
  unfold markedTape Tape.apply
  congr 1
  funext k
  by_cases h : k + o.2.shift = 0
  · have hp : x.pos + o.2.shift + k = x.pos := by omega
    simp [h, hp]
  · have hp : x.pos + o.2.shift + k = x.pos + (k + o.2.shift) := by omega
    simp [h, hp]

private theorem stay_put {B : Type} (x : Tape B) :
    x.apply (x.view 0, Move.stay) = x := by
  cases x with
  | mk p f =>
    simp [Tape.apply, Move.shift]
    funext k
    split <;> simp_all

/-- Physical transition equation in absolute coordinates. The coordinate test
in the specification is implemented by the local two-bit guard. -/
theorem advance_marked [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    (x : Config A Q I) (hx : within lo hi x) :
    advance (guard m) (marked lo hi false x) =
      (advance m x).map (fun y =>
        if within lo hi y then marked lo hi false y else marked lo hi true x) := by
  cases ht : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance, guard, marked, markedTape, ht]
  | some qo =>
    rcases qo with ⟨q, o⟩
    let y : Config A Q I := ⟨q, fun i => (x.tape i).apply (o i)⟩
    have hcond :
        (∀ i, permits (bits (lo i) (hi i) (x.tape i).pos) (o i).2 = true) ↔
          within lo hi y :=
      forall_congr' fun i => permits_iff (hx i).1 (hx i).2 _
    change (guard m (false, x.pc) (fun i => ((x.tape i).view 0,
      bits (lo i) (hi i) ((x.tape i).pos + 0)))).map _ = _
    by_cases hy : within lo hi y
    · have hall := hcond.mpr hy
      dsimp only [y] at hy
      simp [guard, ht, advance, hall, hy]
      congr 2
      funext i
      exact markedTape_apply _ _ _ _
    · have hfail := mt hcond.mp hy
      dsimp only [y] at hy
      simp [guard, ht, advance, hfail, hy]
      congr 2
      funext i
      simpa [marked, markedTape] using stay_put (markedTape (lo i) (hi i) (x.tape i))

/-- If every prefix fits, the guard reproduces the original trace with exactly
the same number of physical transitions. -/
theorem trace_marked [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    {x y : Config A Q I} {n : ℕ} (h : Trace (advance m) x n y)
    (fits : ∀ {k c}, k ≤ n → Trace (advance m) x k c → within lo hi c) :
    Trace (advance (guard m)) (marked lo hi false x) n (marked lo hi false y) := by
  induction h with
  | nil => exact .nil _
  | @cons x u y n step _ ih =>
    have hx := fits (Nat.zero_le _) (.nil x)
    have hu := fits (by omega : 1 ≤ 1 + n) (Trace.single step)
    refine .cons ?_ (ih ?_)
    · simp [advance_marked m lo hi x hx, step, hu]
    · intro k c hk hkc
      exact fits (by omega) (.cons step hkc)

/-- Each reachable head, even of an unsuccessful timed-out attempt, remains
inside its tape's closed integer interval. -/
theorem trace_within [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    {x : Config A Q I} (hx : within lo hi x) {b : Bool} {n : ℕ}
    {w : Config (Symbol A) (Bool × Q) I}
    (h : Trace (advance (guard m)) (marked lo hi b x) n w) :
    ∃ (z : Config A Q I) (tag : Bool), within lo hi z ∧ w = marked lo hi tag z := by
  generalize heq : marked lo hi b x = initial at h
  induction h generalizing x b with
  | nil init => exact ⟨x, b, hx, heq.symm⟩
  | @cons init u w n step _ ih =>
    subst init
    cases b with
    | true => simp at step
    | false =>
      rw [advance_marked m lo hi x hx] at step
      cases hm : advance m x with
      | none => simp [hm] at step
      | some z =>
        by_cases hz : within lo hi z
        · exact ih hz (by simpa [hm, hz] using step)
        · exact ih hx (by simpa [hm, hz] using step)

/-- Successful guarded execution cannot contain an abort. Removing the two
marker tracks and the flag recovers the original physical execution. -/
theorem reflect_trace [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    {x : Config A Q I} (hx : within lo hi x) {b : Bool} {n : ℕ}
    {w : Config (Symbol A) (Bool × Q) I}
    (h : Trace (advance (guard m)) (marked lo hi b x) n w) (ok : w.pc.1 = false) :
    b = false ∧ ∃ z, within lo hi z ∧ w = marked lo hi false z ∧ Trace (advance m) x n z := by
  generalize heq : marked lo hi b x = initial at h
  induction h generalizing x b with
  | nil init =>
    subst init
    change b = false at ok
    subst b
    exact ⟨rfl, x, hx, rfl, .nil _⟩
  | @cons init u w n step _ ih =>
    subst init
    cases b with
    | true => simp at step
    | false =>
      rw [advance_marked m lo hi x hx] at step
      cases hm : advance m x with
      | none => simp [hm] at step
      | some z =>
        by_cases hz : within lo hi z
        · obtain ⟨_, t, ht, hw, hist⟩ := ih hz ok
            (by simpa [hm, hz] using step : marked lo hi false z = u)
          exact ⟨rfl, t, ht, hw, .cons hm hist⟩
        · obtain ⟨bad, _⟩ := ih hx ok
            (by simpa [hm, hz] using step : marked lo hi true x = u)
          contradiction

theorem reflect_halt [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    {x : Config A Q I} (hx : within lo hi x) {n : ℕ}
    {w : Config (Symbol A) (Bool × Q) I}
    (h : Trace (advance (guard m)) (marked lo hi false x) n w) (ok : w.pc.1 = false)
    (halt : advance (guard m) w = none) :
    ∃ z, w = marked lo hi false z ∧ Trace (advance m) x n z ∧ advance m z = none := by
  obtain ⟨_, z, hz, rfl, hist⟩ := reflect_trace m lo hi hx h ok
  exact ⟨z, rfl, hist, by simpa [advance_marked m lo hi z hz] using halt⟩

end Uniform.Fence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkDispatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite phase control around a shared stack compiler

Each phase runs one command on the same data registers. On return to the
empty control stack, one transition can select a phase and consume a test bit.
The phase label costs no simulated steps inside a command, and the stacks at
every prefix coincide with those of the underlying compiled command.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkDispatch

open IntegerMultiplication IntegerMultiplication.Code

variable {F : Type} [Fintype F] (cmd : F → Cmd)

variable (route : Route cmd)

theorem lift_one (f : F) {x y : Base cmd}
    (h : SM.advance (Prog.compile (area cmd)) x = some y) :
    SM.advance (rule cmd route) (wrap cmd f x) = some (wrap cmd f y) := by
  classical
  cases hc : Prog.compile (area cmd) x.pc (SM.tops x) with
  | none => simp [SM.advance, hc] at h
  | some pair =>
    obtain ⟨q, acts⟩ := pair
    simp only [SM.advance, hc, Option.map_some, Option.some.injEq] at h
    subst y
    change (match Prog.compile (area cmd) x.pc (SM.tops x) with
      | some (q', acts) => some ((f, q'), acts)
      | none => _).map _ = _
    rw [hc]
    rfl

/-- Compiled execution is valid even with parked letters on any data register
and a parked stack of return addresses. -/
theorem compile_phase (f : F) {r s : Reg Ltr} {t : ℕ}
    (h : Prog.Run [] (cmd f) r t s) (returns : List (Prog.Ptr (area cmd))) :
    Trace (SM.advance (Prog.compile (area cmd)))
      (Prog.machine (area cmd) (entry cmd f) r returns) t
      (Prog.machine (area cmd) none s returns) := by
  classical
  have hc := Prog.Run.compile_ok (area cmd) h (good cmd f) (fun i => by simp) returns
  convert hc using 2
  all_goals try with_reducible_and_instances rfl
  change some _ = if h : ([], cmd f) ∈ area cmd then some _ else none
  rw [dite_eq_left (good cmd f (Prog.sites_self _ _))]

private theorem branch {f : F} {r : Reg Ltr} (result : Option (F × Bool))
    (h : route f (SM.tops (endPhase cmd f r)) = result) :
    SM.advance (rule cmd route) (endPhase cmd f r) = result.map (fun (g, pop) =>
      SM.perform (endPhase cmd f r)
        ((g, entry cmd g), if pop then Function.update (fun _ => .skip) (output cmd) .pop
                       else fun _ => .skip)) := by
  classical
  change ((route f (SM.tops (endPhase cmd f r))).map _).map _ = _
  rw [h]
  cases result with
  | none => rfl
  | some pair => cases pair; rfl

theorem dispatch_skip {f g : F} {r : Reg Ltr}
    (h : route f (SM.tops (endPhase cmd f r)) = some (g, false)) :
    Trace (SM.advance (rule cmd route)) (endPhase cmd f r) 1 (beginPhase cmd g r) :=
  Trace.single (branch cmd route _ h)

theorem dispatch_pop {f g : F} {r : Reg Ltr}
    (h : route f (SM.tops (endPhase cmd f r)) = some (g, true)) :
    Trace (SM.advance (rule cmd route)) (endPhase cmd f r) 1
      (beginPhase cmd g (Function.update r 0 (r 0).tail)) := by
  classical
  apply Trace.single
  rw [branch cmd route _ h]
  change some (SM.Config.mk _ _) = some (SM.Config.mk _ _)
  rw [Option.some.injEq, SM.Config.mk.injEq]
  refine ⟨rfl, funext fun i => ?_⟩
  cases i with
  | none => rfl
  | some j =>
    by_cases hj : j.val = 0
    · have hzero : j = ⟨0, by simp [Prog.used]⟩ := Subtype.ext hj
      subst j
      simp [output, SM.Action.perform, endPhase, wrap, Prog.machine]
    · have he : some j ≠ output cmd := fun e => hj (congrArg Subtype.val (Option.some.inj e))
      simp [Function.update_of_ne he, Function.update_of_ne hj, SM.Action.perform, endPhase,
        wrap, Prog.machine]

theorem halt_phase {f : F} {r : Reg Ltr}
    (h : route f (SM.tops (endPhase cmd f r)) = none) :
    SM.advance (rule cmd route) (endPhase cmd f r) = none :=
  branch cmd route _ h

open Schoolbook (raw)

/-- Consume a leading flag on a raw record, keeping the rest of register zero intact. -/
theorem dispatch_pop_raw {f g : F} (a : Ltr) (s : List Ltr)
    (h : route f (SM.tops (endPhase cmd f (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (a::s)))) = some (g, true)) :
    Trace (SM.advance (rule cmd route)) (endPhase cmd f (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (a::s))) 1
      (beginPhase cmd g (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw s)) := by
  have he : Function.update (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (a::s)) 0 ((_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (a::s)) 0).tail = _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw s := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw]
    · simp [_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw, hi]
  simpa only [he] using dispatch_pop cmd route h

theorem begin_origin (f : F) (s : List Ltr) :
    beginPhase cmd f (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw s) = SM.origin (start cmd f) (output cmd) (s.map Sum.inl) := by
  classical
  change SM.Config.mk _ _ = SM.Config.mk _ _
  rw [SM.Config.mk.injEq]
  refine ⟨rfl, funext fun i => ?_⟩
  cases i with
  | none => rfl
  | some j =>
    change ((_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw s) j.val).map Sum.inl = if some j = output cmd then _ else []
    by_cases h : j.val = 0
    · have eq : some j = output cmd := congrArg some (Subtype.ext h)
      simp [h, eq]
    · have ne : some j ≠ output cmd := fun e => h (congrArg Subtype.val (Option.some.inj e))
      simp [_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw, h, ne]

theorem begin_height (f : F) (r : Reg Ltr) (H : ℕ) (hr : ∀ i, (r i).length ≤ H)
    (i : Prog.Ix (area cmd)) : ((beginPhase cmd f r).stack i).length ≤ H := by
  cases i with
  | none => exact Nat.zero_le _
  | some j => simpa [beginPhase, wrap, Prog.machine] using hr j.val

theorem end_height (f : F) (r : Reg Ltr) (H : ℕ) (hr : ∀ i, (r i).length ≤ H)
    (i : Prog.Ix (area cmd)) : ((endPhase cmd f r).stack i).length ≤ H := begin_height cmd f r H hr i

end ChunkDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkControl
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical control flow of a bounded chunk attempt

The row test leaves a Boolean above the current record. The driver consumes
this letter and leaves the record in place. The digit command and the fixed
controller commands always return to an empty return stack.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkControl

open IntegerMultiplication IntegerMultiplication.Code Schoolbook
open ChunkDispatch

variable (cmd : Phase → Cmd)

variable {cmd}

theorem raw_height (s : List Ltr) {R : ℕ} (h : s.length ≤ R) : Height (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw s) R := by
  intro i
  by_cases hi : i = 0 <;> simp [_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw,hi,h]

theorem halt_output (r : Reg Ltr) : SM.advance (machine cmd) (endPhase cmd .emit r) = none :=
  halt_phase cmd (route cmd) rfl

end ChunkControl

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkCursors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform row and column cursors for fenced products -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkCursor

open IntegerMultiplication.Code

private theorem tail_tally (v : ℕ) : (tally v).tail = tally (v-1) := by
  cases v <;> simp [tally]

private theorem append_tally (m n : ℕ) : tally m ++ tally n = tally (m+n) := by
  rw [← recover_tally (tally m ++ tally n)]
  simp

theorem advance_column {r j : ℕ} (u i : ℕ) (hj : j+1 < r) :
    advance (atPair r u i j) = atPair r u i (j+1) := by
  have he : (tally (r-(j+1))).isEmpty = false := by
    cases h : r-(j+1) with
    | zero => omega
    | succ k => simp
  simp only [advance, atPair, tail_tally, he, Bool.cond_false, columnStep, append_tally, Nat.succ_mul,
    show r-j-1 = r-(j+1) by omega]

theorem advance_row {r j : ℕ} (u i : ℕ) (hj : j+1 = r) :
    advance (atPair r u i j) = atPair r u (i+1) 0 := by
  simp [advance, atPair, tail_tally, show r-j-1=0 by omega, show tally 0 = [] from rfl,
    rowStep, append_tally, Nat.succ_mul, show r-i-1=r-(i+1) by omega]

theorem advance_to_column (r u i j : ℕ) (hj : j < r) :
    advance^[j] (atPair r u i 0) = atPair r u i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), advance_column _ _ hj]

theorem advance_one_row {r : ℕ} (hr : 0 < r) (u i : ℕ) :
    advance^[r] (atPair r u i 0) = atPair r u (i+1) 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Function.iterate_succ_apply', advance_to_column _ _ _ _ (by omega), advance_row _ _ rfl]

/-- Slot `i*r+j` addresses exactly the pair `(i,j)` in row-major order. -/
theorem visit {r : ℕ} (hr : 0 < r) (u i j : ℕ) (hj : j < r) :
    advance^[i*r+j] (atPair r u 0 0) = atPair r u i j := by
  have rows (l : ℕ) : advance^[l*r] (atPair r u 0 0) = atPair r u l 0 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, advance_one_row hr]
  rw [Nat.add_comm, Function.iterate_add_apply, rows, advance_to_column _ _ _ _ hj]

/-- At most a linear amount of cursor data is live even when the number of
digit products is quadratic in the input length. -/
theorem size_atPair {r u i j n : ℕ} (hi : i ≤ r) (hj : j ≤ r) (hr : r ≤ n)
    (hu : u ≤ n) (hru : r*u ≤ 2*n) :
    size (atPair r u i j) ≤ 16*n+11 := by
  have h₁ := (Nat.mul_le_mul_right u hi).trans hru
  have h₂ := (Nat.mul_le_mul_right u hj).trans hru
  simp [atPair, size_tally]
  omega

end ChunkCursor

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkLoop
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Row-major multiplication using a common pair of unary cursors

The accumulator width stays fixed. Each loop body makes one call to a
short multiplier on MSF words extracted from the two little-endian operands.
The iterator below describes the data at successive call boundaries.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkLoop

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkCursor ChunkArithmetic

theorem length_step (shortMul : Operands → Word) (w : Operands) (s : State) :
    (step shortMul w s).2.length = s.2.length := accumulate_length ..

private theorem cursor_iterate (shortMul : Operands → Word) (w : Operands) (s : State) (t : ℕ) :
    ((step shortMul w)^[t] s).1 = advance^[t] s.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg advance ih

theorem length_iterate (shortMul : Operands → Word) (w : Operands) (s : State) (t : ℕ) :
    ((step shortMul w)^[t] s).2.length = s.2.length := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', length_step, ih]

theorem cursor_at_step (shortMul : Operands → Word) (w : Operands) {r : ℕ} (hr : 0 < r)
    (u t : ℕ) (a : Word) :
    ((step shortMul w)^[t] (atPair r u 0 0, a)).1 = atPair r u (t/r) (t%r) := by
  rw [cursor_iterate]
  simpa only [Nat.div_add_mod'] using visit hr u (t/r) (t%r) (Nat.mod_lt t hr)

theorem size_iterate (shortMul : Operands → Word) (w : Operands) {n r t : ℕ}
    (hr : 0 < r) (hrn : r ≤ n) (ht : t ≤ r*r) (a : Word) (ha : a.length ≤ 2*n) :
    Code.size ((step shortMul w)^[t] (atPair r (Uniform.chunkWidth n r) 0 0,a)) ≤ 20*n+13 := by
  let u := Uniform.chunkWidth n r
  have hq : t/r ≤ r := (Nat.div_le_div_right ht).trans (by simp [hr.ne'])
  have hm : t%r ≤ r := (Nat.mod_lt t hr).le
  have hu : u ≤ n :=
    (ceilDiv_le_iff_le_mul hr).2 (Nat.le_mul_of_pos_left n hr)
  have hru : r*u ≤ 2*n := by have := (Uniform.chunkWidth_bounds (n := n) hr).2; dsimp [u]; omega
  have hc := size_atPair hq hm hrn hu hru
  rw [size_prod, cursor_at_step shortMul w hr, size_word, length_iterate]
  dsimp only [u] at hc
  dsimp only
  omega

theorem value_step_at (shortMul : Operands → Word) (w : Operands) (r u i j : ℕ) (a : Word)
    (h : ExactAt shortMul u) :
    value (step shortMul w (atPair r u i j,a)).2 = (value a + term w u i j) % 2 ^ a.length := by
  let x := extract (tally (i*u),tally u,w.1)
  let y := extract (tally (j*u),tally u,w.2)
  have hx : x.length = u := (extract_length ..).trans (tally_length u)
  have hy : y.length = u := (extract_length ..).trans (tally_length u)
  have hvx := extract_chunkDigit (tally (i*u)) (tally u) w.1 i (by simp)
  have hvy := extract_chunkDigit (tally (j*u)) (tally u) w.2 j (by simp)
  change value (accumulate (tally (i*u) ++ tally (j*u),shortMul (x,y),a)) = _
  rw [accumulate_value, h x y hx hy]
  change bitValue x = _ at hvx
  change bitValue y = _ at hvy
  rw [hvx,hvy]
  simp only [term,tally_length,List.length_append, ← pow_mul]
  rw [Nat.mul_add u, Nat.mul_comm u i, Nat.mul_comm u j, Nat.mul_comm (2^_)]

/-- Every prefix is accumulated modulo the original word width. -/
theorem value_iterate (shortMul : Operands → Word) (w : Operands) {r : ℕ} (hr : 0 < r)
    (u t : ℕ) (a : Word) (h : ExactAt shortMul u) :
    value ((step shortMul w)^[t] (atPair r u 0 0,a)).2 =
      (value a + ∑ k ∈ Finset.range t, term w u (k/r) (k%r)) % 2 ^ a.length := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt (value_lt a)]
  | succ t ih =>
    let current := (step shortMul w)^[t] (atPair r u 0 0,a)
    have hc : current.1 = atPair r u (t/r) (t%r) := cursor_at_step shortMul w hr u t a
    have hl : current.2.length = a.length := length_iterate shortMul w _ t
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    change value (step shortMul w current).2 = _
    have hs : current = (atPair r u (t/r) (t%r),current.2) := Prod.ext hc rfl
    conv_lhs => rw [hs]
    rw [value_step_at _ _ _ _ _ _ _ h, hl]
    change value current.2 = _ at ih
    rw [ih,Nat.mod_add_mod, Nat.add_assoc]

private theorem sum_rows {r : ℕ} (hr : 0 < r) (f : ℕ → ℕ → ℕ) (i : ℕ) :
    ∑ k ∈ Finset.range (i*r), f (k/r) (k%r) =
      ∑ h ∈ Finset.range i, ∑ j ∈ Finset.range r, f h j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Nat.mul_comm i r, Nat.mul_add_div hr, Nat.div_eq_of_lt hj', Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj']

/-- `r²` sequential calls recover the exact unpadded product on the MSF interface. -/
theorem output_exact (shortMul : Operands → Word) (x y : Word) {n r : ℕ}
    (hx : x.length = n) (hy : y.length = n) (hr : 0 < r)
    (h : ExactAt shortMul (Uniform.chunkWidth n r)) :
    let u := Uniform.chunkWidth n r
    let z := ((step shortMul (x.reverse,y.reverse))^[r*r]
      (atPair r u 0 0, List.replicate (2*n) false)).2.reverse
    z.length = 2*n ∧ bitValue z = bitValue x * bitValue y := by
  dsimp only
  have bx : value x.reverse < 2 ^ n := by simpa [hx] using value_lt x.reverse
  have by' : value y.reverse < 2 ^ n := by simpa [hy] using value_lt y.reverse
  obtain ⟨hfull,hbound⟩ := Uniform.padded_product hr bx by'
  constructor
  · simp only [List.length_reverse, length_iterate, List.length_replicate]
  · rw [endianness, List.reverse_reverse, value_iterate _ _ hr _ _ _ h, sum_rows hr]
    simp only [zeroes, zero_add, List.length_replicate, term, hfull, Nat.mod_eq_of_lt hbound]
    rw [endianness, endianness y]

end ChunkLoop

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkTask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single costed program for variable dyadic splits -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkTask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkLoop

namespace Input

theorem positive (p : Input) : 0 < p.r := by dsimp [r] <;> positivity

theorem width_pos (p : Input) : 0 < p.u := by
  have hn : 0 < p.n := p.positive.trans_le p.fits
  have h : p.n ≤ p.r * p.u := (Uniform.chunkWidth_bounds p.positive).1
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at h
  omega

theorem width_le (p : Input) : p.u ≤ p.n := by
  apply (ceilDiv_le_iff_le_mul p.positive).2
  exact Nat.le_mul_of_pos_left _ p.positive

theorem bundle_size (p : Input) (m : Operands → Word) (t : ℕ) (ht : t ≤ p.count) :
    size (p.bundle m t) ≤ 24*p.n+17 := by
  have h : size (p.state m t) ≤ 20*p.n+13 :=
    size_iterate m p.operands p.positive p.fits ht _ (by simp)
  change size (p.operands, p.state m t) ≤ _
  rw [size_prod, size_prod p.operands, size_word, size_word]
  simp only [List.length_reverse, p.same, n] at *
  omega

theorem query_width (p : Input) (m : Operands → Word) (t : ℕ) :
    (query (p.bundle m t)).1.length = p.u ∧ (query (p.bundle m t)).2.length = p.u := by
  have hc : (p.state m t).1 = _ := cursor_at_step m p.operands p.positive p.u t _
  simp [query,hc,ChunkCursor.atPair,ChunkArithmetic.extract_length]

end Input

end ChunkTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkPhases
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed register programs for the fenced product controller

The cursor test, digit query, and returned digit product have explicit stack
layouts. The query or answer is staged on register one, leaving the working
record on register zero throughout the digit call.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkPhases

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkTask ChunkLoop
open Schoolbook (raw)

private theorem encoded_input_length (p : Input) : (input p).length ≤ 6*p.n+5 := by
  have hk : p.k ≤ p.n := (Nat.le_of_lt Nat.lt_two_pow_self).trans p.fits
  change (send (tally p.k,(p.x,p.y))).spell.length ≤ _
  rw [Tree.spell_length]
  change size (tally p.k,(p.x,p.y)) ≤ _
  simp [size_tally, size_word, p.same, Input.n] at *
  omega

theorem record_length (m : Operands → Word) (p : Input) (t : ℕ) (ht : t ≤ p.count) :
    (record m p t).length ≤ 24*p.n+17 := by
  simpa only [record, Tree.spell_length, Code.size] using p.bundle_size m t ht

theorem raw_height (s : List Ltr) (i : ℕ) : (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw s i).length ≤ s.length := by
  cases i <;> simp [Schoolbook.raw]

theorem input_length (p : Input) : (input p).length ≤ 32*(p.n+1) := by
  have := encoded_input_length p
  omega

end ChunkPhases

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkProduct
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Variable-split multiplication as a physical subroutine

The split exponent is an input of the program. The same program implements all
permitted shapes for a given digit multiplier, including ceiling division of
the operand width, preparation of each digit pair, shifted addition, and output
conversion.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkTask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkLoop

theorem answer_spec (m : Operands → Word)
    (correct : ∀ q : EqualWords, bitValue (m q.val) = bitValue q.val.1 * bitValue q.val.2)
    (p : Input) : (answer m p).length = 2*p.n ∧
      bitValue (answer m p) = bitValue p.x * bitValue p.y := by
  apply ChunkLoop.output_exact m _ _ rfl p.same p.positive
  intro x y hx hy
  exact correct ⟨(x,y),hx.trans hy.symm,hx.symm ▸ p.width_pos⟩

end ChunkTask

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

/-- No execution prefix extends beyond a halting execution. -/
theorem before_halt {X : Type} {f : X → Option X} {x y z : X} {k t : ℕ}
    (run : Trace f x t y) (halt : f y = none) (sub : Trace f x k z) : k ≤ t := by
  induction run generalizing k z with
  | nil =>
    cases sub with
    | nil => rfl
    | cons hs => simp [halt] at hs
  | @cons x u y n step _ ih =>
    cases sub with
    | nil => exact Nat.zero_le _
    | @cons _ v _ j hs rest =>
      obtain rfl : v = u := Option.some.inj (hs.symm.trans step)
      exact Nat.add_le_add_left (ih halt rest) 1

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
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkCompare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison clocks for a fixed split

A single eventual cutoff puts every short multiplication at or above the
candidate's threshold. For this split, the controller scans, the trial's
halt test and all digit multiplications satisfy its original logarithmic
exponent on the full length.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkControl

open Filter ChunkTask

theorem fixed_deadline (C k : ℕ) (T : ℕ → ℕ) (e A : ℝ) (he : 0 ≤ e) (hA : 0 ≤ A)
    (time : ∀ᶠ u : ℕ in atTop, (T u : ℝ) ≤ A*u*logScale u^e) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n : ℕ in atTop, ∀ p : Input, p.n = n → p.k = k →
      (((6*C+16)*((p.count+1)*(p.n+T p.u+1))+1 : ℕ) : ℝ) ≤ H*n*logScale n^e := by
  let r := 2^k
  let f := (6*C+16)*(r*r+1)
  refine ⟨(f:ℝ)*(A+2)+1,by positivity,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp time
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_ge_atTop (r*M)] with n hn hc
  intro p hp hk
  have hr : p.r = r := by simp only [Input.r,r,hk]
  have hc' : p.r*M ≤ p.n := by simpa only [hr,hp] using hc
  have hu := hM p.u (Uniform.cutoff_le_chunkWidth p.positive hc')
  have ulo : (0:ℝ) < p.u := by exact_mod_cast p.width_pos
  have ule : (p.u:ℝ) ≤ n := by exact_mod_cast hp ▸ p.width_le
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nl : 1 ≤ logScale n := by simp only [logScale] <;> linarith [Real.log_nonneg n1]
  have wn : 1 ≤ logScale n ^ e := Real.one_le_rpow nl he
  have ul : 0 ≤ logScale p.u := by
    have h1 : (1:ℝ) ≤ p.u := by exact_mod_cast p.width_pos
    simp only [logScale]
    linarith [Real.log_nonneg h1]
  have lelog : logScale p.u ≤ logScale n := by
    unfold logScale; exact add_le_add_right (Real.log_le_log ulo ule) _
  have wle : logScale p.u ^ e ≤ logScale n ^ e := Real.rpow_le_rpow ul lelog he
  let w := (n:ℝ)*logScale n^e
  have hnu : (n:ℝ) ≤ w := by dsimp [w] <;> nlinarith
  have w1 : 1 ≤ w := n1.trans hnu
  have htu : (T p.u : ℝ) ≤ A*w :=
    hu.trans (by dsimp [w]; rw [← mul_assoc]; gcongr)
  have count : p.count = r*r := by simp only [Input.count,hr]
  rw [hp,count]
  push_cast [f]
  change _ ≤ (((6:ℝ)*C+16)*((r:ℝ)*r+1)*(A+2)+1) * n * logScale n^e
  rw [mul_assoc _ (n:ℝ)]
  change _ ≤ (((6:ℝ)*C+16)*((r:ℝ)*r+1)*(A+2)+1)*w
  have x : (n:ℝ)+T p.u+1 ≤ (A+2)*w := by nlinarith
  calc
    _ = ((6:ℝ)*C+16)*((r:ℝ)*r+1)*(n+T p.u+1)+1 := by ring
    _ ≤ ((6:ℝ)*C+16)*((r:ℝ)*r+1)*((A+2)*w)+w := by gcongr
    _ = _ := by ring

end ChunkControl

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterInit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing the space fences

Two passes over the first input word place immutable boundary bits at the
two signed addresses `-n` and `n` on every initially blank work tape. The
input is read-only. All heads return to their initial positions. The five
control states and transition table are independent of the input length.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.FenceInit

open IntegerMultiplication TM

private theorem move_read {S : Type} (f : ℤ → S) (p : ℤ) (d : Move) :
    (tapeAt f p).apply (f p,d) = tapeAt f (p + d.shift) := by
  simp only [Tape.apply, tapeAt, Tape.mk.injEq, true_and]
  funext j
  split <;> rename_i h
  · congr 1
    omega
  · congr 1
    omega

private theorem write_stay {S : Type} (f : ℤ → S) (p : ℤ) (b : S) :
    (tapeAt f p).apply (b,.stay) = tapeAt (Function.update f p b) p := by
  simp only [Tape.apply, tapeAt, Move.shift, add_zero, Tape.mk.injEq, true_and]
  funext j
  by_cases h : j = 0
  · simp [h]
  · simp [h]

variable {A I : Type} [DecidableEq A] (sep blank : A)
  (input : ℤ → A) (work : ℤ → Cell A)
local notation "cfg" => layout (I := I) input work
local notation "tick" => advance (rule (I := I) sep blank)

private theorem slide (right forward : Bool) (p : ℤ) (q q' : Control)
    (h : rule (I := I) sep blank q (fun i => ((cfg right p q).tape i).view 0) =
      some (q',ops (fun i => ((cfg right p q).tape i).view 0)
        (direction forward) (direction (right == forward)) id)) :
    tick (cfg right p q) =
      some (cfg right (p + (direction forward).shift) q') := by
  change (rule (I := I) sep blank q _).map _ = _
  rw [h]
  simp only [Option.map_some]
  congr 2
  funext t
  cases t with
  | none =>
    simpa [layout, ops] using move_read (fun j => plain (input j)) p (direction forward)
  | some i =>
    cases right <;> cases forward <;>
      simp [layout, ops, signed, direction, move_read, Move.shift, add_comm]

private theorem scan_step (right : Bool) (p : ℤ) (hp : input p ≠ sep) :
    tick (cfg right p (.scan right)) = some (cfg right (p+1) (.scan right)) := by
  apply slide (forward := true)
  simp [rule, layout, hp, plain, direction]

private theorem scan_trace (right : Bool) (n : ℕ) (h : ∀ j : ℕ, j < n → input j ≠ sep) :
    Trace tick (cfg right 0 (.scan right)) n (cfg right n (.scan right)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    exact (ih (fun j hj => h j (by omega))).trans
      (.single (scan_step (I := I) sep blank input work right n (h n (by omega))))

private theorem mark_step (right : Bool) (n : ℕ) (hn : input n = sep) :
    tick (cfg right n (.scan right)) =
      some (layout input (marked work right n) right n (.rewind right)) := by
  simp only [advance, rule, layout, tapeAt_read, plain, hn, ↓reduceIte, Option.map_some]
  congr 2
  funext t
  cases t with
  | none => simpa [ops, Move.shift, plain] using move_read (fun j => plain (input j)) (n : ℤ) .stay
  | some i => simp [ops, marked, write_stay]

private theorem rewind_step (right : Bool) (p : ℤ) (hp : input p ≠ blank) :
    tick (cfg right p (.rewind right)) = some (cfg right (p-1) (.rewind right)) := by
  apply slide (forward := false)
  simp [rule, layout, hp, plain, direction]

private theorem rewind_trace (right : Bool) (n : ℕ) (h : ∀ j : ℕ, j ≤ n → input j ≠ blank) :
    Trace tick (cfg right n (.rewind right)) (n+1) (cfg right (-1) (.rewind right)) := by
  induction n with
  | zero =>
    simpa using Trace.single (rewind_step (I := I) sep blank input work right 0 (h 0 (by omega)))
  | succ n ih =>
    have hs := rewind_step (I := I) sep blank input work right (n+1) (h (n+1) (by omega))
    have ht := ih (fun j hj => h j (by omega))
    exact (show n + 1 + 1 = 1 + (n+1) by omega) ▸
      (by apply Trace.cons _ ht; simpa using hs)

private theorem restart_step (right : Bool) (hb : input (-1) = blank) :
    tick (cfg right (-1) (.rewind right)) =
      some (cfg false 0 (if right then .scan false else .done)) := by
  have hs := slide (I := I) sep blank input work right true (-1) (.rewind right)
    (if right then .scan false else .done) (by simp [rule, layout, hb, plain, direction])
  simpa [direction, Move.shift, layout, signed] using hs

private theorem sweep (right : Bool) (n : ℕ)
    (hs : ∀ j : ℕ, j < n → input j ≠ sep) (he : input n = sep)
    (hb : ∀ j : ℕ, j ≤ n → input j ≠ blank) (hl : input (-1) = blank) :
    Trace tick (cfg right 0 (.scan right)) (2*n+3)
      (layout input (marked work right n) false 0 (if right then .scan false else .done)) := by
  have t := (scan_trace (I := I) sep blank input work right n hs).trans
    ((Trace.single (mark_step (I := I) sep blank input work right n he)).trans
      ((rewind_trace (I := I) sep blank input (marked work right n) right n hb).trans
        (Trace.single (restart_step (I := I) sep blank input (marked work right n) right hl))))
  convert t using 1
  all_goals try with_reducible_and_instances rfl
  omega

/-- From unmarked, blank scratch tapes and an input with first delimiter at
`n`, the physical initializer takes exactly `4*n+6` transitions, leaves the
input unchanged and puts each head back at zero. This includes both sweeps
and their return trips. -/
theorem initialize_fences (n : ℕ)
    (hs : ∀ j : ℕ, j < n → input j ≠ sep) (he : input n = sep)
    (hb : ∀ j : ℕ, j ≤ n → input j ≠ blank) (hl : input (-1) = blank) :
    Trace tick (layout (I := I) input (fun _ => plain blank) true 0 (.scan true))
      (4*n+6) (layout input (fenced blank n) false 0 .done) := by
  have hM : marked (marked (fun _ => plain blank) true n) false n = fenced blank n := by
    funext j
    by_cases hr : j = (n : ℤ) <;> by_cases hl' : j = -(n : ℤ) <;>
      simp_all [fenced, marked, setEnd, plain, signed, Function.update_apply]
  have t := (sweep (I := I) sep blank input (fun _ => plain blank) true n hs he hb hl).trans
    (sweep (I := I) sep blank input (marked (fun _ => plain blank) true n) false n hs he hb hl)
  rw [hM] at t
  simp only [Bool.false_eq_true, ↓reduceIte] at t
  convert t using 1
  all_goals try with_reducible_and_instances rfl
  omega

omit [DecidableEq A] in
private theorem layout_loaded (blank : A) (s : List A) (w : ℤ → Cell A)
    (right : Bool) (q : Control) :
    layout (I := I) (Tape.loaded blank s).view w right 0 q =
      withInput blank s ⟨0,w⟩ q := by
  unfold layout withInput
  congr 1
  funext t
  cases t with
  | some i => simp [signed, tapeAt]
  | none =>
    simp only [tapeAt, Tape.loaded, zero_add, Tape.mk.injEq, true_and]
    funext j
    cases j <;> simp [List.getElem?_map, Option.getD_map]

omit [DecidableEq A] in
private theorem loaded_empty (blank : A) : Tape.loaded (plain blank) [] =
    ⟨0,fun _ => plain blank⟩ := by
  simp only [Tape.loaded, Tape.mk.injEq, true_and]
  funext j
  cases j <;> simp

/-- A list-level specification on the P192 loaded tape interface. The tail
following the delimiter can be any list. -/
theorem initialize_delimited (first tail : List A)
    (hs : sep ∉ first) (hb : blank ∉ first) (hsb : sep ≠ blank) :
    let s := first ++ sep :: tail
    Trace tick
      (withInput (I := I) blank s (Tape.loaded (plain blank) []) (.scan true)) (4*first.length+6)
      (withInput blank s ⟨0,fenced blank first.length⟩ .done) := by
  dsimp only
  let source := (Tape.loaded blank (first ++ sep :: tail)).view
  have hread (j : ℕ) (hj : j < first.length) : source j = first[j] := by
    simp [source, Tape.loaded, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  have he : source first.length = sep := by
    simp [source, Tape.loaded]
  have hnonblank (j : ℕ) (hj : j ≤ first.length) : source j ≠ blank := by
    rcases eq_or_lt_of_le hj with rfl | h
    · rwa [he]
    · exact fun e => hb ((hread j h).symm.trans e ▸ List.getElem_mem h)
  have h := initialize_fences (I := I) sep blank source first.length
    (fun j hj e => hs ((hread j hj).symm.trans e ▸ List.getElem_mem hj)) he hnonblank rfl
  unfold source at h
  simpa only [layout_loaded, loaded_empty] using h

end Uniform.FenceInit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkGuardInit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing a common radius while preserving the candidate input

The fence sweeps inspect only the external width tape. Every work tape keeps
its own data symbols, including a candidate operand stream already loaded at
the origin. On return the work tapes have exactly the representation expected
by the guarded transition rule.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkGuard

open IntegerMultiplication IntegerMultiplication.TM
open NearSquareRoot.Uniform

open _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit (ops)

variable {A J : Type}

private theorem keep_apply (a : ℤ → A) (T : Tape (Fence.Symbol A)) (v : Fence.Symbol A) (d : Move) :
    (keepData a T).apply ((a T.pos,v.2), d) = keepData a (T.apply (v,d)) := by
  unfold keepData Tape.apply
  congr 1
  funext j
  by_cases h : j + d.shift = 0
  · have eq : T.pos + d.shift + j = T.pos := by omega
    simp [h, eq]
  · have eq : T.pos + d.shift + j = T.pos + (j + d.shift) := by omega
    simp [h, eq]

private theorem same_ops (w : J → ℤ → A) (x : Config (Fence.Symbol A) FenceInit.Control (Option J))
    (pc : FenceInit.Control) (src dst : Move) (f : Fence.Symbol A → Fence.Symbol A)
    (hf : ∀ a v, f (a, v.2) = (a, (f v).2)) :
    (⟨pc, fun i => ((preserve w x).tape i).apply
      (ops (fun j => ((preserve w x).tape j).view 0) src dst f i)⟩ :
        Config (Fence.Symbol A) FenceInit.Control (Option J)) =
    preserve w ⟨pc, fun i => (x.tape i).apply (ops (fun j => (x.tape j).view 0) src dst f i)⟩ := by
  change Config.mk _ _ = Config.mk _ _
  congr 1
  funext j
  cases j with
  | none => rfl
  | some i =>
    change (keepData _ _).apply (f ((keepData _ _).view 0), dst) = keepData _ ((x.tape _).apply _)
    rw [show (keepData (w i) (x.tape (some i))).view 0 =
      (w i (x.tape (some i)).pos, ((x.tape (some i)).view 0).2) by simp [keepData], hf]
    exact keep_apply _ _ _ _

variable [DecidableEq A] (sep blank : A)

private theorem preserve_step (w : J → ℤ → A) {x y}
    (h : advance (FenceInit.rule sep blank) x = some y) :
    advance (FenceInit.rule sep blank) (preserve w x) = some (preserve w y) := by
  obtain ⟨q, T⟩ := x
  cases q with
  | done => simp [advance, FenceInit.rule] at h
  | scan right =>
    by_cases hs : ((T none).view 0).1 = sep
    · simp only [advance, FenceInit.rule, hs, ↓reduceIte, Option.map_some, Option.some.injEq] at h
      subst y
      change (if ((T none).view 0).1 = sep then some _ else some _).map _ = _
      rw [ite_eq_left hs]
      apply congrArg some
      apply same_ops
      intro a v
      cases right <;> simp [FenceInit.setEnd]
    · simp only [advance, FenceInit.rule, hs, ↓reduceIte, Option.map_some, Option.some.injEq] at h
      subst y
      change (if ((T none).view 0).1 = sep then some _ else some _).map _ = _
      rw [ite_eq_right hs]
      apply congrArg some
      exact same_ops _ _ _ _ _ id (fun _ _ => rfl)
  | rewind right =>
    by_cases hb : ((T none).view 0).1 = blank
    all_goals
      simp only [advance, FenceInit.rule, hb, ↓reduceIte, Option.map_some, Option.some.injEq] at h
      subst y
      change (if ((T none).view 0).1 = blank then some _ else some _).map _ = _
      simp only [hb, ↓reduceIte, Option.map_some, Option.some.injEq]
      exact same_ops _ _ _ _ _ id (fun _ _ => rfl)

private theorem preserve_trace (w : J → ℤ → A) {x y t}
    (run : Trace (advance (FenceInit.rule sep blank)) x t y) :
    Trace (advance (FenceInit.rule sep blank)) (preserve w x) t (preserve w y) := by
  induction run with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (preserve_step sep blank w hs) ih

omit [DecidableEq A] in
private theorem loaded_plain (l : List A) (j : ℤ) :
    (Tape.loaded (FenceInit.plain blank) (l.map FenceInit.plain)).view j =
      FenceInit.plain ((Tape.loaded blank l).view j) := by
  cases j <;> simp [Tape.loaded, List.getElem?_map, Option.getD_map]

/-- The sweep takes `4R+6` actual transitions even when each candidate tape
starts with different data and a marker is placed on a nonblank symbol. -/
theorem initialize_loaded (first tail : List A) (words : J → List A)
    (hs : sep ∉ first) (hb : blank ∉ first) (ne : sep ≠ blank) :
    let s := first ++ sep :: tail
    Trace (advance (FenceInit.rule sep blank)) (beforeInit blank s words)
      (4*first.length+6) (afterInit blank s words first.length) := by
  dsimp only
  let s := first ++ sep :: tail
  let w (i : J) := (Tape.loaded blank (words i)).view
  have run := preserve_trace sep blank w (FenceInit.initialize_delimited sep blank first tail hs hb ne)
  convert run using 1
  · change Config.mk _ _ = Config.mk _ _
    congr 1
    funext j
    cases j with
    | none => rfl
    | some i =>
      change Tape.mk _ _ = Tape.mk _ _
      congr 1
      funext z
      change (Tape.loaded (FenceInit.plain blank) ((words i).map FenceInit.plain)).view z =
        (w i (0+z), ((Tape.loaded (FenceInit.plain blank) []).view z).2)
      rw [loaded_plain]
      cases z with
      | ofNat n => simp [w, Tape.loaded, FenceInit.plain]
      | negSucc m => simp [w, Tape.loaded, FenceInit.plain]
  · change Config.mk _ _ = Config.mk _ _
    congr 1
    funext j
    cases j with
    | none => rfl
    | some i =>
      simp only [FenceInit.withInput, keepData, Fence.markedTape, w, Tape.loaded,
        zero_add, FenceInit.fenced, Fence.bits]


end ChunkGuard

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkWholeOutput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A clean output tape for the initialized chunk machine

An additional head follows the tentative output head and receives its data
writes with the fence marks cleared. Both heads start at the origin on blank
tapes. This is one extra simultaneous tape operation per physical transition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkWhole.Mirror

open IntegerMultiplication IntegerMultiplication.TM

variable {A Q I : Type}

theorem apply_tape (f : A → A) (T : Tape A) (a : A × Move) :
    (tape f T).apply (f a.1, a.2) = tape f (T.apply a) := by
  simp only [tape, Tape.apply, Tape.mk.injEq, true_and]
  funext i
  split <;> simp_all

theorem advance_pack (f : A → A) (out : I) (m : Rule A Q I) (x : Config A Q I) :
    advance (rule f out m) (pack f out x) = (advance m x).map (pack f out) := by
  cases e : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance, pack, rule, e]
  | some op =>
    rcases op with ⟨y,acts⟩
    simp only [advance, rule, pack, e, Option.map_some, Option.some.injEq, Config.mk.injEq, true_and]
    funext j
    cases j with
    | none => exact apply_tape _ _ _
    | some i => rfl

theorem run (f : A → A) (out : I) (m : Rule A Q I) {x y t} (h : Trace (advance m) x t y) :
    Trace (advance (rule f out m)) (pack f out x) t (pack f out y) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (by simp [advance_pack,h]) ih

theorem reflect (f : A → A) (out : I) (m : Rule A Q I) {x t z}
    (h : Trace (advance (rule f out m)) (pack f out x) t z) :
    ∃ y, Trace (advance m) x t y ∧ z = pack f out y := by
  generalize he : pack f out x = start at h
  induction h generalizing x with
  | nil y => exact ⟨x,.nil _,he.symm⟩
  | @cons a u v n step _ ih =>
    subst a
    rw [advance_pack] at step
    cases hx : advance m x with
    | none => simp [hx] at step
    | some w =>
      obtain ⟨y,rest,eq⟩ := ih (by simpa [hx] using step)
      exact ⟨y,.cons hx rest,eq⟩

variable {B : Type}

/-- Mapping the data onto the fresh tape preserves the blank background at
all offsets, including negative positions and after the final output symbol. -/
theorem whole (plain : B → Uniform.Fence.Symbol B) (blank : B) (word : List B)
    (T : Tape (Uniform.Fence.Symbol B)) (h : TM.whole blank word (ChunkGuard.data T)) :
    TM.whole (plain blank) (word.map plain) (tape (fun x => plain x.1) T) := by
  funext j
  have e := congrFun h j
  change (T.view (j-T.pos)).1 = (Tape.loaded blank word).absolute j at e
  change plain (T.view (j-T.pos)).1 = (Tape.loaded (plain blank) (word.map plain)).absolute j
  rw [e]
  simp only [Tape.absolute, Tape.loaded, sub_zero]
  cases j <;> simp [List.getElem?_map, Option.getD_map]

end ChunkWhole.Mirror

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterParallel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running independent scratch routines on all physical tapes

The finite state keeps one local control state per tape. Finished heads
remain still while the other heads finish. A common upper bound on the
individual running times therefore bounds the entire physical trace.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Parallel

open IntegerMultiplication TM

variable {A Q I : Type}

private theorem stationary (t : Tape A) : t.apply (t.view 0, Move.stay) = t := by
  cases t with
  | mk p v =>
    simp [Tape.apply, Move.shift]
    funext j
    split <;> simp_all

private theorem pad_eq (m : Rule A Q Unit) (c : Config A Q Unit) :
    padded m c = ⟨(action m c.pc ((c.tape ()).view 0)).1,
      fun _ => (c.tape ()).apply (action m c.pc ((c.tape ()).view 0)).2⟩ := by
  cases c with
  | mk q t =>
    have h : (fun i => (t i).view 0) = fun _ => (t ()).view 0 := by
      funext i
      cases i
      rfl
    unfold padded advance
    rw [h]
    cases hm : m q (fun _ => (t ()).view 0) with
    | none =>
      simp [action, hm, stationary]
    | some qo =>
      obtain ⟨q', ops⟩ := qo
      simp [action, hm]

theorem advance_pack [Fintype I] (m : I → Rule A Q Unit) (x : I → Config A Q Unit) :
    advance (rule m) (pack x) =
      if ∀ i, (advance (m i) (x i)).isNone then none
      else some (pack (fun i => padded (m i) (x i))) := by
  have h : ∀ i, (fun j => ((x i).tape j).view 0) = fun _ => ((x i).tape ()).view 0 := by
    intro i
    funext j
    cases j
    rfl
  simp only [advance, h, Option.isNone_map]
  simp only [rule, pack]
  split <;> rename_i hg
  · simp only [hg, show (∀ _ : I, True) ↔ True from iff_true_intro (fun _ => trivial), ite_true, if_true, Option.map_none]
  · simp only [hg, ite_false, if_false, Option.map_some, pad_eq]

private theorem drop (m : Rule A Q Unit) {c d : Config A Q Unit} {k n : ℕ}
    (run : Trace (advance m) c k d) (hn : k ≤ n+1) (stop : advance m d = none) :
    ∃ j ≤ n, Trace (advance m) (padded m c) j d := by
  cases run with
  | nil => exact ⟨0, Nat.zero_le _, by simp [padded, stop]; exact .nil _⟩
  | @cons _ u _ k ht tail => exact ⟨k, by omega, by simpa [padded, ht] using tail⟩

private theorem eq_if_zero {D : Type} {step : D → Option D} {c d : D} {k : ℕ}
    (h : Trace step c k d) (hk : k = 0) : c = d := by
  cases h with
  | nil => rfl
  | cons => omega

private theorem eq_if_halted {D : Type} (step : D → Option D) {c d : D} {k : ℕ}
    (run : Trace step c k d) (stop : step c = none) : c = d := by
  cases run with
  | nil => rfl
  | cons ht => simp [stop] at ht

/-- Unequal local run lengths are allowed. No absence test on distant cells
or local rewind distance is built into the joint control. -/
theorem trace [Fintype I] (m : I → Rule A Q Unit) (x y : I → Config A Q Unit) (n : ℕ)
    (runs : ∀ i, ∃ k ≤ n, Trace (advance (m i)) (x i) k (y i))
    (halts : ∀ i, advance (m i) (y i) = none) :
    ∃ t ≤ n, Trace (advance (rule m)) (pack x) t (pack y) ∧
      advance (rule m) (pack y) = none := by
  have hfinal : advance (rule m) (pack y) = none := by simp [advance_pack, halts]
  induction n generalizing x with
  | zero =>
    have eq : x = y := by
      funext i
      obtain ⟨k, hk, ht⟩ := runs i
      obtain rfl : k = 0 := by omega
      exact eq_if_zero ht rfl
    subst x
    exact ⟨0, by omega, .nil _, hfinal⟩
  | succ n ih =>
    by_cases hs : ∀ i, (advance (m i) (x i)).isNone
    · have eq : x = y := by
        funext i
        obtain ⟨k, _, ht⟩ := runs i
        exact eq_if_halted _ ht (by simpa using hs i)
      subst x
      exact ⟨0, by omega, .nil _, hfinal⟩
    · obtain ⟨t, ht, tail, halt⟩ := ih (fun i => padded (m i) (x i)) (fun i => by
        obtain ⟨k, hk, htr⟩ := runs i
        exact drop _ htr hk (halts i))
      exact ⟨1+t, by omega, .cons (by simp only [advance_pack, hs, ite_false, if_false]) tail, halt⟩

/-- Project any prefix of the physical simultaneous execution to a prefix of
each constituent trace. After a local halt a head only stutters. -/
theorem project_prefix [Fintype I] (m : I → Rule A Q Unit) (x : I → Config A Q Unit)
    {k : ℕ} {w : Config A (I → Q) I} (h : Trace (advance (rule m)) (pack x) k w) :
    ∃ y : I → Config A Q Unit, w = pack y ∧
      ∀ i, ∃ j ≤ k, Trace (advance (m i)) (x i) j (y i) := by
  generalize heq : pack x = init at h
  induction h generalizing x with
  | nil init => exact ⟨x, heq.symm, fun i => ⟨0, le_rfl, .nil _⟩⟩
  | @cons init u w n step _ ih =>
    subst init
    rw [advance_pack] at step
    split at step
    · cases step
    · have hc := Option.some.inj step
      obtain ⟨z, hzc, hz⟩ := ih _ hc
      refine ⟨z, hzc, fun i => ?_⟩
      obtain ⟨j, hj, tr⟩ := hz i
      cases hi : advance (m i) (x i) with
      | none => exact ⟨j, by omega, by simpa [padded, hi] using tr⟩
      | some v =>
        exact ⟨1+j, by omega, .cons hi (by simpa [padded, hi] using tr)⟩

end Uniform.Parallel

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
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOpen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interrupting the compiled chunk driver at a digit request

The fixed controller and its return stack run on their usual shared machine.
Entering the digit phase pauses the machine before its first instruction.
After a call, the same finite controller can start its collection phase on
the returned register assignment.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingOpen

open IntegerMultiplication IntegerMultiplication.Code Schoolbook
open ChunkControl (Driver Phase Height)
open ChunkDispatch (area beginPhase endPhase wrap)

variable (d : Driver)

theorem one_ne_output : one d ≠ ChunkDispatch.output (cmd d) := by
  intro h
  have := congrArg Subtype.val (Option.some.inj h)
  exact Nat.one_ne_zero this

theorem advance_of_ne (x : ChunkDispatch.Config (cmd d)) (hf : x.pc.1 ≠ .digit) :
    SM.advance (rule d) x = SM.advance (ChunkControl.machine (cmd d)) x := by
  simp [SM.advance, rule, hf]

/-- Interrupting at digit requests leaves every compiled instruction in any
other phase available with its original step count. -/
theorem lift_run {f : Phase} (hf : f ≠ .digit) {x y : ChunkDispatch.Base (cmd d)} {t : ℕ}
    (h : Trace (SM.advance (Prog.compile (area (cmd d)))) x t y) :
    Trace (SM.advance (rule d)) (wrap (cmd d) f x) t (wrap (cmd d) f y) := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih =>
    exact .cons ((advance_of_ne d _ hf).trans
      (ChunkDispatch.lift_one (cmd d) (ChunkControl.route (cmd d)) f step)) ih

theorem phase_run {f : Phase} {r s : Reg Ltr} {t : ℕ} (hf : f ≠ .digit)
    (run : Prog.Run [] (cmd d f) r t s) :
    Trace (SM.advance (rule d)) (beginPhase (cmd d) f r) t (endPhase (cmd d) f s) :=
  lift_run d hf (ChunkDispatch.compile_phase (cmd d) f run [])

theorem phase {f : Phase} {r s : Reg Ltr} {t R B H : ℕ} (hf : f ≠ .digit)
    (run : Prog.Run [] (cmd d f) r t s) (hr : Height r R) (ht : t ≤ B) (hh : R+B ≤ H) :
    Segment (rule d) (beginPhase (cmd d) f r) t (endPhase (cmd d) f s) H :=
  (Segment.of_cost (phase_run d hf run) (ChunkDispatch.begin_height (cmd d) f r R hr) ht).mono hh

private theorem single {x y : ChunkDispatch.Config (cmd d)} (hf : x.pc.1 ≠ .digit)
    (h : Trace (SM.advance (ChunkControl.machine (cmd d))) x 1 y) :
    Trace (SM.advance (rule d)) x 1 y := by
  generalize e : 1 = n at h
  cases h with
  | nil => omega
  | @cons _ u _ n hs tail =>
    have en : n = 0 := by omega
    subst n
    have eq := trace_endpoint_unique tail (.nil u)
    rw [eq]
    exact Trace.single ((advance_of_ne d _ hf).trans hs)

theorem skip {f g : Phase} {s : Reg Ltr} {R H : ℕ} (hf : f ≠ .digit)
    (branch : ChunkControl.route (cmd d) f (SM.tops (endPhase (cmd d) f s)) = some (g,false))
    (hr : Height s R) (hh : R+1 ≤ H) :
    Segment (rule d) (endPhase (cmd d) f s) 1 (beginPhase (cmd d) g s) H :=
  (Segment.of_cost
    (single d hf (ChunkDispatch.dispatch_skip (cmd d) (ChunkControl.route (cmd d)) branch))
    (ChunkDispatch.end_height (cmd d) f s R hr) le_rfl).mono hh

theorem test (s : List Ltr) (flag : Bool) {H : ℕ} (hh : s.length+2 ≤ H) :
    Segment (rule d) (endPhase (cmd d) .test (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (.bit flag::s))) 1
      (beginPhase (cmd d) (if flag then .emit else .prepare) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw s)) H := by
  have branch : ChunkControl.route (cmd d) .test
      (SM.tops (endPhase (cmd d) .test (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (.bit flag::s)))) =
      some (if flag then .emit else .prepare, true) := by
    rw [ChunkControl.route, ChunkDispatch.tops_output]
    rfl
  have step := ChunkDispatch.dispatch_pop_raw (cmd d) (ChunkControl.route (cmd d))
    (.bit flag) s branch
  exact (Segment.of_cost (single d (show Phase.test ≠ .digit by decide) step)
    (ChunkDispatch.end_height (cmd d) _ _ (s.length+1) (ChunkControl.raw_height _ le_rfl))
    le_rfl).mono hh

theorem halt (r : Reg Ltr) : SM.advance (rule d) (endPhase (cmd d) .emit r) = none :=
  (advance_of_ne d _ (show Phase.emit ≠ .digit by decide)).trans (ChunkControl.halt_output r)

end StagingOpen

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPhases
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Raw digit-call interface for the fenced multiplier

The controller places delimiter-separated MSF digits on register one. A
returned MSF bit stream is encoded there before the accumulation phase. The
fixed conversions charge every bit and preserve the record on register zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingPhases

open IntegerMultiplication IntegerMultiplication.Code
open Schoolbook (raw)

open _root_.OAI.Computability.IntegerMultiplication.Interface (Does.br)
open _root_.OAI.Computability.IntegerMultiplication.Interface (Does.push)
open _root_.OAI.Computability.IntegerMultiplication.Interface (Does.pop)


open IntegerMultiplication.Bits ChunkTask ChunkLoop
open ChunkPhases (input record digitQuery digitReply output Runs Bundle)

open _root_.OAI.Computability.IntegerMultiplication.Interface (codeY)
open _root_.OAI.Computability.IntegerMultiplication.Interface (inList_cost)
open _root_.OAI.Computability.IntegerMultiplication.Interface (Ybase)

theorem slot_height (b : Bundle) (s : List Ltr) (i : ℕ) :
    (slot b s i).length ≤ max (size b) s.length := by
  by_cases h : i = 1
  · simp [slot,h]
  · rw [slot,Function.update_of_ne h]
    exact (ChunkPhases.raw_height _ _).trans ((Tree.spell_length _).le.trans (le_max_left _ _))

theorem request_height (m : Operands → Word) (p : Input) (i : ℕ) (hi : i ≤ p.count) (j : ℕ) :
    (slot (p.bundle m i) (request (digitQuery m p i)) j).length ≤ 32*(p.n+1) := by
  apply (slot_height ..).trans (max_le _ _)
  · have := p.bundle_size m i hi
    omega
  · have hq := p.query_width m i
    have := p.width_le
    simp only [request, digitQuery, List.length_append, List.length_map, List.length_cons,
      hq.1, hq.2]
    omega

theorem result_height (m : Operands → Word) (p : Input) (i : ℕ) (hi : i ≤ p.count)
    (w : (digitReply m p i).length = 2*p.u) (j : ℕ) :
    (slot (p.bundle m i) ((digitReply m p i).map Ltr.bit) j).length ≤ 32*(p.n+1) := by
  apply (slot_height ..).trans (max_le _ _)
  · have := p.bundle_size m i hi
    omega
  · rw [List.length_map,w]
    have := p.width_le
    omega

end StagingPhases

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingBlocks
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Controller runs between physical digit calls

The controller yields on the digit phase with the raw request in register one.
Once the callee has replaced it with a raw answer, the collect phase resumes
with the same parked record. The bounds below include the dispatch steps.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingBlocks

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkTask ChunkLoop ChunkDispatch
open ChunkPhases (input record digitQuery digitReply)
open Schoolbook (raw Segment)
open StagingPhases (Calls slot request)

variable {C : ℕ} {m : Operands → Word} {p : Input} {result : List Ltr}

private theorem record_bound (m : Operands → Word) (p : Input) (t : ℕ) (ht : t ≤ p.count) :
    (record m p t).length ≤ 32*(p.n+1) := by
  have := ChunkPhases.record_length m p t ht
  omega

private theorem phase (d : ChunkControl.Driver) {f : ChunkControl.Phase} {r s : Reg Ltr}
    (hf : f ≠ .digit) (run : ChunkPhases.Runs (StagingOpen.cmd d f) (C*(p.n+1)) r s)
    (hr : ChunkControl.Height r (32*(p.n+1))) :
    Block d (beginPhase (StagingOpen.cmd d) f r) (endPhase (StagingOpen.cmd d) f s)
      (C*(p.n+1)) ((C+34)*(p.n+1)) := by
  obtain ⟨t,ht,run⟩ := run
  exact ⟨t,ht,StagingOpen.phase d hf run hr ht (by rw [Nat.add_mul]; omega)⟩

private theorem next (d : ChunkControl.Driver) {f g : ChunkControl.Phase} {s : Reg Ltr}
    (hf : f ≠ .digit)
    (branch : ChunkControl.route (StagingOpen.cmd d) f (SM.tops (endPhase (StagingOpen.cmd d) f s))
      = some (g,false))
    (hr : ChunkControl.Height s (32*(p.n+1))) :
    Segment (StagingOpen.rule d) (endPhase (StagingOpen.cmd d) f s) 1
      (beginPhase (StagingOpen.cmd d) g s) ((C+34)*(p.n+1)) :=
  StagingOpen.skip d hf branch hr (by rw [Nat.add_mul]; omega)

variable (d : ChunkControl.Driver) (ctl : Calls d.load d.test d.prepare d.collect d.emit C m p result)
include ctl

/-- Load the encoded external input and enter the first cursor test. -/
theorem launch :
    Block d (beginPhase (StagingOpen.cmd d) .load (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (input p)))
      (beginPhase (StagingOpen.cmd d) .test (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p 0))) (C*(p.n+1)+1)
      ((C+34)*(p.n+1)) := by
  obtain ⟨t,ht,run⟩ := phase d (f := .load) (by decide) ctl.load_run
    (ChunkControl.raw_height _ (ChunkPhases.input_length p))
  have handoff := next (C := C) d (f := .load) (g := .test) (by decide) rfl
    (ChunkControl.raw_height _ (record_bound m p 0 (Nat.zero_le _)))
  exact ⟨t+1,by omega,run.trans handoff⟩

/-- A nonterminal cursor test places the raw request in register one and
yields to the external digit routine. -/
theorem offer (t : ℕ) (ht : t < p.count) :
    Block d (beginPhase (StagingOpen.cmd d) .test (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p t)))
      (beginPhase (StagingOpen.cmd d) .digit (slot (p.bundle m t) (request (digitQuery m p t))))
      (2*(C*(p.n+1))+2) ((C+34)*(p.n+1)) := by
  have testRun := ctl.test_run t ht.le
  rw [decide_eq_false ht.ne] at testRun
  have size := record_bound m p t ht.le
  have height := ChunkControl.raw_height _ size
  obtain ⟨x,hx,test⟩ := phase d (f := .test) (by decide) testRun height
  have branch := StagingOpen.test d (record m p t) false
    (H := (C+34)*(p.n+1)) (by rw [Nat.add_mul]; omega)
  obtain ⟨y,hy,prep⟩ := phase d (f := .prepare) (by decide) (ctl.prepare_run t ht) height
  have handoff := next (C := C) d (f := .prepare) (g := .digit) (by decide) rfl
    (StagingPhases.request_height m p t ht.le)
  exact ⟨_,by omega,((test.trans branch).trans prep).trans handoff⟩

/-- Parse the returned raw bits, add the digit product, and enter the next
cursor test. -/
theorem recover (t : ℕ) (ht : t < p.count) (width : (digitReply m p t).length = 2*p.u) :
    Block d (beginPhase (StagingOpen.cmd d) .collect
        (slot (p.bundle m t) ((digitReply m p t).map Ltr.bit)))
      (beginPhase (StagingOpen.cmd d) .test (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p (t+1)))) (C*(p.n+1)+1)
      ((C+34)*(p.n+1)) := by
  obtain ⟨x,hx,run⟩ := phase d (f := .collect) (by decide) (ctl.collect_run t ht width)
    (StagingPhases.result_height m p t ht.le width)
  have handoff := next (C := C) d (f := .collect) (g := .test) (by decide) rfl
    (ChunkControl.raw_height _ (record_bound m p (t+1) ht))
  exact ⟨x+1,by omega,run.trans handoff⟩

/-- The exhausted cursor dispatches to the final output command and reaches
its halt configuration. -/
theorem complete :
    Block d (beginPhase (StagingOpen.cmd d) .test (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p p.count)))
      (endPhase (StagingOpen.cmd d) .emit (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw result)) (2*(C*(p.n+1))+1)
      ((C+34)*(p.n+1)) := by
  have testRun := ctl.test_run p.count le_rfl
  rw [decide_eq_true rfl] at testRun
  have size := record_bound m p p.count le_rfl
  have height := ChunkControl.raw_height _ size
  obtain ⟨x,hx,test⟩ := phase d (f := .test) (by decide) testRun height
  have branch := StagingOpen.test d (record m p p.count) true
    (H := (C+34)*(p.n+1)) (by rw [Nat.add_mul]; omega)
  obtain ⟨y,hy,emit⟩ := phase d (f := .emit) (by decide) ctl.emit_run height
  exact ⟨_,by omega,(test.trans branch).trans emit⟩

end StagingBlocks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingReset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reusing the digit-call tapes

Each head seeks its left fence, clears every cell through the right fence,
and returns to the marked origin. The immutable marks survive the sweep, so
the next digit pair starts on the same empty fenced bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingReset

open IntegerMultiplication TM Uniform

variable {B I : Type}

private theorem step (M : Marks B) {R : ℕ} {q q' : Reset.Phase} {p : ℤ}
    {f : ℤ → B} {v : B} {d : Move} (hp : -(R : ℤ) ≤ p ∧ p ≤ R)
    (h : headRule M q (fun _ => f p) = some (q', fun _ => (v,d))) :
    checked M R (cfg q p f) = some (cfg q' (p+d.shift) (Function.update f p v)) := by
  simp only [checked, cfg, Reset.atHead, hp, and_self, ite_true, if_true, advance, add_zero]
  rw [h]
  change some (Config.mk _ (fun _ => (Reset.atHead p f).apply (v,d))) = _
  rw [Reset.atHead_apply]
  rfl

private theorem backward {X : Type} {s : X → Option X} (x : ℕ → X) (n : ℕ)
    (next : ∀ k < n, s (x (k+1)) = some (x k)) : Trace s (x n) n (x 0) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    simpa [Nat.add_comm] using Trace.cons (next n (by omega)) (ih (fun k hk => next k (by omega)))

private theorem forward {X : Type} {s : X → Option X} (x : ℕ → X) (n : ℕ)
    (next : ∀ k < n, s (x k) = some (x (k+1))) : Trace s (x 0) n (x n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    exact (ih (fun k hk => next k (by omega))).trans (.single (next n (by omega)))

private theorem checked_sound (M : Marks B) {R : ℕ} {x y : Config B Reset.Phase Unit} {n}
    (h : Trace (checked M R) x n y) : Trace (advance (headRule M)) x n y := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih =>
    unfold checked at hs
    split at hs
    · exact .cons hs ih
    · cases hs

private theorem checked_prefix (M : Marks B) {R : ℕ} {x y : Config B Reset.Phase Unit} {n}
    (h : Trace (checked M R) x n y) (halt : advance (headRule M) y = none)
    (endpos : -(R : ℤ) ≤ (y.tape ()).pos ∧ (y.tape ()).pos ≤ R)
    {k z} (cut : Trace (advance (headRule M)) x k z) :
    -(R : ℤ) ≤ (z.tape ()).pos ∧ (z.tape ()).pos ≤ R := by
  induction h generalizing k with
  | nil =>
    cases cut with
    | nil => exact endpos
    | cons hs => rw [halt] at hs; cases hs
  | cons hs _ ih =>
    unfold checked at hs
    split at hs
    · rename_i inside
      cases cut with
      | nil => exact inside
      | cons ht tail => rw [hs] at ht; cases ht; exact ih halt endpos tail
    · cases hs

/-- A sweep from any starting head position in the fence, with the target
given at every absolute address, including permanently untouched exterior cells. -/
private theorem head_reset (M : Marks B) (R : ℕ) (p : ℤ) (f fresh : ℤ → B)
    (hp : -(R : ℤ) ≤ p ∧ p ≤ R)
    (hl : ∀ z, M.left (f z) = decide (z = -(R : ℤ)))
    (hr : ∀ z, M.right (f z) = decide (z = (R : ℤ)))
    (ho : ∀ z, M.origin (fresh z) = decide (z = 0))
    (hc : ∀ z, M.clear (f z) = fresh z)
    (outside : ∀ z, z < -(R : ℤ) ∨ (R : ℤ) < z → f z = fresh z) :
    ∃ n ≤ 5*R+3, Trace (advance (headRule M)) (cfg .seekLeft p f) n (cfg .done 0 fresh) ∧
      ∀ {k c}, Trace (advance (headRule M)) (cfg .seekLeft p f) k c →
        -(R : ℤ) ≤ (c.tape ()).pos ∧ (c.tape ()).pos ≤ R := by
  let l := -(R : ℤ)
  let a (k : ℕ) := l + k
  let stage (k : ℕ) (z : ℤ) := if l ≤ z ∧ z < a k then fresh z else f z
  have here (k : ℕ) : stage k (a k) = f (a k) := by simp [stage]
  have write (k : ℕ) : Function.update (stage k) (a k) (fresh (a k)) = stage (k+1) := by
    funext z
    by_cases e : z = a k
    · subst z
      simp [stage,a]
    · rw [Function.update_of_ne e]
      simp only [stage]
      dsimp [a] at *
      split_ifs <;> first | rfl | omega
  let d := (p-l).toNat
  have hd : a d = p := by dsimp [a,d,l]; omega
  have h₁ := backward (s := checked M R) (fun k => cfg .seekLeft (a k) f) d (by
    intro k hk
    have hn : a (k+1) ≠ l := by dsimp [a]; omega
    have st := step M (q := .seekLeft) (q' := .seekLeft) (d := .left) (p := a (k+1))
      (f := f) (v := f (a (k+1))) (R := R) (by dsimp [a,d,l] at *; omega)
      (by simp [headRule,hl,← show l = -(R:ℤ) from rfl,hn])
    rw [show a (k+1) + Move.left.shift = a k by dsimp [a,Move.shift]; omega] at st
    simpa using st)
  have t₁ := step M (q := .seekLeft) (q' := .erase) (d := .stay) (p := l) (R := R)
    (f := f) (v := f l) (by dsimp [l]; omega) (by simp [headRule,hl,l])
  have h₂ := forward (s := checked M R) (fun k => cfg .erase (a k) (stage k)) (2*R) (by
    intro k hk
    have hn : a k ≠ R := by dsimp [a,l]; omega
    have st := step M (q := .erase) (q' := .erase) (d := .right) (p := a k)
      (f := stage k) (v := fresh (a k)) (R := R) (by dsimp [a,l]; omega)
      (by simp [headRule,here,hr,hn,hc])
    simpa [write,a,Move.shift,add_assoc] using st)
  have ha : a (2*R) = R := by dsimp [a,l]; omega
  have hg : stage (2*R+1) = fresh := by
    funext z
    simp only [stage]
    split
    · rfl
    · apply outside
      dsimp [a,l] at *
      omega
  have t₂ := step M (q := .erase) (q' := .rewind) (d := .stay) (p := a (2*R))
    (f := stage (2*R)) (v := fresh (a (2*R))) (R := R) (by rw [ha]; omega)
    (by simp only [headRule, here, hr, hc]; simp [ha])
  have h₃ := backward (s := checked M R) (fun k => cfg .rewind k fresh) R (by
    intro k hk
    have st := step M (q := .rewind) (q' := .rewind) (d := .left) (p := ((k+1:ℕ):ℤ))
      (f := fresh) (v := fresh (k+1:ℕ)) (R := R) (by omega)
      (by simp [headRule,ho]; omega)
    rw [show ((k+1:ℕ):ℤ) + Move.left.shift = k by simp [Move.shift]] at st
    simpa using st)
  have t₃ := step M (q := .rewind) (q' := .done) (d := .stay) (p := 0) (R := R)
    (f := fresh) (v := fresh 0) (by omega) (by simp [headRule,ho])
  have hzero : stage 0 = f := by
    funext z
    simp [stage,a,show ¬(l ≤ z ∧ z < l) by omega]
  rw [hd, show a 0 = l by simp [a]] at h₁
  simp only [Move.shift, add_zero, Function.update_eq_self] at t₁ t₃
  rw [write, hg, ha] at t₂
  simp only [Move.shift, add_zero] at t₂
  rw [ha] at h₂
  rw [hzero, show a 0 = l by simp [a]] at h₂
  have run := ((((h₁.trans (.single t₁)).trans h₂).trans (.single t₂)).trans h₃).trans (.single t₃)
  exact ⟨_, by dsimp [d,l]; omega, checked_sound M run,
    fun h => checked_prefix M run rfl (by change -(R:ℤ) ≤ 0 ∧ 0 ≤ (R:ℤ); omega) h⟩

private theorem atHead_absolute (T : Tape B) : Reset.atHead T.pos T.absolute = T := by
  cases T
  simp [Reset.atHead, Tape.absolute]

/-- The endpoint fixes the whole contents of every tape and places every
head at the origin. All prefixes of the simultaneous reset fit in the fence.
The same rule serves every radius and every digit call. -/
theorem reset [Fintype I] (M : Marks B) (R : ℕ) (T : I → Tape B) (fresh : I → ℤ → B)
    (hp : ∀ i, -(R : ℤ) ≤ (T i).pos ∧ (T i).pos ≤ R)
    (hl : ∀ i z, M.left ((T i).absolute z) = decide (z = -(R : ℤ)))
    (hr : ∀ i z, M.right ((T i).absolute z) = decide (z = (R : ℤ)))
    (ho : ∀ i z, M.origin (fresh i z) = decide (z = 0))
    (hc : ∀ i z, M.clear ((T i).absolute z) = fresh i z)
    (outside : ∀ i z, z < -(R : ℤ) ∨ (R : ℤ) < z → (T i).absolute z = fresh i z) :
    ∃ n ≤ 5*R+3, Trace (advance (rule M)) (entry T) n (done fresh) ∧
      advance (rule M) (done fresh) = none ∧
      ∀ {k c}, Trace (advance (rule M)) (entry T) k c →
        ∀ i, -(R : ℤ) ≤ (c.tape i).pos ∧ (c.tape i).pos ≤ R := by
  let x i := cfg .seekLeft (T i).pos (T i).absolute
  let y i := cfg .done 0 (fresh i)
  have each i := head_reset M R (T i).pos (T i).absolute (fresh i) (hp i) (hl i) (hr i)
    (ho i) (hc i) (outside i)
  have start : entry T = Parallel.pack x := by
    simp [entry, Parallel.pack, x, cfg, atHead_absolute]
  change ∃ n ≤ _, Trace _ _ n (Parallel.pack y) ∧ _ ∧ _
  rw [start]
  obtain ⟨n, hn, run, halt⟩ := Parallel.trace (fun _ => headRule M) x y (5*R+3) (fun i => by
    obtain ⟨t, ht, h, _⟩ := each i
    exact ⟨t, ht, h⟩) (fun _ => rfl)
  refine ⟨n,hn,run,halt,fun cut i => ?_⟩
  obtain ⟨z,rfl,hz⟩ := Parallel.project_prefix (fun _ => headRule M) x cut
  obtain ⟨_,_,_,fits⟩ := each i
  obtain ⟨_,_,localRun⟩ := hz i
  exact fits localRun

variable {A Q : Type}

/-- Clearing a guarded bank leaves the two boundary bits and the origin bit
at their original absolute addresses and erases all payload, on every tape. -/
theorem reset_marked [Fintype I] (blank : A) (R : ℕ) (T : I → Tape A)
    (hp : ∀ i, -(R : ℤ) ≤ (T i).pos ∧ (T i).pos ≤ R)
    (outside : ∀ i z, z < -(R : ℤ) ∨ (R : ℤ) < z → (T i).absolute z = blank) :
    let bank := fun i => markedTape R (T i)
    let fresh := fun (_ : I) z => symbol R z blank
    ∃ n ≤ 5*R+3, Trace (advance (rule (marks blank))) (entry bank) n (done fresh) ∧
      advance (rule (marks blank)) (done fresh) = none ∧
      ∀ {k c}, Trace (advance (rule (marks blank))) (entry bank) k c →
        ∀ i, -(R : ℤ) ≤ (c.tape i).pos ∧ (c.tape i).pos ≤ R := by
  apply reset (marks blank) R _ _ hp
  · simp [marks,symbol,Fence.bits]
  · simp [marks,symbol,Fence.bits]
  · simp [marks,symbol]
  · simp [marks,symbol]
  · intro i z hz
    simp [outside i z hz]

/-- During a confined call and during output harvesting, all exterior cells
keep the values they had when the bank was loaded. -/
theorem outside_eq_of_confined (m : Rule B Q I) (R : ℕ) {x y t}
    (run : Trace (advance m) x t y)
    (fits : ∀ {k c}, k ≤ t → Trace (advance m) x k c →
      ∀ i, -(R : ℤ) ≤ (c.tape i).pos ∧ (c.tape i).pos ≤ R)
    (i : I) (z : ℤ) (hz : z < -(R : ℤ) ∨ (R : ℤ) < z) :
    (y.tape i).absolute z = (x.tape i).absolute z := by
  induction run with
  | nil => rfl
  | @cons x u y t hs _ ih =>
    rw [ih (fun hk cut => fits (by omega) (.cons hs cut))]
    have hx := fits (Nat.zero_le _) (.nil x) i
    cases h : m x.pc (fun j => (x.tape j).view 0) with
    | none => simp [advance, h] at hs
    | some qr =>
      obtain ⟨q,ops⟩ := qr
      simp only [advance,h,Option.map_some,Option.some.injEq] at hs
      subst u
      simp [Tape.absolute_apply,show z ≠ (x.tape i).pos by omega]

end StagingReset

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPorts
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wiring public digit ports to one controller register

The raw public output tape is the physical controller register that supplied
the query. The public input and the core's private tapes occupy a disjoint
bank. All other controller tapes, including the return stack, stay parked.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingPorts

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline

variable {X J I : Type}

theorem frame_tape {A : Type} (rd : X → A) (wr : A → X) (h : ∀ a, rd (wr a) = a)
    (R : ℕ) (offset : I → ℤ) (j : I) (t : Tape A) :
    StagingBank.tape (frame rd wr h R offset) j t =
      StagingReset.markedTape R (imageTape wr (offset j) t) := rfl

/-- The representation of the digit output lies on the caller's single
selected register. No other register is transformed by the boundary codec. -/
theorem placed [DecidableEq J] (one : J) (e : Encoding X) (R : ℕ) (o : ℤ)
    (shelf : J → Tape X) (base : Option I → Tape X) (t : Index I → Tape Public.Letter) :
    (publicRoute one).put (fun j => StagingReset.markedTape R (ports e o t j))
        (marked R shelf base) =
      marked R (Function.update shelf one (imageTape e.embed o (t (.inl true)))) (active e t) := by
  funext j
  rcases j with j|(_|j)
  · by_cases eq : j=one
    · subst j; simp [Route.put,publicRoute,marked,split,ports,headOffset]
    · simp [Route.put,publicRoute,marked,split,eq]
  · rfl
  · rfl

theorem image_loaded {A : Type} (wr : A → X) (blank : A) (s : List A) (o : ℤ) :
    imageTape wr o (Tape.loaded blank s) = ⟨o,(Tape.loaded (wr blank) (s.map wr)).view⟩ := by
  change Tape.mk _ _ = Tape.mk _ _
  rw [Tape.mk.injEq]
  refine ⟨Int.add_zero _,funext fun k => ?_⟩
  cases k <;> simp [Tape.loaded,List.getElem?_map,Option.getD_map]

end StagingPorts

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

private theorem endpoint (one : J) (e : Encoding X) (R : ℕ) (o : ℤ)
    (shelf : J → Tape X) (base : Option I → Tape X) (y : Config Public.Letter Q (Index I)) :
    StagingBank.parked (publicRoute one) (frame e.read e.embed e.decode R (headOffset o))
        (marked R shelf base) y =
      ⟨y.pc, marked R (Function.update shelf one (imageTape e.embed o (y.tape (.inl true))))
        (active e y.tape)⟩ := by
  change Config.mk _ _ = Config.mk _ _
  rw [Config.mk.injEq]
  exact ⟨rfl,placed one e R o shelf base y.tape⟩

theorem initial_heads (x y : Word) (i : Index I) : ((publicLoad x y) i).pos = 0 := by
  rcases i with b|j
  · cases b <;> rfl
  · rfl

/-- The translated physical trace is also available when a digit exceeds its allotted space. -/
theorem raw (one : J) (e : Encoding X) (m : Rule Public.Letter Q (Index I)) (start : Q)
    (R : ℕ) (o : ℤ) (shelf : J → Tape X) (x y ans : Word) {t : ℕ} {z}
    (hist : Trace (advance m) ⟨start,publicLoad x y⟩ t z) (halt : advance m z = none)
    (result : z.tape (.inl true) = Tape.loaded none (ans.map Public.bit)) :
    let initial := marked R (Function.update shelf one (imageTape e.embed o (Tape.loaded none [])))
      (active e (publicLoad x y))
    let final := marked R (Function.update shelf one (imageTape e.embed o (Tape.loaded none (ans.map Public.bit))))
      (active e z.tape)
    Trace (advance (rule one e m)) ⟨start,initial⟩ t ⟨z.pc,final⟩ ∧
      advance (rule one e m) ⟨z.pc,final⟩ = none := by
  let init : Config Public.Letter Q (Index I) := ⟨start,publicLoad x y⟩
  let fr := frame e.read e.embed e.decode R (headOffset (I:=I) o)
  let base : Option I → Tape X := fun _ => Tape.loaded (e.embed none) []
  let parked := marked R shelf base
  have tr := StagingBank.run (publicRoute one) _ fr parked m hist
  have stop := StagingBank.halt (publicRoute one) _ fr parked m halt
  have out := endpoint one e R o shelf base z
  rw [result] at out
  have enter := endpoint one e R o shelf base init
  change _ = Config.mk start (marked R (Function.update shelf one
    (imageTape e.embed o (Tape.loaded none []))) (active e (publicLoad x y))) at enter
  dsimp only
  change Trace _ _ _ _ ∧ _
  rw [← out,← enter]
  exact ⟨tr,stop⟩

/-- Both the physical tape transition count and the digit's public output
are transported exactly, with only the local digit space charged to its
translated heads. -/
theorem run (one : J) (e : Encoding X) (m : Rule Public.Letter Q (Index I)) (start : Q)
    (R S : ℕ) (o : ℤ) (shelf : J → Tape X) (x y ans : Word) {t : ℕ} {z}
    (hist : Trace (advance m) ⟨start,publicLoad x y⟩ t z) (halt : advance m z = none)
    (result : z.tape (.inl true) = Tape.loaded none (ans.map Public.bit))
    (space : VisitsAtMost m ⟨start,publicLoad x y⟩ t S)
    (_hS : S ≤ R) (ol : -(R:ℤ)+S ≤ o) (oh : o ≤ (R:ℤ)-S)
    (hs : ∀ j, -(R:ℤ) ≤ (shelf j).pos ∧ (shelf j).pos ≤ R) :
    let initial := marked R (Function.update shelf one (imageTape e.embed o (Tape.loaded none [])))
      (active e (publicLoad x y))
    let final := marked R (Function.update shelf one (imageTape e.embed o (Tape.loaded none (ans.map Public.bit))))
      (active e z.tape)
    FencedRun (rule one e m) (fun _ => -(R:ℤ)) (fun _ => (R:ℤ)) ⟨start,initial⟩ t ⟨z.pc,final⟩ ∧
      advance (rule one e m) ⟨z.pc,final⟩ = none := by
  let init : Config Public.Letter Q (Index I) := ⟨start,publicLoad x y⟩
  let fr := frame e.read e.embed e.decode R (headOffset (I:=I) o)
  let base : Option I → Tape X := fun _ => Tape.loaded (e.embed none) []
  let parked := marked R shelf base
  have tr := StagingBank.run (publicRoute one) _ fr parked m hist
  have stop := StagingBank.halt (publicRoute one) _ fr parked m halt
  have out := endpoint one e R o shelf base z
  rw [result] at out
  have enter := endpoint one e R o shelf base init
  change _ = Config.mk start (marked R (Function.update shelf one
    (imageTape e.embed o (Tape.loaded none []))) (active e (publicLoad x y))) at enter
  dsimp only
  change FencedRun _ _ _ _ _ _ ∧ _
  rw [← out,← enter]
  refine ⟨⟨tr,?_⟩,stop⟩
  intro k hk state pre j
  change -(R:ℤ) ≤ (state.tape j).pos ∧ (state.tape j).pos ≤ (R:ℤ)
  have ⟨along,other⟩ := StagingBank.prefix_bounds (publicRoute one) _ fr parked m hist space hk pre
  by_cases used : ∃ i, (publicRoute one (I:=I)).index i = j
  · obtain ⟨i,rfl⟩ := used
    have h := along i
    change headOffset o i + ((publicLoad x y) i).pos - S ≤ _ ∧
      _ ≤ headOffset o i + ((publicLoad x y) i).pos + S at h
    rw [initial_heads] at h
    rcases i with b|i
    · cases b <;> simp only [headOffset,add_zero,zero_add,zero_sub] at h <;> omega
    · simp only [headOffset,zero_add,zero_sub] at h
      omega
  · rw [other j used]
    rcases j with j|k
    · exact hs j
    · exact ⟨by change -(R:ℤ) ≤ 0; omega,by change (0:ℤ) ≤ R; omega⟩

end StagingCall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingCycle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repeated handoff between the controller and the physical digit routine

The two finite transition tables share one bank of tapes. A paused controller
starts the digit routine. A returning digit routine resumes the controller at
a fixed instruction. Each handoff is one stationary physical transition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingCycle

open IntegerMultiplication TM

variable {A C D I : Type}

namespace Driver

variable (g : Driver A C D I)

theorem controller_step {x y} (h : advance g.controller x = some y) :
    advance g.rule (StagingCycle.controller x) = some (StagingCycle.controller y) := by
  cases e : g.controller x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance,e] at h
  | some pair =>
    obtain ⟨q,ops⟩ := pair
    simp only [advance,e,Option.map_some,Option.some.injEq] at h
    subst y
    simp [advance,rule,StagingCycle.controller,e]

theorem digit_step {x y} (h : advance g.digit x = some y) :
    advance g.rule (StagingCycle.digit x) = some (StagingCycle.digit y) := by
  cases e : g.digit x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance,e] at h
  | some pair =>
    obtain ⟨q,ops⟩ := pair
    simp only [advance,e,Option.map_some,Option.some.injEq] at h
    subst y
    simp [advance,rule,StagingCycle.digit,e]

theorem controller_trace {x y t} (h : Trace (advance g.controller) x t y) :
    Trace (advance g.rule) (StagingCycle.controller x) t (StagingCycle.controller y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (g.controller_step hs) ih

theorem digit_trace {x y t} (h : Trace (advance g.digit) x t y) :
    Trace (advance g.rule) (StagingCycle.digit x) t (StagingCycle.digit y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (g.digit_step hs) ih

/-- A paused controller starts the digit routine on exactly its current tapes. -/
theorem enter (x : Config A C I) (stop : advance g.controller x = none) (paused : g.paused x.pc = true) :
    advance g.rule (StagingCycle.controller x) = some (StagingCycle.digit ⟨g.start,x.tape⟩) := by
  have e : g.controller x.pc (fun i => (x.tape i).view 0) = none := by simpa [advance] using stop
  simp [advance,rule,StagingCycle.controller,StagingCycle.digit,e,paused,SM.Action.apply_stay]

/-- A completed digit routine resumes the collect phase with its actual tape contents. -/
theorem leave (x : Config A D I) (stop : advance g.digit x = none) :
    advance g.rule (StagingCycle.digit x) = some (StagingCycle.controller ⟨g.resume,x.tape⟩) := by
  have e : g.digit x.pc (fun i => (x.tape i).view 0) = none := by simpa [advance] using stop
  simp [advance,rule,StagingCycle.controller,StagingCycle.digit,e,SM.Action.apply_stay]

theorem halt (x : Config A C I) (stop : advance g.controller x = none) (finished : g.paused x.pc = false) :
    advance g.rule (StagingCycle.controller x) = none := by
  have e : g.controller x.pc (fun i => (x.tape i).view 0) = none := by simpa [advance] using stop
  simp [advance,rule,StagingCycle.controller,e,finished]

theorem controller_prefix {x y t} (run : Trace (advance g.controller) x t y) {k z} (hk : k ≤ t)
    (cut : Trace (advance g.rule) (StagingCycle.controller x) k z) :
    ∃ c, Trace (advance g.controller) x k c ∧ z = StagingCycle.controller c := by
  obtain ⟨c,h,_⟩ := trace_split run hk
  exact ⟨c,h,trace_endpoint_unique cut (g.controller_trace h)⟩

theorem digit_prefix {x y t} (run : Trace (advance g.digit) x t y) {k z} (hk : k ≤ t)
    (cut : Trace (advance g.rule) (StagingCycle.digit x) k z) :
    ∃ c, Trace (advance g.digit) x k c ∧ z = StagingCycle.digit c := by
  obtain ⟨c,h,_⟩ := trace_split run hk
  exact ⟨c,h,trace_endpoint_unique cut (g.digit_trace h)⟩

theorem controller_fenced {lo hi x y t} (run : FencedRun g.controller lo hi x t y) :
    FencedRun g.rule lo hi (StagingCycle.controller x) t (StagingCycle.controller y) := by
  refine ⟨g.controller_trace run.1,fun k hk z cut => ?_⟩
  obtain ⟨c,h,rfl⟩ := g.controller_prefix run.1 hk cut
  exact run.2 k hk c h

theorem digit_fenced {lo hi x y t} (run : FencedRun g.digit lo hi x t y) :
    FencedRun g.rule lo hi (StagingCycle.digit x) t (StagingCycle.digit y) := by
  refine ⟨g.digit_trace run.1,fun k hk z cut => ?_⟩
  obtain ⟨c,h,rfl⟩ := g.digit_prefix run.1 hk cut
  exact run.2 k hk c h

private theorem stationary_fenced {lo hi : I → ℤ} {x y : Config A (C ⊕ D) I}
    (h : advance g.rule x = some y) (eq : x.tape = y.tape)
    (hx : ∀ i, lo i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i) :
    FencedRun g.rule lo hi x 1 y := by
  refine ⟨.single h,fun k hk z cut => ?_⟩
  have ht : k = 0 ∨ k = 1 := by omega
  rcases ht with rfl | rfl
  · have he := trace_endpoint_unique cut (.nil x)
    simpa only [he] using hx
  · have he := trace_endpoint_unique cut (.single h)
    simpa only [he,← eq] using hx

theorem enter_fenced {lo hi} (x : Config A C I) (stop : advance g.controller x = none)
    (paused : g.paused x.pc = true) (hx : ∀ i, lo i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i) :
    FencedRun g.rule lo hi (StagingCycle.controller x) 1 (StagingCycle.digit ⟨g.start,x.tape⟩) :=
  g.stationary_fenced (g.enter x stop paused) rfl hx

theorem leave_fenced {lo hi} (x : Config A D I) (stop : advance g.digit x = none)
    (hx : ∀ i, lo i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i) :
    FencedRun g.rule lo hi (StagingCycle.digit x) 1 (StagingCycle.controller ⟨g.resume,x.tape⟩) :=
  g.stationary_fenced (g.leave x stop) rfl hx

/-- A complete external call, including both stationary changes of control. -/
theorem call_fenced {lo hi} (x : Config A C I) {y : Config A D I} {t}
    (stop : advance g.controller x = none) (paused : g.paused x.pc = true)
    (run : FencedRun g.digit lo hi ⟨g.start,x.tape⟩ t y) (back : advance g.digit y = none) :
    FencedRun g.rule lo hi (StagingCycle.controller x) (1+t+1)
      (StagingCycle.controller ⟨g.resume,y.tape⟩) :=
  ((g.enter_fenced x stop paused (run.2 0 (Nat.zero_le _) _ (.nil _))).trans
    (g.digit_fenced run)).trans (g.leave_fenced y back (run.2 t le_rfl y run.1))

/-- Run all rows and finish on the original controller's halted configuration.
Each row pays both dispatches and reuses the same absolute tape intervals. -/
theorem run_fenced {lo hi : I → ℤ} {initial final : Config A C I}
    (row ready : ℕ → Config A C I) (reply : ℕ → Config A D I) (n : ℕ)
    {L O T R E : ℕ}
    (launch : ∃ t ≤ L, FencedRun g.controller lo hi initial t (row 0))
    (offer : ∀ i < n, ∃ t ≤ O, FencedRun g.controller lo hi (row i) t (ready i))
    (request : ∀ i < n, advance g.controller (ready i) = none ∧ g.paused (ready i).pc = true)
    (call : ∀ i < n, ∃ t ≤ T, FencedRun g.digit lo hi ⟨g.start,(ready i).tape⟩ t (reply i) ∧
      advance g.digit (reply i) = none)
    (recover : ∀ i < n, ∃ t ≤ R, FencedRun g.controller lo hi ⟨g.resume,(reply i).tape⟩ t (row (i+1)))
    (complete : ∃ t ≤ E, FencedRun g.controller lo hi (row n) t final)
    (halted : advance g.controller final = none) (finished : g.paused final.pc = false) :
    ∃ t ≤ L+n*(O+T+R+2)+E,
      FencedRun g.rule lo hi (StagingCycle.controller initial) t (StagingCycle.controller final) ∧
      advance g.rule (StagingCycle.controller final) = none := by
  have rows (j : ℕ) (hj : j ≤ n) : ∃ t ≤ L+j*(O+T+R+2),
      FencedRun g.rule lo hi (StagingCycle.controller initial) t (StagingCycle.controller (row j)) := by
    induction j with
    | zero =>
      obtain ⟨t,ht,run⟩ := launch
      exact ⟨t,by simpa using ht,g.controller_fenced run⟩
    | succ i ih =>
      have hi : i < n := by omega
      obtain ⟨s,hs,previous⟩ := ih hi.le
      obtain ⟨a,ha,send⟩ := offer i hi
      obtain ⟨b,hb,digitRun,back⟩ := call i hi
      obtain ⟨c,hc,resume⟩ := recover i hi
      obtain ⟨stop,paused⟩ := request i hi
      have digitCall := g.call_fenced _ stop paused digitRun back
      exact ⟨_,by rw [Nat.succ_mul]; omega,
        (((previous.trans (g.controller_fenced send)).trans digitCall).trans (g.controller_fenced resume))⟩
  obtain ⟨s,hs,work⟩ := rows n le_rfl
  obtain ⟨t,ht,last⟩ := complete
  exact ⟨s+t,Nat.add_le_add hs ht,work.trans (g.controller_fenced last),g.halt final halted finished⟩

end Driver
end StagingCycle

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingCopy
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Turning a staged request into physical input and output tapes

The first scan empties the source stack and translates its digits onto the
destination tape. On the return scan the source head moves left once for every
bit, skipping the delimiter. It thereby comes to rest at the top address of
the future double-width product.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingCopy

open IntegerMultiplication IntegerMultiplication.TM

theorem cfg_step {X : Type} {e : Alphabet X} {q q' : Phase} {s d : Tape X}
    {so do' : X × Move} (h : rule e q (both (s.view 0) (d.view 0)) = some (q',both so do')) :
    advance (rule e) (cfg q s d) = some (cfg q' (s.apply so) (d.apply do')) := by
  unfold advance
  have hr : (fun i => ((cfg q s d).tape i).view 0) = both (s.view 0) (d.view 0) := by
    funext i; cases i <;> rfl
  rw [hr, show (cfg q s d).pc = q from rfl,h]
  simp only [Option.map_some, Option.some.injEq, cfg, Config.mk.injEq, true_and]
  funext i
  cases i <;> rfl

theorem zip_right {X : Type} (b v : X) (p : ℤ) (l r : List X) :
    (zip b p l r).apply (v,.right) = zip b (p+1) (v::l) r.tail := by
  unfold zip Tape.apply
  congr 1
  funext i
  cases i with
  | ofNat k =>
    change (if (↑k : ℤ)+1 = 0 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(↑k : ℤ)+1=0)]
    cases r <;> rfl
  | negSucc k =>
    cases k with
    | zero => rfl
    | succ k =>
      change (if Int.negSucc (k+1)+1=0 then _ else _) = _
      rw [ite_eq_right (by omega : ¬Int.negSucc (k+1)+1=0)]
      rfl

theorem zip_left {X : Type} (b v : X) (p : ℤ) (l r : List X) :
    (zip b p l r).apply (v,.left) = zip b (p-1) l.tail (l.head?.getD b :: v :: r.tail) := by
  unfold Tape.apply zip
  simp only [Move.shift, Tape.mk.injEq]
  refine ⟨by omega, ?_⟩
  funext i
  cases i with
  | ofNat n =>
    cases n with
    | zero => cases l <;> rfl
    | succ n => cases n with
      | zero => rfl
      | succ n =>
        change (if (↑(n+2) : ℤ)+(-1)=0 then _ else _) = _
        rw [ite_eq_right (by omega : ¬(↑(n+2) : ℤ)+(-1)=0)]
        rw [show Int.ofNat (n+1+1)+(-1) = Int.ofNat (n+1) by simp]
        cases r <;> rfl
  | negSucc n => cases l <;> rfl

theorem zip_right_end {X : Type} (b : X) (p : ℤ) (l r : List X) :
    zip b p l (r ++ [b]) = zip b p l r := by
  unfold zip
  congr 1
  funext i
  cases i with
  | negSucc => rfl
  | ofNat n =>
    change (r ++ [b])[n]?.getD b = r[n]?.getD b
    by_cases h : n < r.length
    · rw [List.getElem?_append_left h]
    · simp [List.getElem?_append_right (by omega : r.length ≤ n),
        List.getElem?_eq_none (by omega : r.length ≤ n)]
      try (cases n-r.length <;> rfl)


private theorem advance_forward {X : Type} (e : Alphabet X) (p q : ℤ)
    (a : Option Bool) (xs : List (Option Bool)) (old : List X) :
    advance (rule e)
      (cfg .copy (zip e.blank p [] ((e.src a) :: xs.map e.src)) (zip e.blank q old [])) =
    some (cfg .copy (zip e.blank (p + 1) [] (xs.map e.src))
      (zip e.blank (q + 1) (e.dst a :: old) [])) := by
  have h := cfg_step (e := e) (s := zip e.blank p [] (e.src a :: xs.map e.src))
    (d := zip e.blank q old []) (so := (e.blank,.right)) (do' := (e.dst a,.right))
    (q := .copy) (q' := .copy) (by simp [rule,both,e.src_ok])
  simpa [zip_right] using h

/-- The forward scan erases the source and writes the translated word immediately
after the existing destination prefix, using one transition per letter. -/
theorem forward_trace {X : Type} (e : Alphabet X) (xs : List (Option Bool))
    (p q : ℤ) (old : List X) :
    Trace (advance (rule e))
      (cfg .copy (zip e.blank p [] (xs.map e.src)) (zip e.blank q old [])) xs.length
      (cfg .copy (zip e.blank (p + xs.length) [] [])
        (zip e.blank (q + xs.length) ((xs.map e.dst).reverse ++ old) [])) := by
  induction xs generalizing p q old with
  | nil => simp [Trace.nil]
  | cons a xs ih =>
    have tr := Trace.cons (advance_forward e p q a xs old) (ih (p + 1) (q + 1) (e.dst a :: old))
    simpa [List.reverse_cons, List.append_assoc, add_assoc, add_comm, add_left_comm] using tr


private theorem blank_left {X : Type} (b : X) (p : ℤ) :
    (zip b p [] []).apply (b,.left) = zip b (p-1) [] [] := by
  rw [zip_left]
  change zip b (p-1) [] ([b] ++ [b]) = _
  rw [zip_right_end]
  exact zip_right_end b _ [] []

private theorem zip_stay {X : Type} (b : X) (p : ℤ) (l r : List X) :
    (zip b p l r).apply (r.head?.getD b,.stay) = zip b p l r := by
  simpa only [zip_head] using SM.Action.apply_stay (zip b p l r)

private theorem back_one {X : Type} (e : Alphabet X) (a : Option Bool) (xs : List (Option Bool))
    (past : List X) (p q : ℤ) :
    advance (rule e) (cfg .back (zip e.blank p [] []) (pointed e q (a::xs) past)) =
    some (cfg .back (zip e.blank (p - (if a.isSome then 1 else 0)) [] [])
      (pointed e (q-1) xs (e.dst a :: past))) := by
  have h := cfg_step (q := .back) (q' := .back) (s := zip e.blank p [] [])
    (d := pointed e q (a::xs) past) (so := (e.blank,if a.isSome then .left else .stay))
    (do' := (e.dst a,.left)) (e := e) (by simp [rule,pointed,both,e.dst_ok])
  have hd : (pointed e q (a::xs) past).apply (e.dst a,.left) =
      pointed e (q-1) xs (e.dst a::past) := by simp [pointed,zip_left]
  rw [hd] at h
  cases a with
  | none =>
    have hz := zip_stay e.blank p [] []
    simpa using h.trans (by simpa using congrArg (fun w => some (cfg Phase.back w
      (pointed e (q-1) xs (e.dst none :: past)))) hz)
  | some a => simpa [blank_left] using h

private theorem backward_trace {X : Type} (e : Alphabet X) (xs : List (Option Bool))
    (past : List X) (p q : ℤ) :
    Trace (advance (rule e)) (cfg .back (zip e.blank p [] []) (pointed e q xs past))
      (xs.length+1) (cfg .done (zip e.blank (p - (xs.countP Option.isSome : ℤ)) [] [])
        (zip e.blank (q-(xs.length : ℤ)+1) [] (xs.reverse.map e.dst ++ past))) := by
  induction xs generalizing p q past with
  | nil =>
    have h := cfg_step (e:=e) (q:=.back) (q':=.done) (s:=zip e.blank p [] [])
      (d:=pointed e q [] past) (so:=(e.blank,.stay)) (do':=(e.blank,.right))
      (by simp [rule,pointed,both,e.end_dst])
    have hz := zip_stay e.blank p [] []
    simp at hz
    simpa [pointed,zip_right,hz] using Trace.cons h (Trace.nil _)
  | cons a xs ih =>
    have h := Trace.cons (back_one e a xs past p q)
      (ih (e.dst a :: past) (p - (if a.isSome then 1 else 0)) (q-1))
    cases a <;>
      simpa [List.countP_cons,List.reverse_cons,List.append_assoc,sub_eq_add_neg,
        add_assoc,add_comm,add_left_comm] using h

private theorem start_trace {X : Type} (e : Alphabet X) (s : Tape X) :
    Trace (advance (rule e)) (cfg .start s (zip e.blank 0 [] [])) 2
      (cfg .copy s (zip e.blank 0 [e.mark] [])) := by
  have h := cfg_step (e:=e) (q:=.start) (q':=.mark) (s:=s) (d:=zip e.blank 0 [] [])
    (so:=(s.view 0,.stay)) (do':=(e.blank,.left)) (by simp [rule,both])
  have j := cfg_step (e:=e) (q:=.mark) (q':=.copy) (s:=s) (d:=zip e.blank (-1) [] [])
    (so:=(s.view 0,.stay)) (do':=(e.mark,.right)) (by rfl)
  rw [SM.Action.apply_stay,blank_left] at h
  rw [SM.Action.apply_stay,zip_right] at j
  exact .cons h (.cons j (.nil _))


theorem zip_atPos {X : Type} (b : X) (p : ℤ) (w : List X) :
    zip b p [] w = atPos b p w := by
  rfl

theorem atPos_zero {X : Type} (b : X) (w : List X) : atPos b 0 w = Tape.loaded b w := rfl

/-- Consume the stacked word, leave its public encoding on the second tape at
origin, and align the erased first tape at minus the number of bits. -/
theorem copy_word {X : Type} (e : Alphabet X) (w : List (Option Bool)) :
    Trace (advance (rule e))
      (cfg .start (atPos e.blank (-(w.length : ℤ)) (w.map e.src)) (Tape.loaded e.blank []))
      (2*w.length+4)
      (cfg .done (atPos e.blank (-(w.countP Option.isSome : ℤ)) [])
        (Tape.loaded e.blank (w.map e.dst))) := by
  let src := zip e.blank (-(w.length:ℤ)) [] (w.map e.src)
  have f := forward_trace e w (-(w.length:ℤ)) 0 [e.mark]
  simp only [neg_add_cancel,zero_add] at f
  have z := cfg_step (e:=e) (q:=.copy) (q':=.back) (s:=zip e.blank 0 [] [])
    (d:=zip e.blank (w.length:ℤ) ((w.map e.dst).reverse ++ [e.mark]) [])
    (so:=(e.blank,.stay)) (do':=(e.blank,.left)) (by simp [rule,both,e.end_src])
  have hz := zip_stay e.blank 0 [] []
  simp at hz
  rw [hz,zip_left] at z
  have z' : advance (rule e) (cfg .copy (zip e.blank 0 [] [])
      (zip e.blank (w.length:ℤ) ((w.map e.dst).reverse ++ [e.mark]) [])) =
      some (cfg .back (zip e.blank 0 [] []) (pointed e ((w.length:ℤ)-1) w.reverse [e.blank])) := by
    simpa [pointed,List.map_reverse] using z
  have h := ((start_trace e src).trans f).trans
    ((Trace.single z').trans (backward_trace e w.reverse [e.blank] 0 ((w.length:ℤ)-1)))
  have times : 2+w.length+(1+(w.reverse.length+1)) = 2*w.length+4 := by simp; omega
  have coord : (w.length:ℤ) - 1 - (w.reverse.length:ℤ) + 1 = 0 := by simp
  rw [times,coord] at h
  simpa only [src,List.reverse_reverse,List.countP_reverse,zero_sub,zip_right_end,
    zip_atPos,atPos_zero] using h

theorem copy_request {X : Type} (e : Alphabet X) (x y : List Bool) :
    Trace (advance (rule e))
      (cfg .start (atPos e.blank (-(x.length+y.length+1 : ℤ)) ((word x y).map e.src))
        (Tape.loaded e.blank []))
      (2*(x.length+y.length+1)+4)
      (cfg .done (atPos e.blank (-(x.length+y.length : ℤ)) [])
        (Tape.loaded e.blank ((word x y).map e.dst))) := by
  simpa using copy_word e (word x y)

theorem copy_request_equal_width {X : Type} (e : Alphabet X) {x y : List Bool} {u : ℕ}
    (hx : x.length = u) (hy : y.length = u) :
    Trace (advance (rule e))
      (cfg .start (atPos e.blank (-(2*u+1 : ℤ)) ((word x y).map e.src))
        (Tape.loaded e.blank []))
      (4*u+6)
      (cfg .done (atPos e.blank (-(2*u : ℤ)) [])
        (Tape.loaded e.blank ((word x y).map e.dst))) := by
  have h := copy_request e x y
  rw [hx,hy] at h
  rw [show (u:ℤ)+u = 2*(u:ℤ) by omega,
    show 2*(u+u+1)+4 = 4*u+6 by omega] at h
  exact h

end StagingCopy

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOffer
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Giving a staged request to the public multiplier

The controller's request register becomes the translated public output tape.
The public input is on the private bank's first tape. The copy leaves every
other tape untouched, including the absolute fence and origin markers.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingOffer

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline StagingPorts

variable {X J I : Type}

theorem privateBankInput_active (e : Encoding X) (x y : List Bool) :
    privateBankInput (I:=I) e x y =
      active e (publicLoad x y) := by
  funext j
  cases j with
  | none => exact (image_loaded e.embed none (rawWord x y) 0).symm
  | some _ => exact (image_loaded e.embed none [] 0).symm

theorem replyTape_image (e : Encoding X) (u : ℕ) :
    replyTape e u = imageTape e.embed (-(2*u : ℤ)) (Tape.loaded none []) :=
  (image_loaded e.embed none [] _).symm

/-- The offer's returned bank is the literal input configuration of the public
digit call, with its output translated to the future product's register top. -/
theorem output_eq_call [DecidableEq J] (one : J) (e : Encoding X) (R u : ℕ)
    (shelf : J → Tape X) (x y : List Bool) :
    marked R (Function.update shelf one (replyTape e u)) (privateBankInput (I:=I) e x y) =
    marked R (Function.update shelf one (imageTape e.embed (-(2*u : ℤ)) (Tape.loaded none [])))
      (active e (publicLoad x y)) := by rw [replyTape_image,privateBankInput_active]

private theorem frame_id (R : ℕ) (i : Bool) (t : Tape X) :
    StagingBank.tape (localFrame R) i t = StagingReset.markedTape R t := by
  rw [localFrame,frame_tape]
  cases t
  simp [imageTape]

private theorem place [DecidableEq J] (one : J) (e : Encoding X) (R : ℕ)
    (shelf : J → Tape X) (q : StagingCopy.Phase) (src dst : Tape X) :
    StagingBank.parked (copyRoute one) (localFrame R) (marked R shelf (blankBank (I:=I) e))
      (StagingCopy.cfg q src dst) =
    ⟨q,marked R (Function.update shelf one src) (bankData e dst)⟩ := by
  unfold StagingBank.parked
  rw [Config.mk.injEq]
  refine ⟨rfl,funext fun j => ?_⟩
  rcases j with j|(_|j)
  · by_cases eq : j=one
    · subst j
      simp [Route.put,copyRoute,StagingBank.config,
        StagingCopy.cfg,StagingCopy.both,frame_id,marked,split]
    · simp [Route.put,copyRoute,eq,marked,split]
  · simp [Route.put,copyRoute,StagingBank.config,StagingCopy.cfg,
      StagingCopy.both,frame_id,marked,split,bankData]
  · rfl

/-- A physical, halted offer of two literal MSF operands to the digit core. -/
theorem run [DecidableEq J] [DecidableEq X] (one : J) (e : Encoding X) (sentinel : X)
    (hm : ∀ a, sentinel ≠ e.embed a) (shelf : J → Tape X)
    {x y : List Bool} {u R : ℕ} (hx : x.length=u) (hy : y.length=u)
    (hquery : shelf one = queryTape e u x y) (hR : 6*u+7 ≤ R)
    (hshelf : ∀ j, -(R:ℤ) ≤ (shelf j).pos ∧ (shelf j).pos ≤ R) :
    let m := rule (I:=I) one e sentinel hm
    let endTapes := marked R (Function.update shelf one (replyTape e u)) (privateBankInput e x y)
    FencedRun m (fun _ => -(R:ℤ)) (fun _ => (R:ℤ))
      ⟨.start,marked R shelf (blankBank e)⟩ (4*u+6) ⟨.done,endTapes⟩ ∧
    advance m ⟨.done,endTapes⟩ = none := by
  let a := alphabet e sentinel hm
  let m := StagingCopy.rule a
  let r := copyRoute (I:=I) one
  let f := localFrame (X:=X) R
  let s := marked R shelf (blankBank (I:=I) e)
  let initial := StagingCopy.cfg .start (queryTape e u x y) (Tape.loaded (e.embed none) [])
  let doneCfg := StagingCopy.cfg .done (replyTape e u)
    (Tape.loaded (e.embed none) ((rawWord x y).map e.embed))
  have localRun : Trace (advance m) initial (4*u+6) doneCfg := by
    have h := StagingCopy.copy_request_equal_width a hx hy
    change Trace _ initial _ (StagingCopy.cfg .done (replyTape e u) (Tape.loaded (e.embed none)
      ((StagingCopy.word x y).map fun v => e.embed (some v)))) at h
    rwa [encoded_word] at h
  have enter : StagingBank.parked r f s initial = ⟨.start,marked R shelf (blankBank e)⟩ := by
    rw [show StagingBank.parked r f s initial = _ from place (I:=I) one e R shelf ..]
    rw [← hquery,Function.update_eq_self]
    congr 2
    funext j
    cases j <;> rfl
  have finish : StagingBank.parked r f s doneCfg =
      ⟨.done,marked R (Function.update shelf one (replyTape e u)) (privateBankInput e x y)⟩ :=
    place one e R shelf ..
  dsimp only
  rw [← enter,← finish]
  refine ⟨⟨StagingBank.run r _ f s m localRun,?_⟩,StagingBank.halt r _ f s m (by rfl)⟩
  intro k hk z hz j
  obtain ⟨c,first,_⟩ := trace_split localRun hk
  have eq := trace_endpoint_unique hz (StagingBank.run r _ f s m first)
  subst z
  have inside (b : Bool) :
      -(R:ℤ) ≤ ((StagingBank.parked r f s c).tape (r.index b)).pos ∧
      ((StagingBank.parked r f s c).tape (r.index b)).pos ≤ R := by
    rw [StagingBank.inside]
    change -(R:ℤ) ≤ 0+(c.tape b).pos ∧ 0+(c.tape b).pos ≤ R
    have he := head_excursion first b
    cases b <;> simp [initial,StagingCopy.cfg,StagingCopy.both,queryTape,StagingCopy.atPos,
      Tape.loaded] at he <;> omega
  rcases j with j|(_|j)
  · by_cases h : j = one
    · subst j
      exact inside false
    · rw [StagingBank.off r f s c (.inl j) (by
        rintro ⟨b,hb⟩
        cases b with
        | false => change Sum.inl one = Sum.inl j at hb; exact h (Sum.inl.inj hb).symm
        | true => change Sum.inr none = Sum.inl j at hb; cases hb)]
      exact hshelf j
  · exact inside true
  · rw [StagingBank.off r f s c (.inr (some j)) (by
      rintro ⟨b,hb⟩
      cases b with
      | false => change Sum.inl one = Sum.inr (some j) at hb; cases hb
      | true => change Sum.inr none = Sum.inr (some j) at hb; cases hb)]
    change -(R:ℤ) ≤ 0 ∧ (0:ℤ) ≤ R
    omega

end StagingOffer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPrivate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOffer.encoded_word _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Erasing and reusing the private digit tapes

The public input head and the callee's own heads share one fenced working bank.
After a confined call their exterior cells still contain the original blank.
Resetting the bank therefore restores every private tape and head exactly,
while all controller shelves stay parked.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingPrivate

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline
open StagingPorts (Encoding Bank active marked)

variable {X J I Q : Type}

private theorem packed (R : ℕ) (shelf : J → Tape X) (base T : Option I → Tape X)
    (pc : Q) :
    CommonTapes.config StagingPorts.working.index (marked R shelf base)
      (⟨pc, fun i => StagingReset.markedTape R (T i)⟩ : Config _ Q _) =
      ⟨pc, marked R shelf T⟩ := by
  simp only [CommonTapes.config,Config.mk.injEq,true_and]
  change CommonTapes.extend _ _ _ = _
  rw [← Route.put_eq]
  funext j
  cases j <;> rfl

private theorem clean (blank : X) (R : ℕ) :
    Reset.atHead 0 (fun z => StagingReset.symbol R z blank) =
      StagingReset.markedTape R (Tape.loaded blank []) := by
  change Tape.mk _ _ = Tape.mk _ _
  rw [Tape.mk.injEq]
  exact ⟨rfl, funext fun z => by cases z <;> rfl⟩

/-- Reset all private tapes in parallel, preserving every controller tape and
bounding the head positions at every prefix by the marked endpoints. -/
theorem reset [Fintype I] (blank : X) (R : ℕ) (shelf : J → Tape X) (T : Option I → Tape X)
    (hp : ∀ i, -(R : ℤ) ≤ (T i).pos ∧ (T i).pos ≤ R)
    (outside : ∀ i z, z < -(R : ℤ) ∨ (R : ℤ) < z → (T i).absolute z = blank) :
    let m := working_rule J I blank
    let start : Config _ (Option I → Reset.Phase) _ :=
      ⟨fun _ => .seekLeft, marked R shelf T⟩
    let stop : Config _ (Option I → Reset.Phase) _ :=
      ⟨fun _ => .done, marked R shelf (fun _ => Tape.loaded blank [])⟩
    ∃ n ≤ 5*R+3, Trace (advance m) start n stop ∧ advance m stop = none ∧
      ∀ {k c}, k ≤ n → Trace (advance m) start k c →
        (∀ j, c.tape (.inl j) = StagingReset.markedTape R (shelf j)) ∧
        ∀ i, -(R : ℤ) ≤ (c.tape (.inr i)).pos ∧ (c.tape (.inr i)).pos ≤ R := by
  dsimp only
  obtain ⟨n,hn,run,halt,fit⟩ := StagingReset.reset_marked blank R T hp outside
  let e := (StagingPorts.working (J := J) (I := I)).index
  let park := marked R shelf T
  have atStart := packed R shelf T T (fun _ : Option I => Reset.Phase.seekLeft)
  have atEnd := packed R shelf T (fun _ => Tape.loaded blank [])
    (fun _ : Option I => Reset.Phase.done)
  change CommonTapes.config e park (StagingReset.entry _) = _ at atStart
  have endLocal : StagingReset.done (fun (_ : Option I) z => StagingReset.symbol R z blank) =
      ⟨fun _ => .done, fun _ => StagingReset.markedTape R (Tape.loaded blank [])⟩ := by
    simp [StagingReset.done,clean]
  rw [← endLocal] at atEnd
  change CommonTapes.config e park (StagingReset.done (fun (_ : Option I) z =>
    StagingReset.symbol R z blank)) = _ at atEnd
  unfold working_rule
  rw [Route.rule_eq, ← atStart, ← atEnd]
  refine ⟨n,hn,CommonTapes.trace _ _ _ run,?_,fun _ cut => ?_⟩
  · rw [CommonTapes.advance_config,halt]
    rfl
  · obtain ⟨u,hu,rfl⟩ := CommonTapes.reflectTrace _ _ _ cut
    refine ⟨fun j => CommonTapes.extend_off e _ park (.inl j) (by rintro ⟨i,hi⟩; cases hi),
      fun i => ?_⟩
    change _ ≤ (CommonTapes.extend e u.tape park (e i)).pos ∧ (CommonTapes.extend e u.tape park (e i)).pos ≤ _
    rw [CommonTapes.extend_apply]
    exact fit hu i

theorem loaded_outside (xs : List Public.Letter) {R : ℕ} (hl : xs.length ≤ R)
    (z : ℤ) (hz : z < -(R : ℤ) ∨ (R : ℤ) < z) :
    (Tape.loaded none xs).absolute z = none := by
  cases z with
  | negSucc n => rfl
  | ofNat n =>
    change (n : ℤ) < -(R : ℤ) ∨ (R : ℤ) < n at hz
    have h : xs.length ≤ n := by omega
    simp [Tape.absolute,Tape.loaded,List.getElem?_eq_none h]

/-- A finite cell bound confines the private heads and leaves all exterior
symbols blank. The input length accounts for preloaded cells even if the
callee never visits them. -/
theorem active_clean (e : Encoding X) (m : Rule Public.Letter Q (Index I)) (q : Q)
    (x y : List Bool) {t S R : ℕ} {finish : Config _ Q (Index I)}
    (run : Trace (advance m) ⟨q,publicLoad x y⟩ t finish)
    (space : VisitsAtMost m ⟨q,publicLoad x y⟩ t S) (hS : S ≤ R)
    (hlen : (rawWord x y).length ≤ R) :
    (∀ i, -(R : ℤ) ≤ (active e finish.tape i).pos ∧ (active e finish.tape i).pos ≤ R) ∧
    ∀ i z, z < -(R : ℤ) ∨ (R : ℤ) < z →
      (active e finish.tape i).absolute z = e.embed none := by
  have fits {k : ℕ} {v : Config _ Q (Index I)} (hk : k ≤ t)
      (cut : Trace (advance m) ⟨q,publicLoad x y⟩ k v) (j : Index I) :
      -(R : ℤ) ≤ (v.tape j).pos ∧ (v.tape j).pos ≤ R := by
    have h := Uniform.radius_of_visits space hk cut j
    have head : (publicLoad x y j).pos = 0 := by rcases j with (b|j); cases b <;> rfl; rfl
    change (publicLoad x y j).pos-_ ≤ _ ∧ _ ≤ (publicLoad x y j).pos+_ at h
    rw [head] at h
    omega
  have exterior (j : Index I) (z : ℤ) (hz : z < -(R : ℤ) ∨ (R : ℤ) < z) :
      (finish.tape j).absolute z = none := by
    rw [StagingReset.outside_eq_of_confined m R run fits j z hz]
    rcases j with (b|j)
    · cases b
      · exact loaded_outside _ hlen z hz
      · exact loaded_outside [] (Nat.zero_le _) z hz
    · exact loaded_outside [] (Nat.zero_le _) z hz
  refine ⟨fun i => ?_,fun i z hz => ?_⟩
  · cases i with
    | none => simpa [active,StagingPorts.imageTape] using fits le_rfl run (.inl false)
    | some i => simpa [active,StagingPorts.imageTape] using fits le_rfl run (.inr i)
  · cases i with
    | none => simpa [active,StagingPorts.imageTape,Tape.absolute] using
        congrArg e.embed (exterior (.inl false) z hz)
    | some i => simpa [active,StagingPorts.imageTape,Tape.absolute] using
        congrArg e.embed (exterior (.inr i) z hz)

end StagingPrivate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingDigit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The reusable physical digit stage

The stage moves the raw query to the dedicated input, runs the four-letter
machine on just the active tapes, and restores the private bank. The output
is left directly at the correct absolute top of the controller register.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingDigit

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline StagingPorts Bits

variable {J I Q X : Type} [DecidableEq J] [DecidableEq X] [Fintype I]

theorem run (one : J) (e : Encoding X) (s : X) (hmark : ∀ a, s ≠ e.embed a)
    (m : Rule Public.Letter Q (Index I)) (q : Q) (shelf : J → Tape X)
    (x y ans : Word) {u t R S : ℕ} {z : Config Public.Letter Q (Index I)}
    (hx : x.length = u) (hy : y.length = u)
    (hist : Trace (advance m) ⟨q,publicLoad x y⟩ t z) (halt : advance m z = none)
    (result : z.tape (.inl true) = Tape.loaded none (ans.map Public.bit))
    (space : VisitsAtMost m ⟨q,publicLoad x y⟩ t S)
    (hquery : shelf one = StagingOffer.queryTape e u x y)
    (guard : 6*u+7 ≤ R) (room : S+2*u ≤ R)
    (hs : ∀ j, -(R:ℤ) ≤ (shelf j).pos ∧ (shelf j).pos ≤ R) :
    let bank := StagingOffer.blankBank (I:=I) e
    let answer := imageTape e.embed (-(2*u:ℤ)) (Tape.loaded none (ans.map Public.bit))
    let prog := rule one e s hmark m q
    let done : Config _ (PC Q I) _ := ⟨stop,marked R (Function.update shelf one answer) bank⟩
    ∃ n ≤ 4*u+t+5*R+11,
      FencedRun prog (fun _ => -(R:ℤ)) (fun _ => (R:ℤ)) ⟨start,marked R shelf bank⟩ n done ∧
      advance prog done = none := by
  let offer := StagingOffer.rule (I:=I) one e s hmark
  let core := StagingCall.rule one e m
  let clear := StagingPrivate.working_rule J I (e.embed none)
  let mid := TapeSequence.rule offer core q
  let blank := StagingOffer.blankBank (I:=I) e
  let reply := imageTape e.embed (-(2*u:ℤ)) (Tape.loaded none (ans.map Public.bit))
  let store := Function.update shelf one reply
  obtain ⟨prep,hprep⟩ := StagingOffer.run (I:=I) one e s hmark shelf hx hy hquery guard hs
  obtain ⟨call,hcall⟩ := StagingCall.run one e m q R S (-(2*u:ℤ)) shelf x y ans hist halt
    result space (by omega) (by omega) (by omega) hs
  rw [← StagingOffer.output_eq_call (I:=I) one e R u shelf x y] at call
  have merged := TapeSequence.run_fenced offer core q prep hprep call
  have hmerged := (TapeSequence.run offer core q prep.1 hprep call.1 hcall).2
  obtain ⟨hp,hout⟩ := StagingPrivate.active_clean e m q x y hist space (by omega : S ≤ R)
    (by simp [rawWord,hx,hy]; omega : (rawWord x y).length ≤ R)
  obtain ⟨k,hk,wipe,hwipe,freeze⟩ :=
    StagingPrivate.reset (e.embed none) R store (active e z.tape) hp hout
  have hf : FencedRun clear (fun _ => -(R:ℤ)) (fun _ => (R:ℤ))
      ⟨(fun _ => Reset.Phase.seekLeft),marked R store (active e z.tape)⟩ k
      ⟨(fun _ => Reset.Phase.done),marked R store blank⟩ := by
    refine ⟨wipe,?_⟩
    intro i hi z cut j
    obtain ⟨unchanged,confined⟩ := freeze hi cut
    rcases j with j|j
    · rw [unchanged]
      change -(R:ℤ) ≤ (store j).pos ∧ (store j).pos ≤ R
      by_cases eq : j=one
      · subst j
        simp only [store,Function.update_self]
        change -(R:ℤ) ≤ -(2*u:ℤ)+0 ∧ -(2*u:ℤ)+0 ≤ (R:ℤ)
        omega
      · simpa only [store,Function.update_of_ne eq] using hs j
    · exact confined j
  have all := TapeSequence.run_fenced mid clear (fun _ => .seekLeft) merged hmerged hf
  have stopped := (TapeSequence.run mid clear (fun _ => .seekLeft) merged.1 hmerged hf.1 hwipe).2
  refine ⟨_,?_,all,stopped⟩
  omega

end StagingDigit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPublish
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the final staged word

The controller returns with the read head at the first raw product bit. A
fresh tape has remained blank at zero during the controller run. After one
stationary handoff, simultaneous right moves copy the bits contiguously,
translating the source representation into literal, unmarked output symbols.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingPublish

open IntegerMultiplication TM

variable {A Q I : Type} [DecidableEq I]

variable (m : Rule A Q I) (src : I) (decode : A → Option Bool) (bit : Bool → A) (blank : A)
local notation "pub" => rule m src decode bit

theorem lift_step {x y : Config A Q I} (h : advance m x = some y) :
    advance pub (active blank x) = some (active blank y) := by
  cases op : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance,op] at h
  | some ops =>
    obtain ⟨q,ops⟩ := ops
    simp only [advance,op,Option.map_some,Option.some.injEq] at h
    subst y
    simp only [advance,active,deck,rule,op,Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
    funext i
    cases i with
    | some j => rfl
    | none => exact SM.Action.apply_stay _

theorem lift_run {x y : Config A Q I} {n : ℕ} (h : Trace (advance m) x n y) :
    Trace (advance pub) (active blank x) n (active blank y) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (lift_step m src decode bit blank h) ih

private theorem handoff (x : Config A Q I) (halt : advance m x = none) :
    advance pub (active blank x) = some ⟨none, (active blank x).tape⟩ := by
  have stop : m x.pc (fun i => (x.tape i).view 0) = none := by
    cases op : m x.pc (fun i => (x.tape i).view 0) <;> simp_all [advance]
  simp only [advance,active,deck,rule,stop,Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
  funext i
  exact SM.Action.apply_stay _

private theorem at_source (T : Tape A) : Reset.atHead T.pos T.absolute = T := by
  cases T
  simp [Reset.atHead,Tape.absolute]

private theorem copy_zero (old : I → Tape A) (w : List Bool) :
    copying (Q := Q) src bit blank old 0 w =
      ⟨none,deck old (Tape.loaded blank [])⟩ := by
  simp only [copying,Nat.cast_zero,add_zero,at_source,Function.update_eq_self,Uniform.Copy.written_zero]
  congr 2
  change Tape.mk _ _ = Tape.mk _ _
  rw [Tape.mk.injEq]
  exact ⟨rfl,funext fun p => by cases p <;> rfl⟩

private theorem copy_step (old : I → Tape A) (w : List Bool)
    (read : ∀ j : ℕ, decode ((old src).view j) = w[j]?) (k : ℕ) (hk : k < w.length) :
    advance pub (copying src bit blank old k w) =
      some (copying src bit blank old (k+1) w) := by
  let D := copying (Q := Q) src bit blank old k w
  have src_read : decode ((D.tape (some src)).view 0) = some w[k] := by
    simpa [D,copying,deck,Reset.atHead,Tape.absolute,List.getElem?_eq_getElem hk] using read k
  change (rule m src decode bit none (fun i => (D.tape i).view 0)).map _ = _
  simp only [rule,src_read,Option.map_some,Option.some.injEq]
  change Config.mk _ _ = Config.mk _ _
  rw [Config.mk.injEq]
  refine ⟨rfl,?_⟩
  funext i
  cases i with
  | none =>
    change (Reset.atHead _ _).apply (bit w[k],.right) = Reset.atHead _ _
    rw [Reset.atHead_apply,Uniform.Copy.written_succ blank bit w k hk]
    simp [Move.shift]
  | some j =>
    by_cases eq : j=src
    · subst j
      simp only [D,copying,deck,Function.update_self,Reset.atHead,add_zero,ite_true, if_true]
      change (Reset.atHead _ _).apply ((old src).absolute ((old src).pos+k),.right) = Reset.atHead _ _
      rw [Reset.atHead_apply,Function.update_eq_self]
      simp [Move.shift,add_assoc]
    · simp only [D,copying,deck,Function.update_of_ne eq,ite_false, if_false,eq,SM.Action.apply_stay]

private theorem copy_full (old : I → Tape A) (w : List Bool)
    (read : ∀ j : ℕ, decode ((old src).view j) = w[j]?) :
    ∀ k ≤ w.length, Trace (advance pub) (copying src bit blank old 0 w) k
      (copying src bit blank old k w) := by
  intro k hk
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    exact (ih (by omega)).trans (.single (copy_step m src decode bit blank old w read k (by omega)))

/-- The literal output tape starts blank at zero. This theorem includes
every step through the controller's terminal instruction and the copy. -/
theorem publish_run {x y : Config A Q I} {t : ℕ} (run : Trace (advance m) x t y)
    (stop : advance m y = none) (w : List Bool)
    (read : ∀ j : ℕ, decode ((y.tape src).view j) = w[j]?) :
    ∃ z, Trace (advance pub) (active blank x) (t+1+w.length) z ∧
      advance pub z = none ∧ whole blank (w.map bit) (z.tape none) := by
  have copy := copy_full m src decode bit blank y.tape w read w.length le_rfl
  rw [copy_zero] at copy
  refine ⟨_, ((lift_run m src decode bit blank run).trans
    (.single (handoff m src decode bit blank y stop))).trans copy, ?_, ?_⟩
  · simp [advance,rule,copying,deck,Reset.atHead,Tape.absolute,read]
  · funext i
    simp [copying,deck,Reset.atHead,Tape.absolute,Uniform.Copy.written_all,Uniform.Copy.rendering]

/-- A fitting publication stays inside the original work strip. The only
moving heads are the source, which advances to one cell past its data, and
the fresh output, which advances from zero to the output length. -/
theorem publish_fixed_fence {x y : Config A Q I} {t H : ℕ}
    (run : FencedRun m (fun _ => -(H : ℤ)) (fun _ => (H : ℤ)) x t y)
    (stop : advance m y = none) (w : List Bool)
    (read : ∀ j : ℕ, decode ((y.tape src).view j) = w[j]?)
    (source_room : (y.tape src).pos + w.length ≤ (H : ℤ)) (output_room : w.length ≤ H) :
    ∃ z, FencedRun pub (fun _ => -(H : ℤ)) (fun _ => (H : ℤ))
        (active blank x) (t+1+w.length) z ∧
      advance pub z = none ∧ whole blank (w.map bit) (z.tape none) := by
  obtain ⟨z,all,halt,out⟩ := publish_run m src decode bit blank run.1 stop w read
  refine ⟨z,⟨all,?_⟩,halt,out⟩
  intro u hu v hv i
  by_cases early : u ≤ t
  · obtain ⟨old,pre,_⟩ := trace_split run.1 early
    rw [trace_endpoint_unique hv (lift_run m src decode bit blank pre)]
    cases i with
    | some j => exact run.2 u early old pre j
    | none =>
      change -(H : ℤ) ≤ 0 ∧ 0 ≤ (H : ℤ)
      omega
  · let k := u-(t+1)
    have bound : k ≤ w.length := by dsimp [k]; omega
    have start := (lift_run m src decode bit blank run.1).trans
      (.single (handoff m src decode bit blank y stop))
    have scan := copy_full m src decode bit blank y.tape w read k bound
    rw [copy_zero] at scan
    have total := start.trans scan
    rw [show t+1+k=u by dsimp [k]; omega] at total
    rw [trace_endpoint_unique hv total]
    cases i with
    | none =>
      change -(H : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ H
      omega
    | some j =>
      have before := run.2 t le_rfl y run.1 j
      dsimp only at before
      by_cases eq : j=src
      · subst j
        simp only [copying,deck,Function.update_self,Reset.atHead]
        omega
      · simpa only [copying,deck,Function.update_of_ne eq] using before

end StagingPublish

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingControl
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical controller with fixed stack-bottom coordinates

A faithful stack at a given bottom determines the entire physical tape.
Consequently every bounded controller segment has a unique physical start
and finish on the same bottom coordinates, even across a parked digit call.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingControl

open IntegerMultiplication

variable {A Q I : Type}

theorem faithful (bottom : I → ℤ) (s : I → List A) : SM.faithful s (tapes bottom s) := fun _ => rfl

theorem tapes_eq {s : I → List A} {T : I → TM.Tape (Option A)} {bottom : I → ℤ}
    (rep : SM.faithful s T) (h : ∀ j, (T j).pos+((s j).length : ℤ) = bottom j) : T = tapes bottom s := by
  funext j
  change (T j) = TM.Tape.mk _ _
  rw [TM.Tape.mk.injEq]
  exact ⟨by have := h j; omega, rep j⟩

/-- Each abstract step takes two physical transitions. The additive cell on
either side of the stack accommodates the compiler's intermediate state. -/
theorem segment {m : SM.Rule A Q I} {x y : SM.Config A Q I} {t H : ℕ}
    (run : Schoolbook.Segment m x t y H) (bottom : I → ℤ) :
    FencedRun (SM.toTM m) (fun i => bottom i-H-1) (fun i => bottom i+1)
      (physical bottom x) (2*t) (physical bottom y) := by
  obtain ⟨T,last,fixBottom,exec⟩ := simulateWithBottom run.run (tapes bottom x.stack) (faithful _ _)
  have eqT := tapes_eq last (bottom := bottom) (fun j => by
    rw [fixBottom]; change bottom j-((x.stack j).length : ℤ)+_ = _; omega)
  subst T
  refine ⟨exec,fun k hk z hz j => ?_⟩
  have f := stack_fence run.run (tapes bottom x.stack) (faithful _ _) j H
    (fun h tr => run.height h tr j) hk hz
  simpa only [tapes,tape,Int.sub_add_cancel] using f

theorem halt {m : SM.Rule A Q I} {x : SM.Config A Q I} (h : SM.advance m x = none) (B : I → ℤ) :
    TM.advance (SM.toTM m) (physical B x) = none :=
  SM.simulate_halt h (faithful _ _)

section Driver

open IntegerMultiplication.Code ChunkDispatch
open ChunkControl (Driver Phase)

variable (d : Driver)
local notation "cmd" => StagingOpen.cmd d

/-- Pause at a digit request on arbitrary physical tapes, before inspecting
or changing any of their cells. -/
theorem pause (pc : Prog.Pc (area cmd)) (T : Axis d → TM.Tape (Letter d)) :
    TM.advance (rule d) ⟨.inl (.digit,pc),T⟩ = none := rfl

theorem finished (B : Axis d → ℤ) (r : Reg Ltr) :
    TM.advance (rule d) (returned d B .emit r) = none :=
  halt (StagingOpen.halt d r) B

/-- Bounded stage blocks can be composed at their physical endpoints. -/
theorem block {x y : ChunkDispatch.Config cmd} {cost H : ℕ}
    (h : ∃ t ≤ cost, Schoolbook.Segment (StagingOpen.rule d) x t y H) (B : Axis d → ℤ) :
    ∃ u ≤ 2*cost, FencedRun (rule d) (fun i => B i-H-1) (fun i => B i+1)
      (physical B x) u (physical B y) := by
  obtain ⟨t,ht,run⟩ := h
  exact ⟨2*t,Nat.mul_le_mul_left 2 ht,segment run B⟩

/-- Physical layout of the shared request and reply buffer, whose top may
move because the two bit strings have different lengths. -/
theorem one_tape (B : Axis d → ℤ) (f : Phase) (b : ChunkPhases.Bundle) (s : List Ltr) :
    (entry d B f (StagingPhases.slot b s)).tape (StagingOpen.one d) =
      tape (B (StagingOpen.one d)) (s.map Sum.inl) := by
  change tape _ ((beginPhase cmd f _).stack (StagingOpen.one d)) = _
  rw [StagingOpen.begin_one]
  simp [StagingPhases.slot]

/-- Replacing register one supplies the exact input tapes for the collection
phase. Every parked register, including the return stack, stays unchanged. -/
theorem replace_reply (B : Axis d → ℤ) (b : ChunkPhases.Bundle) (query reply : List Ltr) :
    (entry d B .collect (StagingPhases.slot b reply)).tape =
      Function.update (entry d B .digit (StagingPhases.slot b query)).tape (StagingOpen.one d)
        (tape (B (StagingOpen.one d)) (reply.map Sum.inl)) := by
  funext j
  by_cases eq : j = StagingOpen.one d
  · subst j
    rw [Function.update_self,one_tape]
  · rw [Function.update_of_ne eq]
    cases j with
    | none => rfl
    | some k =>
      have hk : k.val ≠ 1 := fun h => eq (congrArg some (Subtype.ext h))
      change tape _ (((StagingPhases.slot b reply) k.val).map Sum.inl) =
        tape _ (((StagingPhases.slot b query) k.val).map Sum.inl)
      simp only [StagingPhases.slot,Function.update_of_ne hk]

theorem tape_loaded (s : List A) : tape (s.length : ℤ) s = TM.Tape.loaded none (s.map some) := by
  change TM.Tape.mk _ _ = TM.Tape.mk _ _
  rw [TM.Tape.mk.injEq]
  exact ⟨by omega,(SM.display_loaded s).symm⟩

theorem entry_input (s : List Ltr) :
    (entry d (initialBottom d s) .load (Schoolbook.raw s)).tape = fun j =>
      if j = ChunkDispatch.output cmd then TM.Tape.loaded none ((s.map Sum.inl).map some)
      else TM.Tape.loaded none [] := by
  funext j
  change tape _ ((beginPhase cmd .load (Schoolbook.raw s)).stack j) = _
  rw [begin_origin]
  by_cases h : j = ChunkDispatch.output cmd
  · simp only [SM.origin,h,ite_true, if_true,initialBottom]
    simpa only [List.length_map] using tape_loaded (s.map (Sum.inl (β := Prog.Ptr (area cmd))))
  · simp only [SM.origin,h,ite_false, if_false,initialBottom]
    exact tape_loaded []

theorem one_bottom (s : List Ltr) : initialBottom d s (StagingOpen.one d) = 0 := by
  simp [initialBottom,StagingOpen.one_ne_output]

end Driver

end StagingControl

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOuter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical loop around a staged digit call

Only the fixed controller runs between successive digit calls. Each call
receives the complete marked bank at the digit request and returns the same
bank with the reply in register one and every private tape restored. Both
stationary phase changes are charged at every digit pair.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits TM
open ChunkTask ChunkLoop ChunkPhases
open ChunkControl (Driver Phase)
open Schoolbook (raw)

variable {I D : Type} (d : Driver)

private theorem parked_eq (R : ℕ) {Q : Type} (x : Config (StagingControl.Letter d) Q (StagingControl.Axis d)) :
    StagingBank.parked StagingPorts.shelves (StagingPorts.frame id id (fun _ => rfl) R (fun _ => 0))
      (StagingPorts.marked R x.tape (fresh d (I:=I))) x = config d R x := by
  apply congrArg (Config.mk x.pc)
  funext j
  cases j with
  | inl k =>
    change StagingReset.markedTape R (StagingPorts.imageTape id 0 (x.tape k)) = _
    simp [StagingPorts.imageTape,StagingPorts.marked,StagingPorts.split]
  | inr k => rfl

private theorem parked_on (R : ℕ) {Q : Type} (x y : Config (StagingControl.Letter d) Q (StagingControl.Axis d)) :
    StagingBank.parked StagingPorts.shelves (StagingPorts.frame id id (fun _ => rfl) R (fun _ => 0))
      (StagingPorts.marked R x.tape (fresh d (I:=I))) y = config d R y := by
  trans StagingBank.parked StagingPorts.shelves (StagingPorts.frame id id (fun _ => rfl) R (fun _ => 0))
    (StagingPorts.marked R y.tape (fresh d)) y
  · apply congrArg (Config.mk y.pc)
    funext j
    cases j <;> rfl
  · exact parked_eq d R y

private theorem mounted_run {R : ℕ} {x y : Config _ (StagingControl.State d) (StagingControl.Axis d)} {t}
    (run : Trace (advance (StagingControl.rule d)) x t y) :
    Trace (advance (controller d (I:=I))) (config d R x) t (config d R y) := by
  have h := StagingBank.run StagingPorts.shelves (StagingPorts.markTrack id id)
    (StagingPorts.frame id id (fun _ => rfl) R (fun _ => 0))
    (StagingPorts.marked R x.tape (fresh d (I:=I))) (StagingControl.rule d) run
  simpa only [controller,parked_on] using h

theorem mounted_halt (R : ℕ) (x : Config _ (StagingControl.State d) (StagingControl.Axis d))
    (stop : advance (StagingControl.rule d) x = none) :
    advance (controller d (I:=I)) (config d R x) = none := by
  have h := StagingBank.halt StagingPorts.shelves (StagingPorts.markTrack id id)
    (StagingPorts.frame id id (fun _ => rfl) R (fun _ => 0))
    (StagingPorts.marked R x.tape (fresh d (I:=I))) (StagingControl.rule d) stop
  simpa only [controller,parked_eq] using h

private theorem bottom_range (C : ℕ) (p : Input) (j : StagingControl.Axis d) :
    let H := (C+34)*(p.n+1)
    let B := StagingControl.initialBottom d (input p) j
    (-(radius C p.n : ℤ) ≤ B-H-1) ∧ B+1 ≤ radius C p.n := by
  have hs := input_length p
  have big : (C+34)*(p.n+1)+32*(p.n+1)+1 ≤ radius C p.n := by
    unfold radius
    nlinarith
  dsimp only [StagingControl.initialBottom]
  split <;> omega

theorem control_block (C : ℕ) (p : Input) {x y : ChunkDispatch.Config (StagingOpen.cmd d)}
    {cost : ℕ} (h : StagingBlocks.Block d x y cost ((C+34)*(p.n+1))) :
    let B := StagingControl.initialBottom d (input p)
    let R := radius C p.n
    ∃ t ≤ 2*cost, FencedRun (controller d (I:=I)) (fun _ => -(R : ℤ)) (fun _ => R)
      (config d R (StagingControl.physical B x)) t (config d R (StagingControl.physical B y)) := by
  obtain ⟨t,ht,run⟩ := StagingControl.block d h (StagingControl.initialBottom d (input p))
  refine ⟨t,ht,mounted_run d run.1,fun u hu z hz j => ?_⟩
  obtain ⟨w,hw,_⟩ := trace_split run.1 hu
  rw [trace_endpoint_unique hz (mounted_run d hw)]
  cases j with
  | inl j =>
    have hh := run.2 u hu w hw j
    have bounds := bottom_range d C p j
    exact ⟨bounds.1.trans hh.1,hh.2.trans bounds.2⟩
  | inr j =>
    change -(radius C p.n : ℤ) ≤ 0 ∧ 0 ≤ (radius C p.n : ℤ)
    omega

variable (C : ℕ) (m : Operands → Word) (p : Input)

theorem final_register (result : List Ltr) :
    (final (D:=D) (I:=I) d C p result).tape (.inl (ChunkDispatch.output (StagingOpen.cmd d))) =
      StagingReset.markedTape (radius C p.n)
        (StagingControl.tape ((input p).length : ℤ) (result.map Sum.inl)) := by
  change StagingReset.markedTape _
    (StagingControl.tape (StagingControl.initialBottom d (input p) _) _) = _
  simp only [StagingControl.initialBottom,ite_true, if_true]
  rfl

/-- All parked shelves fit the digit-stage fence already at the moment the
query is exposed, independently of the digit program's resource bounds. -/
theorem request_heads (i : ℕ) (hi : i < p.count) (j : StagingControl.Axis d) :
    let B := StagingControl.initialBottom d (input p)
    let shelves := (StagingControl.entry d B .digit
      (StagingPhases.slot (p.bundle m i) (StagingPhases.request (digitQuery m p i)))).tape
    (-(radius C p.n : ℤ) ≤ (shelves j).pos) ∧ (shelves j).pos ≤ radius C p.n := by
  let regs := StagingPhases.slot (p.bundle m i) (StagingPhases.request (digitQuery m p i))
  let x := ChunkDispatch.beginPhase (StagingOpen.cmd d) .digit regs
  have h : (x.stack j).length ≤ 32*(p.n+1) :=
    ChunkDispatch.begin_height _ _ _ _ (StagingPhases.request_height m p i hi.le) j
  have hh : 32*(p.n+1) ≤ (C+34)*(p.n+1) := Nat.mul_le_mul_right _ (by omega)
  have bounds := bottom_range d C p j
  change -(radius C p.n : ℤ) ≤ StagingControl.initialBottom d (input p) j-((x.stack j).length : ℤ) ∧
    StagingControl.initialBottom d (input p) j-((x.stack j).length : ℤ) ≤ radius C p.n
  dsimp only at bounds
  omega

/-- Execute the fixed controller to completion, including every digit call,
with a single absolute radius for all phases and all digit pairs. -/
theorem outer (digit : Rule (Letter d) D (Axis d I)) (beginDigit : D) {T : ℕ} {result : List Ltr}
    (ctl : StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p result)
    (width : ∀ i < p.count, (digitReply m p i).length = 2*p.u)
    (call : ∀ i < p.count, Call d C m p digit beginDigit T i) :
    let g := driver d digit beginDigit
    let R := radius C p.n
    ∃ t ≤ (p.count+1)*(6*(C*(p.n+1))+T+8),
      FencedRun g.rule (fun _ => -(R : ℤ)) (fun _ => R) (initial d C p) t (final d C p result) ∧
      advance g.rule (final d C p result) = none := by
  classical
  let g := driver d digit beginDigit
  let R := radius C p.n
  let B := C*(p.n+1)
  let row i := atEntry (I:=I) d C p .test (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p i))
  let endPC (i : ℕ) := if h : i < p.count then (call i h).choose else beginDigit
  let got (i : ℕ) : Config (Letter d) D (Axis d I) := ⟨endPC i,(reply d C m p i).tape⟩
  have digit_runs (i : ℕ) (hi : i < p.count) :
      ∃ t ≤ T, FencedRun g.digit (fun _ => -(R : ℤ)) (fun _ => R)
        ⟨g.start,(request d C m p i).tape⟩ t (got i) ∧ advance g.digit (got i) = none := by
    simpa only [g,driver,R,got,endPC,dite_eq_left hi] using (call i hi).choose_spec
  obtain ⟨t,ht,run,stop⟩ := g.run_fenced row (request d C m p) got p.count
    (control_block d C p (StagingBlocks.launch d ctl))
    (fun i hi => control_block d C p (StagingBlocks.offer d ctl i hi))
    (fun i _ => ⟨mounted_halt d R _ (StagingControl.pause d _ _), rfl⟩) digit_runs
    (fun i hi => control_block d C p (StagingBlocks.recover d ctl i hi (width i hi)))
    (control_block d C p (StagingBlocks.complete d ctl))
    (mounted_halt d R _ (StagingControl.finished d _ _)) rfl
  refine ⟨t,ht.trans ?_,run,stop⟩
  change 2*(B+1)+p.count*(2*(2*B+2)+T+2*(B+1)+2)+2*(2*B+1) ≤
    (p.count+1)*(6*B+T+8)
  rw [Nat.add_mul]
  rw [show 2*(2*B+2)+T+2*(B+1)+2 = 6*B+T+8 by omega]
  omega

end StagingOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOuterOutput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal output from the complete staged chunk controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingOuterOutput

open IntegerMultiplication TM Code Bits ChunkTask ChunkLoop ChunkPhases
open ChunkControl (Driver)
open StagingOuter (Axis Letter)

variable {I D : Type} (d : Driver)

/-- Register zero is positioned at its first product bit. The absolute
location and all three spatial marks are immaterial to the sequential read. -/
theorem final_read (C : ℕ) (p : Input) (w : Word) (j : ℕ) :
    decode d (((StagingOuter.final (I:=I) (D:=D) d C p (w.map Ltr.bit)).tape (source d)).view j)
      = w[j]? := by
  change (match ((w.map Ltr.bit).map (Sum.inl (β:=Prog.Ptr (ChunkDispatch.area (StagingOpen.cmd d)))))[j]? with
    | some (.inl (.bit b)) => some b
    | _ => none) = _
  simp only [List.getElem?_map]
  cases w[j]? <;> rfl

end StagingOuterOutput

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingReach
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Publishing at the same radius as the digit workspace

The source stream ends at the bottom of the controller's original input
register. Both this address and the end of the fresh output word fit inside
the radius used for resetting the digit tapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingOuterOutput

open IntegerMultiplication TM Code Bits ChunkTask ChunkLoop ChunkPhases
open ChunkControl (Driver)
open StagingOuter (Axis Letter)

variable {I D : Type} (d : Driver)

theorem final_source_pos (C : ℕ) (p : Input) (w : Word) :
    ((StagingOuter.final (I:=I) (D:=D) d C p (w.map Ltr.bit)).tape (source d)).pos =
      ((input p).length : ℤ) - w.length := by
  rw [source,StagingOuter.final_register]
  simp [StagingReset.markedTape,StagingControl.tape]

theorem source_room (C : ℕ) (p : Input) (w : Word) :
    ((StagingOuter.final (I:=I) (D:=D) d C p (w.map Ltr.bit)).tape (source d)).pos +
      w.length ≤ (StagingOuter.radius C p.n : ℤ) := by
  rw [final_source_pos,sub_add_cancel]
  exact_mod_cast (input_length p).trans (Nat.mul_le_mul_right (p.n+1)
    (show 32 ≤ 4*(C+50) by omega))

theorem output_room (C : ℕ) (p : Input) (w : Word) (hw : w.length = 2*p.n) :
    w.length ≤ StagingOuter.radius C p.n := by
  rw [hw]
  exact Nat.mul_le_mul (show 2 ≤ 4*(C+50) by omega) (Nat.le_succ _)

/-- The clean publication phase fits exactly the radius used throughout the
staged digit loop, including the two heads' positions after the final bit. -/
theorem run_fixed_radius [DecidableEq I] (C : ℕ) (m : Operands → Word) (p : Input)
    (w : Word) (hw : w.length = 2*p.n)
    (digit : Rule (Letter d) D (Axis d I)) (start : D) {T : ℕ}
    (ctl : StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p (w.map Ltr.bit))
    (width : ∀ i < p.count, (digitReply m p i).length = 2*p.u)
    (call : ∀ i < p.count, StagingOuter.Call d C m p digit start T i) :
    let R := StagingOuter.radius C p.n
    ∃ t ≤ (p.count+1)*(6*(C*(p.n+1))+T+8)+1+w.length, ∃ z,
      FencedRun (rule d digit start) (fun _ => -(R : ℤ)) (fun _ => (R : ℤ))
        (initial d C p) t z ∧
      advance (rule d digit start) z = none ∧ whole (blank d) (w.map (bit d)) (z.tape none) := by
  obtain ⟨t,ht,run,stop⟩ := StagingOuter.outer d C m p digit start ctl width call
  obtain ⟨z,tr,halt,out⟩ := StagingPublish.publish_fixed_fence _ (source d) (decode d) (bit d) (blank d)
    run stop w (final_read d C p w) (source_room d C p w) (output_room C p w hw)
  exact ⟨_,by omega,z,tr,halt,out⟩

end StagingOuterOutput

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingProtection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An unconditional outer space bound for staged candidate attempts

The fixed rule guards all transitions, including digit calls and publication.
The shadow of its designated raw output has no outer fence symbols, even on
the unused cells outside the answer. Both protections operate in parallel with
the attempted transition and add no steps to a successful run.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingProtection

open IntegerMultiplication TM Code Bits
open StagingOuter (Axis Letter)
open ChunkControl (Driver)
open ChunkTask ChunkLoop ChunkPhases

noncomputable section

variable {I D : Type} (d : Driver)

variable [DecidableEq I] [Finite I]

attribute [local instance] OAI.Computability.NearSquareRoot.StagingProtection.axisFintype
omit [DecidableEq I] [Finite I] in
theorem unmarked_pos (C n : ℕ) (s : List Ltr) (i : Option (Axis d I)) :
    ((unmarked (D:=D) d C n s).tape i).pos = 0 := by
  cases i with
  | none => rfl
  | some j =>
    cases j with
    | inl j =>
      change (((StagingControl.entry d (StagingControl.initialBottom d s) .load (Schoolbook.raw s)).tape j)).pos = 0
      rw [StagingControl.entry_input]
      dsimp only
      split <;> rfl
    | inr => rfl

omit [DecidableEq I] [Finite I] in
/-- The shadow tape is initially entirely blank, including the two guard
addresses. -/
theorem initial_output (C n : ℕ) (s : List Ltr) :
    ((initial (I:=I) (D:=D) d C n s).tape none) = Tape.loaded (blank d) [] := by
  change Tape.mk _ _ = Tape.mk _ _
  congr 1
  funext p
  cases p <;> rfl

/-- Every prefix of every attempted program stays within the same radius.
The program need not terminate or satisfy a functional specification. -/
theorem prefix_within (C n : ℕ) (s : List Ltr) (digit : Rule (Letter d) D (Axis d I)) (start : D)
    {u : ℕ} {z} (h : Trace (advance (rule d digit start)) (initial d C n s) u z)
    (i : Tapes d I) : -(Rpub C n : ℤ) ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ Rpub C n := by
  let x := unmarked (D:=D) (I:=I) d C n s
  let lo := ChunkGuard.left (J:=Option (Axis d I)) (Rpub C n)
  let hi := ChunkGuard.right (J:=Option (Axis d I)) (Rpub C n)
  let m := StagingOuterOutput.rule d digit start
  have hx : Uniform.Fence.within lo hi x := by
    intro i
    simp [x,unmarked_pos,lo,hi,ChunkGuard.left,ChunkGuard.right]
  obtain ⟨y,hy,rfl⟩ := ChunkWhole.Mirror.reflect (clean d) none (Uniform.Fence.guard m) h
  obtain ⟨v,tag,hv,rfl⟩ := Uniform.Fence.trace_within m lo hi hx hy
  cases i with
  | none => exact hv none
  | some j => exact hv j

/-- A halting attempt with a clear abort flag reflects an entire halting
execution of the underlying staged rule, at precisely the same step count. -/
theorem reflect_success (C n : ℕ) (s : List Ltr) (digit : Rule (Letter d) D (Axis d I))
    (start : D) {t : ℕ} {y}
    (run : Trace (advance (rule d digit start)) (initial d C n s) t y)
    (ok : y.pc.1 = false) (halt : advance (rule d digit start) y = none) :
    let lo := ChunkGuard.left (J:=Option (Axis d I)) (Rpub C n)
    let hi := ChunkGuard.right (J:=Option (Axis d I)) (Rpub C n)
    ∃ z, y = ChunkWhole.Mirror.pack (clean d) none (Uniform.Fence.marked lo hi false z) ∧
      FencedRun (StagingOuterOutput.rule d digit start) lo hi (unmarked d C n s) t z ∧
      advance (StagingOuterOutput.rule d digit start) z = none := by
  let m := StagingOuterOutput.rule d digit start
  let lo := ChunkGuard.left (J:=Option (Axis d I)) (Rpub C n)
  let hi := ChunkGuard.right (J:=Option (Axis d I)) (Rpub C n)
  dsimp only
  have hx : Uniform.Fence.within lo hi (unmarked (D:=D) d C n s) := by
    intro i
    simp [unmarked_pos,lo,hi,ChunkGuard.left,ChunkGuard.right]
  obtain ⟨y,hy,rfl⟩ := ChunkWhole.Mirror.reflect (clean d) none (Uniform.Fence.guard m) run
  have stopped : advance (Uniform.Fence.guard m) y = none := by
    simpa only [rule,ChunkWhole.Mirror.advance_pack,Option.map_eq_none_iff,m] using halt
  obtain ⟨z,rfl,exec,stop⟩ := Uniform.Fence.reflect_halt m lo hi hx hy ok stopped
  refine ⟨z,rfl,⟨exec,?_⟩,stop⟩
  intro u hu v hv i
  obtain ⟨mid,head,tail⟩ := trace_split hy hu
  obtain ⟨orig,flag,inside,rfl⟩ := Uniform.Fence.trace_within m lo hi hx head
  have hflag := (Uniform.Fence.reflect_trace m lo hi inside tail rfl).1
  subst flag
  obtain ⟨_,orig',inside',_,pre⟩ := Uniform.Fence.reflect_trace m lo hi hx head rfl
  rw [trace_endpoint_unique hv pre]
  exact inside' i

/-- A successful fitting run takes the same number of transitions, returns
with its abort flag clear and leaves an exact complete word on the clean tape. -/
theorem success (C : ℕ) (p : Input) (w : Word)
    (digit : Rule (Letter d) D (Axis d I)) (start : D) {t : ℕ} {z}
    (tr : FencedRun (StagingOuterOutput.rule d digit start)
      (fun _ => -(StagingOuter.radius C p.n : ℤ))
      (fun _ => (StagingOuter.radius C p.n : ℤ))
      (StagingOuterOutput.initial d C p) t z)
    (halt : advance (StagingOuterOutput.rule d digit start) z = none)
    (out : whole (StagingOuterOutput.blank d) (w.map (StagingOuterOutput.bit d)) (z.tape none)) :
    ∃ y, Trace (advance (rule d digit start)) (initial d C p.n (input p)) t y ∧
      advance (rule d digit start) y = none ∧ y.pc.1 = false ∧
      whole (blank d) (w.map (bit d)) (y.tape none) := by
  let m := StagingOuterOutput.rule d digit start
  let lo := ChunkGuard.left (J:=Option (Axis d I)) (Rpub C p.n)
  let hi := ChunkGuard.right (J:=Option (Axis d I)) (Rpub C p.n)
  have fits {u v} (hu : u ≤ t) (hv : Trace (advance m) (StagingOuterOutput.initial d C p) u v) :
      Uniform.Fence.within lo hi v := by
    exact tr.2 u hu v hv
  let marked := Uniform.Fence.marked lo hi false z
  have guarded := Uniform.Fence.trace_marked m lo hi tr.1 fits
  have stopped : advance (Uniform.Fence.guard m) marked = none := by
    simp only [marked,Uniform.Fence.advance_marked m lo hi z (fits le_rfl tr.1),halt,Option.map_none,m]
  let plain := Uniform.FenceInit.plain (A:=Letter d)
  have result := ChunkWhole.Mirror.whole plain (StagingOuterOutput.blank d)
    (w.map (StagingOuterOutput.bit d)) (marked.tape none) out
  refine ⟨_,ChunkWhole.Mirror.run (clean d) none (Uniform.Fence.guard m) guarded,?_,rfl,?_⟩
  · rw [rule,ChunkWhole.Mirror.advance_pack,stopped]
    rfl
  · change whole (plain (StagingOuterOutput.blank d)) (w.map (fun b => plain (StagingOuterOutput.bit d b)))
      (ChunkWhole.Mirror.tape (fun a => plain a.1) (marked.tape none))
    simpa only [List.map_map,Function.comp_def] using result

/-- The guarded, mirrored program implements a promised successful staged call
on a count-independent finite number of tapes. -/
theorem run (C : ℕ) (m : Operands → Word) (p : Input) (w : Word) (hw : w.length = 2*p.n)
    (digit : Rule (Letter d) D (Axis d I)) (start : D) {T : ℕ}
    (ctl : StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p (w.map Ltr.bit))
    (width : ∀ i < p.count, (digitReply m p i).length = 2*p.u)
    (call : ∀ i < p.count, StagingOuter.Call d C m p digit start T i) :
    ∃ t ≤ (p.count+1)*(6*(C*(p.n+1))+T+8)+1+2*p.n, ∃ z,
      Trace (advance (rule d digit start)) (initial d C p.n (input p)) t z ∧
      advance (rule d digit start) z = none ∧ z.pc.1 = false ∧
      whole (blank d) (w.map (bit d)) (z.tape none) := by
  obtain ⟨t,ht,z,tr,halt,out⟩ := StagingOuterOutput.run_fixed_radius d C m p w hw digit start ctl width call
  exact ⟨t,by omega,success d C p w digit start tr halt out⟩

end
end StagingProtection

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFailure
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The first overflowing digit call in the physical controller

Each canonical digit request either returns its correct tapes inside the
fence or has an actual machine prefix reaching an exterior cell. Successful
earlier requests give a physical path to the first overflowing request.
A successful guarded halt therefore certifies all its digit calls.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingFailure

open IntegerMultiplication TM

variable {A Q I : Type}

theorem no_overflow_of_fenced_halt {m : Rule A Q I} {R : ℕ} {x y t}
    (h : FencedRun m (fun _ => -(R : ℤ)) (fun _ => R) x t y) (stop : advance m y = none) :
    ¬ Overflow m R x := by
  rintro ⟨k,z,j,run,bad⟩
  have hk := Uniform.before_halt h.1 stop run
  have bounds := h.2 k hk z run j
  exact bad.elim (not_lt_of_ge bounds.1) (not_lt_of_ge bounds.2)

theorem publish_overflow [DecidableEq I] (m : Rule A Q I) (src : I) (decode : A → Option Bool)
    (bit : Bool → A) (blank : A) {R x} (h : Overflow m R x) :
    Overflow (StagingPublish.rule m src decode bit) R (StagingPublish.active blank x) := by
  obtain ⟨k,z,j,run,bad⟩ := h
  exact ⟨k,StagingPublish.active blank z,some j,StagingPublish.lift_run m src decode bit blank run,bad⟩

section Cycle

variable {C D : Type} (g : StagingCycle.Driver A C D I)

/-- Propagate an actual digit prefix through the prior successful calls and
both physical controller phases. No time bound on the failed call is used. -/
theorem first_overflow (R n : ℕ) (init : Config A C I) (row ready : ℕ → Config A C I)
    (reply : ℕ → I → Tape A) (Good : ℕ → Prop)
    (launch : ∃ t, Trace (advance g.controller) init t (row 0))
    (offer : ∀ i < n, ∃ t, Trace (advance g.controller) (row i) t (ready i))
    (pause : ∀ i < n, advance g.controller (ready i) = none ∧ g.paused (ready i).pc = true)
    (success : ∀ i < n, Good i → ∃ q t, Trace (advance g.digit)
      ⟨g.start,(ready i).tape⟩ t ⟨q,reply i⟩ ∧ advance g.digit ⟨q,reply i⟩ = none)
    (recover : ∀ i < n, ∃ t, Trace (advance g.controller) ⟨g.resume,reply i⟩ t (row (i+1)))
    (failure : ∀ i < n, ¬ Good i → Overflow g.digit R ⟨g.start,(ready i).tape⟩) :
    (∀ i < n, Good i) ∨ Overflow g.rule R (StagingCycle.controller init) := by
  classical
  by_cases allGood : ∀ i < n, Good i
  · exact .inl allGood
  right
  push Not at allGood
  let k := Nat.find allGood
  have first := Nat.find_spec allGood
  change k < n ∧ ¬ Good k at first
  have reachable (i : ℕ) (hi : i ≤ k) :
      ∃ t, Trace (advance g.rule) (StagingCycle.controller init) t (StagingCycle.controller (row i)) := by
    induction i with
    | zero =>
      obtain ⟨t,tr⟩ := launch
      exact ⟨t,g.controller_trace tr⟩
    | succ i ih =>
      have hlt : i < k := hi
      have hin := hlt.trans first.1
      obtain ⟨_,path⟩ := ih hlt.le
      obtain ⟨_,out⟩ := offer i hin
      obtain ⟨stop,ok⟩ := pause i hin
      have good : Good i := by
        by_contra bad
        exact Nat.find_min allGood hlt ⟨hin,bad⟩
      obtain ⟨q,_,call,done⟩ := success i hin good
      obtain ⟨_,back⟩ := recover i hin
      exact ⟨_,(((((path.trans (g.controller_trace out)).trans (.single (g.enter _ stop ok))).trans
        (g.digit_trace call)).trans (.single (g.leave _ done))).trans (g.controller_trace back))⟩
  obtain ⟨_,path⟩ := reachable k le_rfl
  obtain ⟨_,out⟩ := offer k first.1
  obtain ⟨stop,ok⟩ := pause k first.1
  obtain ⟨t,z,j,badpath,exterior⟩ := failure k first.1 first.2
  exact ⟨_,StagingCycle.digit z,j,(((path.trans (g.controller_trace out)).trans
    (.single (g.enter _ stop ok))).trans (g.digit_trace badpath)),exterior⟩

end Cycle

open Code Bits ChunkTask ChunkLoop ChunkPhases StagingOuter
open ChunkControl (Driver)

variable {D : Type} (d : Driver) (C : ℕ) (m : Operands → Word) (p : Input)
    (digit : Rule (Letter d) D (Axis d I)) (start : D)

/-- Either every requested digit call has its specified physical result, or
some head of the outer machine actually crosses the common fence. -/
theorem all_calls_or_overflow {T : ℕ} {result : List Ltr}
    (ctl : StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p result)
    (width : ∀ i < p.count, (digitReply m p i).length = 2*p.u)
    (compare : ∀ i < p.count, Call d C m p digit start T i ∨ BadCall d C m p digit start i) :
    (∀ i < p.count, Call d C m p digit start T i) ∨
      Overflow (driver d digit start).rule (radius C p.n) (initial d C p) := by
  let row i := atEntry (I:=I) d C p .test (Schoolbook.raw (record m p i))
  let g := driver d digit start
  apply first_overflow g (radius C p.n) p.count _ row (request d C m p) (fun i => (reply d C m p i).tape)
  · obtain ⟨t,_,h⟩ := control_block (I:=I) d C p (StagingBlocks.launch d ctl)
    exact ⟨t,h.1⟩
  · intro i hi
    obtain ⟨t,_,h⟩ := control_block (I:=I) d C p (StagingBlocks.offer d ctl i hi)
    exact ⟨t,h.1⟩
  · intro i _
    exact ⟨mounted_halt d _ _ (StagingControl.pause d _ _),rfl⟩
  · intro i _ h
    obtain ⟨q,t,_,run,stop⟩ := h
    exact ⟨q,t,run.1,stop⟩
  · intro i hi
    obtain ⟨t,_,h⟩ := control_block (I:=I) d C p (StagingBlocks.recover d ctl i hi (width i hi))
    exact ⟨t,h.1⟩
  · intro i hi h
    exact (compare i hi).resolve_left h

/-- A protected clear-flag halt forces every digit pair to have returned
its specified result, at every split and for every candidate space bound. -/
theorem calls_of_protected_halt [Finite I] [DecidableEq I] {T t : ℕ} {result : List Ltr} {y}
    (ctl : StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p result)
    (width : ∀ i < p.count, (digitReply m p i).length = 2*p.u)
    (compare : ∀ i < p.count, Call d C m p digit start T i ∨ BadCall d C m p digit start i)
    (run : Trace (advance (StagingProtection.rule d digit start)) (StagingProtection.initial d C p.n (input p)) t y)
    (stop : advance (StagingProtection.rule d digit start) y = none) (ok : y.pc.1 = false) :
    ∀ i < p.count, Call d C m p digit start T i := by
  refine (all_calls_or_overflow d C m p digit start ctl width compare).resolve_right ?_
  intro bad
  have publishedBad := publish_overflow _ (StagingOuterOutput.source d) (StagingOuterOutput.decode d)
    (StagingOuterOutput.bit d) (StagingOuterOutput.blank d) bad
  obtain ⟨z,_,good,halt⟩ := StagingProtection.reflect_success d C p.n (input p) digit start run ok stop
  exact no_overflow_of_fenced_halt good halt publishedBad

/-- The actual output of every protected halting success is the specified
word, including when the candidate's a priori space estimate exceeds the
installed fence. -/
theorem protected_output [Finite I] [DecidableEq I] {T t : ℕ} {w : Word} {y}
    (size : w.length = 2*p.n)
    (ctl : StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p (w.map Ltr.bit))
    (width : ∀ i < p.count, (digitReply m p i).length = 2*p.u)
    (compare : ∀ i < p.count, Call d C m p digit start T i ∨ BadCall d C m p digit start i)
    (run : Trace (advance (StagingProtection.rule d digit start)) (StagingProtection.initial d C p.n (input p)) t y)
    (stop : advance (StagingProtection.rule d digit start) y = none) (ok : y.pc.1 = false) :
    whole (StagingProtection.blank d) (w.map (StagingProtection.bit d)) (y.tape none) := by
  have allGood := calls_of_protected_halt d C m p digit start ctl width compare run stop ok
  obtain ⟨_,_,z,exec,done,_,out⟩ :=
    StagingProtection.run d C m p w size digit start ctl width allGood
  obtain ⟨_,rfl⟩ := halting_trace_unique run stop exec done
  exact out

end StagingFailure

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFailureDigit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A short multiplication either returns its true answer or crosses a fence -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingDigit

open IntegerMultiplication TM CommonAlphabet CommonAlphabet.Pipeline StagingPorts Bits

variable {J I Q X : Type} [DecidableEq J] [DecidableEq X] [Fintype I]

theorem run_or_overflow (one : J) (e : Encoding X) (s : X) (hmark : ∀ a, s ≠ e.embed a)
    (m : Rule Public.Letter Q (Index I)) (q : Q) (shelf : J → Tape X)
    (x y ans : Word) {u t R : ℕ} {z : Config Public.Letter Q (Index I)}
    (hx : x.length = u) (hy : y.length = u)
    (hist : Trace (advance m) ⟨q,publicLoad x y⟩ t z) (halt : advance m z = none)
    (result : z.tape (.inl true) = Tape.loaded none (ans.map Public.bit))
    (hquery : shelf one = StagingOffer.queryTape e u x y)
    (guard : 6*u+7 ≤ R)
    (hs : ∀ j, -(R:ℤ) ≤ (shelf j).pos ∧ (shelf j).pos ≤ R) :
    let bank := StagingOffer.blankBank (I:=I) e
    let answer := imageTape e.embed (-(2*u:ℤ)) (Tape.loaded none (ans.map Public.bit))
    let prog := rule one e s hmark m q
    let done : Config _ (PC Q I) _ := ⟨stop,marked R (Function.update shelf one answer) bank⟩
    (∃ n ≤ 4*u+t+5*R+11,
      FencedRun prog (fun _ => -(R:ℤ)) (fun _ => (R:ℤ)) ⟨start,marked R shelf bank⟩ n done ∧
      advance prog done = none ) ∨
    ∃ k z j, Trace (advance prog) ⟨start,marked R shelf bank⟩ k z ∧
      ((z.tape j).pos < -(R:ℤ) ∨ (R:ℤ) < (z.tape j).pos) := by
  classical
  let offer := StagingOffer.rule (I:=I) one e s hmark
  let core := StagingCall.rule one e m
  let clear := StagingPrivate.working_rule J I (e.embed none)
  let mid := TapeSequence.rule offer core q
  let blank := StagingOffer.blankBank (I:=I) e
  let reply := imageTape e.embed (-(2*u:ℤ)) (Tape.loaded none (ans.map Public.bit))
  let store := Function.update shelf one reply
  obtain ⟨prep,hprep⟩ := StagingOffer.run (I:=I) one e s hmark shelf hx hy hquery guard hs
  let first := marked R (Function.update shelf one (StagingOffer.replyTape e u))
    (StagingOffer.privateBankInput (I:=I) e x y)
  let last := marked R store (active e z.tape)
  obtain ⟨call,hcall⟩ := StagingCall.raw one e m q R (-(2*u:ℤ)) shelf x y ans hist halt result
  rw [← StagingOffer.output_eq_call (I:=I) one e R u shelf x y] at call
  change Trace (advance core) ⟨q,first⟩ t ⟨z.pc,last⟩ at call
  by_cases bounded : ∀ v ≤ t, ∀ w, Trace (advance core) ⟨q,first⟩ v w → ∀ j,
      -(R:ℤ) ≤ (w.tape j).pos ∧ (w.tape j).pos ≤ R
  · left
    have confined : FencedRun core (fun _ => -(R:ℤ)) (fun _ => (R:ℤ))
        ⟨q,first⟩ t ⟨z.pc,last⟩ := ⟨call,bounded⟩
    have merged := TapeSequence.run_fenced offer core q prep hprep confined
    have hmerged := (TapeSequence.run offer core q prep.1 hprep call hcall).2
    have hp (i : Option I) : -(R:ℤ) ≤ (active e z.tape i).pos ∧ (active e z.tape i).pos ≤ R :=
      bounded t le_rfl _ call (.inr i)
    have hout (i : Option I) (a : ℤ) (ha : a < -(R:ℤ) ∨ (R:ℤ) < a) :
        (active e z.tape i).absolute a = e.embed none := by
      have eq := StagingReset.outside_eq_of_confined core R call (fun hv ht => bounded _ hv _ ht)
        (.inr i) a ha
      change (StagingReset.markedTape R (active e z.tape i)).absolute a =
        (StagingReset.markedTape R (StagingOffer.privateBankInput e x y i)).absolute a at eq
      rw [StagingReset.markedTape_absolute,StagingReset.markedTape_absolute] at eq
      have h := congrArg (fun b : StagingReset.Symbol X => b.1.1) eq
      change (active e z.tape i).absolute a = (StagingOffer.privateBankInput e x y i).absolute a at h
      rw [h,StagingOffer.privateBankInput_active]
      cases i with
      | none =>
        have empty := StagingPrivate.loaded_outside (rawWord x y) (by simp [rawWord,hx,hy]; omega : (rawWord x y).length ≤ R) a ha
        simpa [active,imageTape,Tape.absolute,publicLoad,Pipeline.store] using congrArg e.embed empty
      | some i =>
        have empty := StagingPrivate.loaded_outside [] (Nat.zero_le R) a ha
        simpa [active,imageTape,Tape.absolute,publicLoad,Pipeline.store] using congrArg e.embed empty
    obtain ⟨k,hk,wipe,hwipe,freeze⟩ :=
      StagingPrivate.reset (e.embed none) R store (active e z.tape) hp hout
    have hf : FencedRun clear (fun _ => -(R:ℤ)) (fun _ => (R:ℤ))
        ⟨(fun _ => Reset.Phase.seekLeft),marked R store (active e z.tape)⟩ k
        ⟨(fun _ => Reset.Phase.done),marked R store blank⟩ := by
      refine ⟨wipe,?_⟩
      intro i hi z cut j
      obtain ⟨unchanged,confined⟩ := freeze hi cut
      rcases j with j|j
      · rw [unchanged]
        change -(R:ℤ) ≤ (store j).pos ∧ (store j).pos ≤ R
        by_cases eq : j=one
        · subst j
          simp only [store,Function.update_self]
          change -(R:ℤ) ≤ -(2*u:ℤ)+0 ∧ -(2*u:ℤ)+0 ≤ (R:ℤ)
          omega
        · simpa only [store,Function.update_of_ne eq] using hs j
      · exact confined j
    have all := TapeSequence.run_fenced mid clear (fun _ => .seekLeft) merged hmerged hf
    have stopped := (TapeSequence.run mid clear (fun _ => .seekLeft) merged.1 hmerged hf.1 hwipe).2
    refine ⟨_,?_,all,stopped⟩
    omega
  · right
    push Not at bounded
    obtain ⟨v,hv,w,cut,j,esc⟩ := bounded
    have partialRun := ((TapeSequence.first_trace offer core q prep.1).trans
      (.single (TapeSequence.handoff offer core q hprep))).trans (TapeSequence.second_trace offer core q cut)
    have full := TapeSequence.first_trace mid clear (fun _ => .seekLeft) partialRun
    refine ⟨_,_,j,full,?_⟩
    change (w.tape j).pos < -(R:ℤ) ∨ (R:ℤ) < (w.tape j).pos
    omega

end StagingDigit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingLetters
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Controller representations of the public digit ports

The controller's tree-node letter serves as the temporary sentinel. Its bit
and separator letters store the digit query directly. A returned public bit
stream is already the raw stack expected by the collection phase.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingLetters

open IntegerMultiplication TM Code Bits
open CommonAlphabet CommonAlphabet.Pipeline StagingPorts
open ChunkControl (Driver)
open ChunkTask (Input)
open ChunkLoop (Operands)
open ChunkPhases (digitQuery)

variable (d : Driver)

private theorem display_tape {A : Type} (s : List A) :
    StagingControl.tape 0 s = StagingCopy.atPos none (-(s.length : ℤ)) (s.map some) := by
  change Tape.mk _ _ = Tape.mk _ _
  rw [Tape.mk.injEq]
  exact ⟨zero_sub _,(SM.display_loaded s).symm⟩

private theorem request_word (x y : Word) :
    (((StagingPhases.request (x,y)).map (Sum.inl (β:=Prog.Ptr (ChunkDispatch.area (StagingOpen.cmd d))))).map some) =
      (rawWord x y).map (encoding d).embed := by
  simp [StagingPhases.request,rawWord,List.map_map,Function.comp_def]

/-- The actual staged register contains the public input word at the top address
specified by the offer machine. -/
theorem query (B : StagingControl.Axis d → ℤ) (hB : B (StagingOpen.one d) = 0)
    (m : Operands → Word) (p : Input) (t : ℕ) :
    (StagingControl.entry d B .digit
      (StagingPhases.slot (p.bundle m t) (StagingPhases.request (digitQuery m p t)))).tape
        (StagingOpen.one d) =
    StagingOffer.queryTape (encoding d) p.u (digitQuery m p t).1 (digitQuery m p t).2 := by
  have width := p.query_width m t
  change (digitQuery m p t).1.length = p.u ∧ (digitQuery m p t).2.length = p.u at width
  rw [StagingControl.one_tape,hB,display_tape,StagingOffer.queryTape,StagingOffer.encoded_word,
    embed_blank,request_word]
  congr 1
  simp [StagingPhases.request,width.1,width.2]
  omega

/-- The public output tape equals the collection phase's register, including
its physical head coordinate and its infinite blank exterior. -/
theorem reply (B : StagingControl.Axis d → ℤ) (hB : B (StagingOpen.one d) = 0)
    (m : Operands → Word) (p : Input) (t : ℕ) (ans : Word) (hans : ans.length = 2*p.u) :
    (StagingControl.entry d B .collect (StagingPhases.slot (p.bundle m t) (ans.map Ltr.bit))).tape =
    Function.update
      (StagingControl.entry d B .digit
        (StagingPhases.slot (p.bundle m t) (StagingPhases.request (digitQuery m p t)))).tape
      (StagingOpen.one d)
      (imageTape (encoding d).embed (-(2*p.u : ℤ)) (Tape.loaded none (ans.map Public.bit))) := by
  rw [StagingControl.replace_reply d B (p.bundle m t) (StagingPhases.request (digitQuery m p t)),
    hB,display_tape,image_loaded]
  congr 1
  change Tape.mk _ _ = Tape.mk _ _
  rw [Tape.mk.injEq]
  constructor
  · simp [hans]
  · simp [List.map_map,Function.comp_def]

end StagingLetters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingProduct
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chunked multiplication over one fixed tape alphabet

The caller's finite tape alphabet is determined by its five fixed commands.
Any digit machine over the four public letters runs in the private bank,
independently of its finite control and of its original source alphabet.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingProduct

open IntegerMultiplication Code Bits TM CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open ChunkLoop ChunkTask ChunkPhases

variable {I Q : Type} [Fintype I] [DecidableEq I]

attribute [local instance] OAI.Computability.NearSquareRoot.StagingProduct.instDecidableEqLetter
omit [DecidableEq I] in
theorem call (d : Driver) (C : ℕ) (m : Operands → Word) (p : ChunkTask.Input)
    (g : Rule Public.Letter Q (Index I)) (q : Q) (T S : ℕ → ℕ)
    (callee : StagingCall.Computes g q m T S) (i : ℕ) (hi : i < p.count)
    (width : (digitReply m p i).length = 2*p.u) (fit : S p.u ≤ p.n) :
    StagingOuter.Call d C m p (digit d g q) StagingDigit.start (callBudget C p.n p.u (T p.u)) i := by
  let e := StagingLetters.encoding d
  let B := StagingControl.initialBottom d (input p)
  let R := StagingOuter.radius C p.n
  let query := digitQuery m p i
  let reg := StagingPhases.slot (p.bundle m i) (StagingPhases.request query)
  let shelves := (StagingControl.entry d B .digit reg).tape
  have widths := p.query_width m i
  let a : EqualWords := ⟨query,widths.1.trans widths.2.symm,widths.1.symm ▸ p.width_pos⟩
  have length : a.val.1.length = p.u := widths.1
  obtain ⟨n,hn,z,trace,halt,output,visits⟩ := callee a
  rw [length] at hn visits
  have gR : 6*p.u+7 ≤ R := by
    have h := p.width_le
    dsimp [R,StagingOuter.radius]
    nlinarith
  have sR : S p.u+2*p.u ≤ R := by
    have h := p.width_le
    dsimp [R,StagingOuter.radius]
    nlinarith
  obtain ⟨t,ht,run,stop⟩ := StagingDigit.run (StagingOpen.one d) e (StagingLetters.sentinel d)
    (StagingLetters.reserved d) g q shelves query.1 query.2 (digitReply m p i)
    widths.1 widths.2 trace halt output visits (StagingLetters.query d B (StagingControl.one_bottom ..) m p i)
      gR sR (StagingOuter.request_heads d C m p i hi)
  have out := StagingLetters.reply d B (StagingControl.one_bottom ..) m p i (digitReply m p i) width
  change _ = Function.update shelves _ _ at out
  rw [← out] at run stop
  exact ⟨_,t,ht.trans (by unfold callBudget; dsimp [R]; omega),run,stop⟩

theorem budget (C : ℕ) (p : ChunkTask.Input) (t : ℕ) :
    (p.count+1)*(6*(C*(p.n+1))+callBudget C p.n p.u t+8)+1+2*p.n ≤
      (26*C+1050)*((p.count+1)*(p.n+t+1)) := by
  let w := p.n+t+1
  have u := p.width_le
  have h : 6*(C*(p.n+1))+callBudget C p.n p.u t+8 ≤ (26*C+1047)*w := by
    unfold callBudget StagingOuter.radius w
    rw [Nat.add_mul]
    have le := Nat.mul_le_mul_left (26*C) (show p.n+1 ≤ p.n+t+1 by omega)
    nlinarith
  have mul := Nat.mul_le_mul_left (p.count+1) h
  rw [show (p.count+1)*((26*C+1047)*w) = (26*C+1047)*((p.count+1)*w) by ring] at mul
  have big : w ≤ (p.count+1)*w := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  change _ ≤ (26*C+1050)*((p.count+1)*w)
  rw [show (26*C+1050)*((p.count+1)*w) = (26*C+1047)*((p.count+1)*w)+3*((p.count+1)*w) by ring]
  dsimp only [w] at big mul ⊢
  omega

end StagingProduct

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite, fenced physical candidates on a shared alphabet and tape bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingProduct

open IntegerMultiplication Code Bits TM CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open ChunkLoop ChunkTask ChunkPhases Filter

variable {I Q : Type} [Fintype I] [DecidableEq I]

attribute [local instance] OAI.Computability.NearSquareRoot.StagingProduct.instDecidableEqLetter_1
omit [DecidableEq I] in
theorem call_or_overflow (d : Driver) (C : ℕ) (m : Operands → Word) (p : ChunkTask.Input)
    (g : Rule Public.Letter Q (Index I)) (q : Q) (T S : ℕ → ℕ)
    (callee : StagingCall.Computes g q m T S) (i : ℕ) (hi : i < p.count)
    (width : (digitReply m p i).length = 2*p.u) :
    StagingOuter.Call d C m p (digit d g q) StagingDigit.start (callBudget C p.n p.u (T p.u)) i ∨
      StagingFailure.BadCall d C m p (digit d g q) StagingDigit.start i := by
  let e := StagingLetters.encoding d
  let B := StagingControl.initialBottom d (input p)
  let R := StagingOuter.radius C p.n
  let query := digitQuery m p i
  let reg := StagingPhases.slot (p.bundle m i) (StagingPhases.request query)
  let shelves := (StagingControl.entry d B .digit reg).tape
  have widths := p.query_width m i
  let a : EqualWords := ⟨query,widths.1.trans widths.2.symm,widths.1.symm ▸ p.width_pos⟩
  have length : a.val.1.length = p.u := widths.1
  obtain ⟨n,hn,z,trace,halt,output,_⟩ := callee a
  rw [length] at hn
  have gR : 6*p.u+7 ≤ R := by
    have h := p.width_le
    dsimp [R,StagingOuter.radius]
    nlinarith
  rcases StagingDigit.run_or_overflow (StagingOpen.one d) e (StagingLetters.sentinel d)
    (StagingLetters.reserved d) g q shelves query.1 query.2 (digitReply m p i)
    widths.1 widths.2 trace halt output (StagingLetters.query d B (StagingControl.one_bottom ..) m p i)
      gR (StagingOuter.request_heads d C m p i hi) with good | fail
  · left
    obtain ⟨t,ht,run,stop⟩ := good
    have out := StagingLetters.reply d B (StagingControl.one_bottom ..) m p i (digitReply m p i) width
    change _ = Function.update shelves _ _ at out
    rw [← out] at run stop
    exact ⟨_,t,ht.trans (by unfold callBudget; dsimp [R]; omega),run,stop⟩
  · exact Or.inr fail

private theorem reply_width {m : Operands → Word} (h : HasWidth m) (p : ChunkTask.Input) (i : ℕ) :
    (digitReply m p i).length = 2*p.u := by
  have size := p.query_width m i
  let a : EqualWords := ⟨_,size.1.trans size.2.symm,size.1.symm ▸ p.width_pos⟩
  simpa only [digitReply,digitQuery,a,size.1] using h a

/-- Every accepted execution on a valid split publishes the complete product.
There is no upper bound hypothesis on the resources used by the candidate. -/
theorem sound (d : Driver) (C : ℕ) (m : Operands → Word) (p : ChunkTask.Input)
    (g : Rule Public.Letter Q (Index I)) (q : Q) (T S : ℕ → ℕ)
    (ctl : StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p ((answer m p).map Ltr.bit))
    (callee : StagingCall.Computes g q m T S) (width : HasWidth m) (correct : Multiplies m)
    {t y} (run : Trace (advance (guarded d g q)) (StagingProtection.initial d C p.n (input p)) t y)
    (halt : advance (guarded d g q) y = none) (ok : y.pc.1 = false) :
    whole (StagingProtection.blank d) ((answer m p).map (StagingProtection.bit d)) (y.tape none) ∧
    (answer m p).length = 2*p.n ∧ bitValue (answer m p) = bitValue p.x * bitValue p.y := by
  have hz := answer_spec m correct p
  refine ⟨StagingFailure.protected_output d C m p (digit d g q) StagingDigit.start (T:=callBudget C p.n p.u (T p.u)) hz.1 ctl
    (fun i _ => reply_width width p i) ?_ run halt ok,hz⟩
  exact fun i hi => call_or_overflow d C m p g q T S callee i hi (reply_width width p i)

theorem returns (d : Driver) (C : ℕ) (m : Operands → Word) (p : ChunkTask.Input)
    (g : Rule Public.Letter Q (Index I)) (q : Q) (T S : ℕ → ℕ)
    (ctl : StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p ((answer m p).map Ltr.bit))
    (callee : StagingCall.Computes g q m T S) (width : HasWidth m) (correct : Multiplies m)
    (fit : S p.u ≤ p.n) :
    ∃ t ≤ (26*C+1050)*((p.count+1)*(p.n+T p.u+1)), Returns d C m g q p t := by
  have hz := answer_spec m correct p
  obtain ⟨t,ht,done⟩ := StagingProtection.run d C m p (answer m p) hz.1 (digit d g q)
    StagingDigit.start ctl (fun i _ => reply_width width p i)
    (fun i hi => call d C m p g q T S callee i hi (reply_width width p i) fit)
  exact ⟨t,ht.trans (budget C p _),done⟩

/-- Any fixed genuinely linear-space digit machine with exponent e succeeds
on one fixed dyadic split. The bound includes every copy, sweep and publication. -/
theorem selected (d : Driver) (C : ℕ) (m : Operands → Word)
    (g : Rule Public.Letter Q (Index I)) (q : Q) (T S : ℕ → ℕ)
    (ctl : ∀ p : ChunkTask.Input, StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p
      ((answer m p).map Ltr.bit))
    (callee : StagingCall.Computes g q m T S) (width : HasWidth m) (correct : Multiplies m)
    (L : ℕ) (linear : ∀ᶠ u : ℕ in atTop, S u ≤ L*(u+1))
    (e A : ℝ) (he : 0 ≤ e) (hA : 0 ≤ A)
    (time : ∀ᶠ u : ℕ in atTop, (T u : ℝ) ≤ A*u*logScale u^e) :
    ∃ k : ℕ, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n : ℕ in atTop, 2^k ≤ n ∧
      ∀ p : ChunkTask.Input, p.n = n → p.k = k →
        ∃ t, ((t+1 : ℕ):ℝ) ≤ H*n*logScale n^e ∧ Returns d C m g q p t := by
  obtain ⟨k,fit⟩ := Uniform.exists_dyadic_split L
  let D := 26*C+1050
  obtain ⟨H,hH,deadline⟩ := ChunkControl.fixed_deadline D k T e A he hA time
  obtain ⟨U,hU⟩ := eventually_atTop.mp linear
  refine ⟨k,H,hH,?_⟩
  filter_upwards [deadline,eventually_ge_atTop (2*2^k),eventually_ge_atTop (2^k*U)] with n ht hn hu
  obtain ⟨hr,hs⟩ := fit n hn
  refine ⟨hr,?_⟩
  intro p np kp
  have hr' : p.r = 2^k := by simp [ChunkTask.Input.r,kp]
  have small : U ≤ p.u := Uniform.cutoff_le_chunkWidth p.positive (by simpa [hr',np] using hu)
  have fitted : S p.u ≤ p.n := (hU p.u small).trans (by simpa [ChunkTask.Input.u,hr',np] using hs)
  obtain ⟨t,h,done⟩ := returns d C m p g q T S (ctl p) callee width correct fitted
  refine ⟨t,?_ ,done⟩
  apply le_trans _ (ht p np kp)
  exact_mod_cast Nat.add_le_add_right (h.trans (Nat.mul_le_mul_right _ (show D ≤ 6*D+16 by omega))) 1

end StagingProduct

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingReject
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rejecting a staged attempt without reporting a successful halt -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingReject

open IntegerMultiplication TM

variable {A Q I : Type}

theorem step (bad : Q → Bool) (m : Rule A Q I) (x : Config A Q I) :
    advance (rule bad m) x = if bad x.pc then some x else advance m x := by
  cases h : bad x.pc with
  | false => simp [advance,rule,h]
  | true =>
    obtain ⟨pc,tapes⟩ := x
    simp only [advance,rule,h,ite_true, if_true,Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
    funext j
    exact SM.Action.apply_stay _

theorem frozen (bad : Q → Bool) (m : Rule A Q I) {x y : Config A Q I} {n : ℕ}
    (tr : Trace (advance (rule bad m)) x n y) (h : bad x.pc = true) : y = x := by
  induction tr with
  | nil => rfl
  | cons hs _ ih =>
    simp only [step,h,ite_true, if_true,Option.some.injEq] at hs
    subst_vars
    exact ih h

/-- A finite prefix of the filtered execution is reachable on the source
in at most the same number of transitions, even after entering rejection. -/
theorem reflect (bad : Q → Bool) (m : Rule A Q I) {x y : Config A Q I} {t : ℕ}
    (tr : Trace (advance (rule bad m)) x t y) :
    ∃ k ≤ t, Trace (advance m) x k y := by
  induction tr with
  | nil x => exact ⟨0,le_rfl,.nil x⟩
  | @cons x v y n hs tail ih =>
    cases h : bad x.pc with
    | true =>
      simp only [step,h,ite_true, if_true,Option.some.injEq] at hs
      subst v
      rw [frozen bad m tail h]
      exact ⟨0,Nat.zero_le _,.nil _⟩
    | false =>
      obtain ⟨k,hk,path⟩ := ih
      exact ⟨1+k,by omega,.cons (by simpa [step,h] using hs) path⟩

theorem lift (bad : Q → Bool) (m : Rule A Q I)
    (stuck : ∀ x : Config A Q I, bad x.pc = true → advance m x = none)
    {x y : Config A Q I} {t : ℕ} (tr : Trace (advance m) x t y) :
    Trace (advance (rule bad m)) x t y := by
  induction tr with
  | nil => exact .nil _
  | @cons x v _ _ hs _ ih =>
    have ok : bad x.pc = false := by
      cases h : bad x.pc with
      | false => rfl
      | true => rw [stuck _ h] at hs; contradiction
    exact .cons (by simpa [step,ok] using hs) ih

theorem halted (bad : Q → Bool) (m : Rule A Q I) (x : Config A Q I) :
    advance (rule bad m) x = none ↔ advance m x = none ∧ bad x.pc = false := by
  cases h : bad x.pc <;> simp [step,h]

section Product
open CommonAlphabet CommonAlphabet.Pipeline Code Bits ChunkTask ChunkLoop ChunkPhases
open ChunkControl (Driver)

variable [Fintype I] [DecidableEq I]

theorem reject_stuck (d : Driver) (g : Rule Public.Letter Q (Index I)) (q : Q)
    (x : Config (StagingProtection.Cell d) (StagingProtection.State d (StagingDigit.PC Q I))
      (StagingProtection.Tapes d I)) (h : x.pc.1 = true) :
    advance (StagingProduct.guarded d g q) x = none := by
  simp [advance,StagingProduct.guarded,StagingProtection.rule,ChunkWhole.Mirror.rule,Uniform.Fence.guard,h]

theorem sound (d : Driver) (C : ℕ) (m : Operands → Word) (p : ChunkTask.Input)
    (g : Rule Public.Letter Q (Index I)) (q : Q) (T S : ℕ → ℕ)
    (ctl : StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p ((answer m p).map Ltr.bit))
    (callee : StagingCall.Computes g q m T S) (width : StagingProduct.HasWidth m) (correct : StagingProduct.Multiplies m)
    {t y} (run : Trace (advance (successful d g q)) (StagingProtection.initial d C p.n (input p)) t y)
    (halt : advance (successful d g q) y = none) :
    whole (StagingProtection.blank d) ((answer m p).map (StagingProtection.bit d)) (y.tape none) ∧
    (answer m p).length = 2*p.n ∧ bitValue (answer m p) = bitValue p.x * bitValue p.y := by
  obtain ⟨_,_,hist⟩ := reflect _ _ run
  obtain ⟨stop,ok⟩ := (halted _ _ _).mp halt
  exact StagingProduct.sound d C m p g q T S ctl callee width correct hist stop ok

/-- The postfilter preserves every bounded successful trace, including its
time and complete literal output. -/
theorem success (d : Driver) (C : ℕ) (m : Operands → Word)
    (g : Rule Public.Letter Q (Index I)) (q : Q) (p : ChunkTask.Input) (t : ℕ)
    (h : StagingProduct.Returns d C m g q p t) :
    ∃ y, FencedRun (successful d g q) (fun _ => -(StagingOuter.radius C p.n : ℤ))
        (fun _ => (StagingOuter.radius C p.n : ℤ)) (StagingProtection.initial d C p.n (input p)) t y ∧
      advance (successful d g q) y = none ∧
      whole (StagingProtection.blank d) ((answer m p).map (StagingProtection.bit d)) (y.tape none) := by
  obtain ⟨y,hist,halt,ok,out⟩ := h
  refine ⟨y,⟨lift _ _ (reject_stuck d g q) hist,?_⟩,(halted _ _ _).mpr ⟨halt,ok⟩,out⟩
  intro v _ y pre j
  obtain ⟨_,_,path⟩ := reflect _ _ pre
  exact StagingProtection.prefix_within d C p.n (input p) (StagingProduct.digit d g q)
    StagingDigit.start path j

end Product
end StagingReject

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerialize
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Serializing public operands for a fixed staged split

The two tapes contain the literal source and the future serialized register,
respectively. An in-control counter first scans the left operand through the
split threshold. Only a successful check starts emitting the tally header.
Both heads return to zero before the staged controller receives its input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code Bits CommonAlphabet
open CommonAlphabet.Expand (pair)
open ChunkControl (Driver)
open StagingProtection (Cell blank)
open ChunkTask (Input)

variable (d : Driver)

theorem input_shape (p : Input) : ChunkPhases.input p = header p.k ++ body p.x ++ body p.y := by
  simp [ChunkPhases.input,header,Tree.spell,List.append_assoc]

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerializeTape
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_check _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_false _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_true _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_ready _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_rejected _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnIn _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnOut _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_turn _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolute contents and the streaming write instruction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code CommonAlphabet
open CommonAlphabet.Expand (cfg pair)
open ChunkControl (Driver)
open StagingProtection (Cell blank)

variable (d : Driver)

theorem content_at (s : List Ltr) (j : ℕ) :
    content d s j = (s[j]?.map (put d)).getD (blank d) := by
  simp only [content,Expand.word_nat,List.getElem?_map]

theorem content_get (s : List Ltr) (j : ℕ) (hj : j < s.length) :
    content d s j = put d s[j] := by simp [content_at,List.getElem?_eq_getElem hj]

@[simp] theorem content_end (s : List Ltr) : content d s s.length = blank d := by simp [content_at]

theorem content_next (pre tail : List Ltr) (a : Ltr) :
    content d (pre ++ a :: tail) pre.length = put d a := by
  simp [content_at]

theorem content_snoc (old : List Ltr) (a : Ltr) :
    Function.update (content d old) (old.length:ℤ) (put d a) = content d (old++[a]) := by
  funext i
  cases i with
  | negSucc n =>
    rw [Function.update_of_ne (by omega : Int.negSucc n ≠ (old.length : ℤ))]
    rfl
  | ofNat n =>
    change Function.update (content d old) (old.length:ℤ) (put d a) (n:ℤ) = content d (old++[a]) n
    by_cases h : n=old.length
    · subst n
      rw [Function.update_self,content_next]
    · rw [Function.update_of_ne (by omega : (n:ℤ) ≠ (old.length : ℤ))]
      by_cases lt : n < old.length
      · simp [content_at,List.getElem?_append_left lt]
      · simp only [content_at,List.getElem?_append_right (by omega : old.length ≤ n),
          List.getElem?_eq_none (by omega : old.length ≤ n),
          List.getElem?_eq_none (by simp; omega : [a].length ≤ n-old.length)]

/-- Extending the serialized word requires one physical write. The publication
head may either stay on the cell it wrote or advance to the next blank. -/
theorem write_step {k : ℕ} (q q' : Phase k) (source out : List Ltr) (s : ℤ) (v : Ltr)
    (a b : Move)
    (h : rule d k q (pair (content d source s) (blank d)) =
      some (q',pair (content d source s,a) (put d v,b))) :
    advance (rule d k) (cfg q s out.length (content d source) (content d out)) =
      some (cfg q' (s+a.shift) ((out.length:ℤ)+b.shift) (content d source) (content d (out++[v]))) := by
  have step := Expand.step (rule d k) q q' s out.length (content d source) (content d out)
    (put d v) a b (by simpa using h)
  rwa [content_snoc] at step

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerializeBody
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_check _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_false _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_true _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_ready _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_rejected _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnIn _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnOut _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_turn _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite header and streaming word encoder -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code Bits CommonAlphabet
open CommonAlphabet.Expand (cfg pair)
open StagingProtection (Cell blank)
open ChunkControl (Driver)

variable (d : Driver) (k : ℕ)

theorem emit_header (s : List Ltr) :
    Trace (advance (rule d k)) (cursor d (headerAt k 0) [] s []) (header k).length
      (cursor d .scan [] s (header k)) := by
  let F (j : ℕ) := cursor d (headerAt k j) [] s ((header k).take j)
  have hist := Expand.steps (rule d k) F (header k).length fun j hj => by
    let i : Fin (header k).length := ⟨j,hj⟩
    have one := write_step d (.header i) (headerAt k (j+1)) s ((header k).take j) 0
      (header k)[j] .stay .right rfl
    have eq : headerAt k j = .header i := dite_eq_left hj
    dsimp only [F,cursor,List.length_nil,Nat.cast_zero,List.nil_append]
    rw [eq,List.take_succ_eq_append_getElem hj]
    simpa only [Move.shift,add_zero,Nat.cast_zero,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
      using one
  have eq : headerAt k (header k).length = .scan := dite_eq_right (lt_irrefl _)
  simpa only [F,List.take_zero,List.take_length,eq] using hist

private theorem bit_step (a : Bool) (before rest out : List Ltr) :
    Trace (advance (rule d k)) (cursor d .scan before (.bit a :: rest) out) 2
      (cursor d .scan (before++[.bit a]) rest (out++[.node,.bit a])) := by
  let s := before ++ .bit a :: rest
  have first := write_step d (k:=k) .scan (.payload a) s out before.length .node .right .right
    (by simp [rule,pair,s,content_next])
  have second := write_step d (k:=k) (.payload a) .scan s (out++[.node]) (before.length+1 : ℕ)
    (.bit a) .stay .right rfl
  have run := (Trace.single first).trans
    (Trace.single (by simpa only [Move.shift,List.length_append,List.length_singleton,
      Nat.cast_add,Nat.cast_one] using second : advance _ _ = some _))
  simpa [s,cursor,List.append_assoc,Move.shift,add_assoc] using run

theorem word_trace (x : Word) (before tail out : List Ltr) :
    Trace (advance (rule d k)) (cursor d .scan before (x.map Ltr.bit ++ tail) out)
      (2*x.length) (cursor d .scan (before++x.map Ltr.bit) tail (out++pairs x)) := by
  induction x generalizing before out with
  | nil => simp [pairs]; exact .nil _
  | cons a x ih =>
    have first := bit_step d k a before (x.map Ltr.bit ++ tail) out
    have rest := ih (before++[.bit a]) (out++[.node,.bit a])
    simpa [pairs,List.append_assoc,Nat.mul_succ,Nat.add_comm] using first.trans rest

theorem sep_step (before tail out : List Ltr) :
    advance (rule d k) (cursor d .scan before (.sep :: tail) out) =
      some (cursor d .scan (before++[.sep]) tail (out++[.bit false])) := by
  have h := write_step d (k:=k) .scan .scan (before ++ .sep :: tail) out before.length
    (.bit false) .right .right (by simp [rule,pair,content_next])
  simpa [cursor,List.append_assoc,Move.shift] using h

theorem end_step (before out : List Ltr) :
    advance (rule d k) (cursor d .scan before [] out) =
      some (cfg .returnIn ((before.length:ℤ)-1) out.length (content d before)
        (content d (out++[.bit false]))) := by
  have h := write_step d (k:=k) .scan .returnIn before out before.length (.bit false) .left .stay
    (by simp [rule,pair])
  simpa [cursor,Move.shift,sub_eq_add_neg] using h

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerializeRewind
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_check _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_checkAt _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_headerAt _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_false _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_true _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_ready _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_rejected _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnIn _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnOut _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_turn _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Returning the two serialization heads to their literal starting cells -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code CommonAlphabet
open CommonAlphabet.Expand (cfg pair)
open ChunkControl (Driver)

variable (d : Driver) (k : ℕ)

theorem rewind_in (checking : Bool) (s out : List Ltr) (o : ℤ) (j : ℕ) (hj : j ≤ s.length) :
    Trace (advance (rule d k))
      (cfg (backIn k checking) ((j:ℤ)-1) o (content d s) (content d out)) (j+1)
      (cfg (endedIn k checking) 0 o (content d s) (content d out)) := by
  induction j with
  | zero =>
    have h := Expand.move (rule d k) (backIn k checking) (endedIn k checking) (-1) o
      (content d s) (content d out) .right .stay
      (by cases checking <;> simp [backIn,endedIn,rule,pair])
    simpa [Move.shift] using Trace.single h
  | succ j ih =>
    have hl : j < s.length := by omega
    have h := Expand.move (rule d k) (backIn k checking) (backIn k checking) j o
      (content d s) (content d out) .left .stay
      (by cases checking <;> simp [backIn,rule,pair,content_get d s j hl])
    have one := Trace.single (by simpa [Move.shift,sub_eq_add_neg] using h :
      advance (rule d k) _ = some (cfg (backIn k checking) ((j:ℤ)-1) o (content d s) (content d out)))
    simpa [Nat.add_comm 1] using one.trans (ih (by omega))

theorem rewind_out (s out : List Ltr) (j : ℕ) (hj : j ≤ out.length) :
    Trace (advance (rule d k))
      (cfg .returnOut 0 ((j:ℤ)-1) (content d s) (content d out)) (j+1)
      (cfg .ready 0 0 (content d s) (content d out)) := by
  induction j with
  | zero =>
    have h := Expand.move (rule d k) .returnOut .ready 0 (-1) (content d s) (content d out)
      .stay .right (by simp [rule,pair])
    simpa [Move.shift] using Trace.single h
  | succ j ih =>
    have hl : j < out.length := by omega
    have h := Expand.move (rule d k) .returnOut .returnOut 0 j (content d s) (content d out)
      .stay .left (by simp [rule,pair,content_get d out j hl])
    have one := Trace.single (by simpa [Move.shift,sub_eq_add_neg] using h :
      advance (rule d k) _ = some (cfg .returnOut 0 ((j:ℤ)-1) (content d s) (content d out)))
    simpa [Nat.add_comm 1] using one.trans (ih (by omega))

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerializeCheck
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_check _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_checkAt _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_headerAt _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_false _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_true _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_ready _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_rejected _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnIn _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnOut _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_start _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_turn _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-split eligibility and early rejection -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code Bits CommonAlphabet
open CommonAlphabet.Expand (cfg pair)
open ChunkControl (Driver)

variable (d : Driver) (k : ℕ)

private theorem threshold_part (x y : Word) (j : ℕ) (hr : j ≤ 2^k) (hn : j ≤ x.length) :
    Trace (advance (rule d k)) (initial d k x y) j
      (cfg (checkAt k j) j 0 (content d (raw x y)) (content d [])) := by
  let F (i : ℕ) := cfg (checkAt k i) i 0 (content d (raw x y)) (content d [])
  have h := Expand.steps (rule d k) F j fun i hi => by
    have il : i < x.length := by omega
    have ir : i < 2^k := by omega
    have get : content d (raw x y) i = put d (.bit x[i]) := by
      simp [content_at,raw,List.getElem?_append_left (by simpa using il : i < (x.map Ltr.bit).length),
        List.getElem?_eq_getElem il]
    have hpc : checkAt k i = .check ⟨i,ir⟩ := dite_eq_left ir
    have one := Expand.move (rule d k) (checkAt k i) (checkAt k (i+1)) i 0
      (content d (raw x y)) (content d []) .right .stay (by simp [hpc,rule,pair,get])
    simpa only [F,Move.shift,Nat.cast_succ,add_zero] using one
  simpa only [F,initial,start,tapes,cfg,Nat.cast_zero,at_zero] using h

theorem check (x y : Word) (fits : 2^k ≤ x.length) :
    Trace (advance (rule d k)) (initial d k x y) (2*2^k+2) (cursor d (headerAt k 0) [] (raw x y) []) := by
  let s := raw x y
  have first := threshold_part d k x y (2^k) le_rfl fits
  have done : checkAt k (2^k) = .turn := dite_eq_right (lt_irrefl _)
  rw [done] at first
  have pivot := Expand.move (rule d k) .turn .back ((2^k:ℕ):ℤ) 0 (content d s) (content d [])
    .left .stay rfl
  have rewind := rewind_in d k true s [] 0 (2^k) (fits.trans (by simp [s,raw]))
  have back := (Trace.single (by simpa only [Move.shift,sub_eq_add_neg,add_zero] using pivot :
    advance (rule d k) _ = some (cfg .back (((2^k:ℕ):ℤ)-1) 0 (content d s) (content d [])))).trans rewind
  convert first.trans back using 1 <;> first | rfl | omega

/-- Oversize exponents incur only a scan through the left operand and its
delimiter. The fresh output is still entirely blank at the rejecting halt. -/
theorem reject (x y : Word) (oversize : x.length < 2^k) :
    Trace (advance (rule d k)) (initial d k x y) (x.length+1) (rejected d k x y) ∧
      advance (rule d k) (rejected d k x y) = none := by
  have first := threshold_part d k x y x.length oversize.le le_rfl
  have hpc : checkAt k x.length = .check ⟨_,oversize⟩ := dite_eq_left oversize
  have get : content d (raw x y) x.length = put d .sep := by
    simpa only [raw,List.length_map] using content_next d (x.map Ltr.bit) (y.map Ltr.bit) .sep
  have last := Expand.move (rule d k) (checkAt k x.length) .rejected x.length 0
    (content d (raw x y)) (content d []) .stay .stay (by simp [hpc,rule,pair,get])
  exact ⟨first.trans (.single (by simpa only [rejected,Move.shift,add_zero] using last)),rfl⟩

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerializeRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_check _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_headerAt _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_false _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_true _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_ready _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_rejected _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnIn _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnOut _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_turn _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # End-to-end bounds for installing a raw input pair -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code Bits CommonAlphabet
open CommonAlphabet.Expand (cfg pair)
open ChunkControl (Driver)
open ChunkTask (Input)

variable (d : Driver)

/-- From raw input and a completely blank destination, produce exactly the
serialized controller register with both heads restored to the origin. -/
theorem run (p : Input) :
    ∃ t ≤ 64*(p.n+1), Trace (advance (rule d p.k)) (initial d p.k p.x p.y) t (ready d p) ∧
      advance (rule d p.k) (ready d p) = none := by
  let k := p.k
  let left := p.x.map Ltr.bit
  let right := p.y.map Ltr.bit
  let s := (left++[.sep])++right
  let h := header k
  let pre := ((h++pairs p.x)++[.bit false])++pairs p.y
  let output := pre++[.bit false]
  have source : s = raw p.x p.y := by simp [s,raw,left,right,List.append_assoc]
  have target : output = ChunkPhases.input p := by
    rw [input_shape]
    simp [output,pre,h,k,List.append_assoc,← pairs_term]
  have first := check d k p.x p.y p.fits
  have head := emit_header d k (raw p.x p.y)
  have xrun := word_trace d k p.x [] (.sep::right) h
  simp only [List.nil_append] at xrun
  have sep := sep_step d k left right (h++pairs p.x)
  have yrun := word_trace d k p.y (left++[.sep]) [] ((h++pairs p.x)++[.bit false])
  simp only [List.append_nil] at yrun
  have e := end_step d k s pre
  have forward := ((((first.trans head).trans xrun).trans (.single sep)).trans yrun).trans (.single e)
  have ri := rewind_in d k false s output pre.length s.length le_rfl
  have ro := rewind_out d k s output output.length le_rfl
  have pos : ((output.length : ℤ)-1) = ↑pre.length := by simp [output]
  rw [pos] at ro
  have all := (forward.trans ri).trans ro
  have last : cfg (.ready : Phase k) 0 0 (content d s) (content d output) = ready d p := by
    simp only [cfg,source,target,at_zero,ready,tapes]
  rw [last] at all
  refine ⟨_,?_,all,rfl⟩
  have hk : k ≤ p.n := (Nat.le_of_lt Nat.lt_two_pow_self).trans p.fits
  have hs : s.length = 2*p.n+1 := by simp [s,left,right,p.same,Input.n]; omega
  have ho : output.length ≤ 32*(p.n+1) := target ▸ ChunkPhases.input_length p
  have fit : 2^k ≤ p.n := p.fits
  simp only [header_length,p.same,Input.n] at *
  omega

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingMarks
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_end _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous installation of the two fence layers

The width tape is read-only. The marked work tapes comprise the staged bank
and its publication tape. Only the former receives an inner reset fence and
an origin mark. One stationary transition installs the origins; the existing
width sweep installs all inner and outer endpoint markers together.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingMarks

open IntegerMultiplication TM Code
open ChunkControl (Driver)
open StagingControl (Letter)
open StagingProtection (Cell)
open _root_.OAI.Computability.NearSquareRoot.StagingBank (tape_apply)
open _root_.OAI.Computability.NearSquareRoot.ChunkGuard (loaded_plain)

variable {I : Type} (d : Driver)

variable [DecidableEq (Letter d)]

private theorem advance_image (delimiter : Letter d)
    (x : Config (Uniform.Fence.Symbol (Letter d)) Uniform.FenceInit.Control (W d I)) :
    advance (rule d delimiter) (image d x) =
      (advance (Uniform.FenceInit.rule delimiter none) x).map (image d) := by
  have reads : (fun j => (track d (inner d j)).read (((image d x).tape j).view 0)) =
      fun j => (x.tape j).view 0 := rfl
  simp only [advance,rule,image,Option.map_map] at reads ⊢
  rw [reads]
  cases choice : Uniform.FenceInit.rule delimiter none x.pc (fun j => (x.tape j).view 0) with
  | none => rfl
  | some a =>
    obtain ⟨q,acts⟩ := a
    simp only [Option.map_some,Function.comp_apply,Option.some.injEq,image,Config.mk.injEq,true_and]
    funext j
    exact tape_apply (frame d (inner d j)) j (x.tape j) (acts j)

private theorem image_trace (delimiter : Letter d) {x y : Config _ _ (W d I)} {t}
    (h : Trace (advance (Uniform.FenceInit.rule delimiter none)) x t y) :
    Trace (advance (rule d delimiter)) (image d x) t (image d y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by rw [advance_image,hs]; rfl) ih

omit [DecidableEq (Letter d)] in
private theorem load_view (v : List (Letter d)) (u : ℤ) :
    (Tape.loaded (plain d none) (v.map (plain d))).view u = plain d ((Tape.loaded none v).view u) := by
  cases u <;> simp [Tape.loaded,List.getElem?_map,Option.getD_map]

private theorem origin_step (delimiter : Letter d) (width : List (Letter d)) (ws : J d I → List (Letter d)) :
    advance (rule d delimiter) (before d width ws) = some (image d (ChunkGuard.beforeInit none width ws)) := by
  simp only [advance,rule,before,image,ChunkGuard.beforeInit,Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
  funext j
  let ls := match j with | none => width | some k => ws k
  change (Tape.loaded (plain d none) (ls.map (plain d))).apply (_,Move.stay) = StagingBank.tape _ j _
  change Tape.mk _ _ = Tape.mk _ _
  rw [Tape.mk.injEq]
  refine ⟨rfl,funext fun u => ?_⟩
  change (if u + 0 = 0 then setOrigin d (inner d j) ((Tape.loaded (plain d none) (ls.map (plain d))).view 0)
    else (Tape.loaded (plain d none) (ls.map (plain d))).view (u+0)) = _
  rw [add_zero,load_view,load_view]
  rw [loaded_plain]
  by_cases eq : u=0
  · subst u
    simp only [ite_true, if_true,frame,Tape.loaded,zero_add,decide_true,Bool.and_true]
    cases j with
    | none => rfl
    | some j => cases j <;> rfl
  · cases j with
    | none => simp [eq,ls,frame,inner,plain,StagingOuterOutput.plain,Uniform.FenceInit.plain,Tape.loaded]
    | some j =>
      cases j <;> simp [eq,ls,frame,inner,plain,StagingOuterOutput.plain,Uniform.FenceInit.plain,Tape.loaded]

/-- From all-plain independently loaded tapes, the endpoint is the swept
bank. The width tape returns to zero with all its original data. -/
theorem install (delimiter : Letter d) (first tail : List (Letter d)) (ws : J d I → List (Letter d))
    (hs : delimiter ∉ first) (hb : none ∉ first) (ne : delimiter ≠ none) :
    let width := first ++ delimiter :: tail
    let dst := image d (ChunkGuard.afterInit none width ws first.length)
    Trace (advance (rule d delimiter)) (before d width ws) (4*first.length+7) dst ∧
      advance (rule d delimiter) dst = none := by
  have h := ChunkGuard.initialize_loaded delimiter none first tail ws hs hb ne
  refine ⟨?_,?_⟩
  · convert (Trace.single (origin_step d delimiter _ ws)).trans (image_trace d delimiter h) using 1
    all_goals try with_reducible_and_instances rfl
    omega
  · rw [advance_image]
    rfl

omit [DecidableEq (Letter d)] in
/-- The completed sweep agrees with every guarded work tape of the staged
candidate, including both markers on its data tape and the outer markers on
the as-yet blank publication tape. The clean shadow stays parked elsewhere. -/
theorem installed {D : Type} (C n : ℕ) (s : List Ltr) (width : List (Letter d)) (i : J d I) :
    (image d (ChunkGuard.afterInit none width (words d s) (StagingProtection.Rpub C n))).tape (some i) =
      (StagingProtection.initial (D:=D) d C n s).tape (some i) := by
  cases i with
  | none =>
    change Tape.mk _ _ = Tape.mk _ _
    rw [Tape.mk.injEq]
    refine ⟨rfl,funext fun u => ?_⟩
    cases u <;> rfl
  | some a =>
    cases a with
    | inr v =>
      change Tape.mk _ _ = Tape.mk _ _
      rw [Tape.mk.injEq]
      refine ⟨rfl,funext fun u => ?_⟩
      cases u <;> rfl
    | inl j =>
      change StagingBank.tape _ _ (Uniform.Fence.markedTape _ _ (Tape.loaded _ _)) =
        Uniform.Fence.markedTape _ _ (StagingReset.markedTape _
          ((StagingControl.entry d (StagingControl.initialBottom d s) .load (Schoolbook.raw s)).tape j))
      rw [StagingControl.entry_input]
      dsimp only
      by_cases eq : j=ChunkDispatch.output (StagingOpen.cmd d)
      · rw [ite_eq_left eq]
        simp only [words,eq,ite_true, if_true]
        rfl
      · rw [ite_eq_right eq]
        simp only [words,eq,ite_false, if_false]
        rfl

omit [DecidableEq (Letter d)] in
theorem width_parked (R : ℕ) (width : List (Letter d)) (ws : J d I → List (Letter d)) :
    (image d (ChunkGuard.afterInit none width ws R)).tape none =
      Tape.loaded (plain d none) (width.map (plain d)) := by
  change Tape.mk _ _ = Tape.mk _ _
  rw [Tape.mk.injEq]
  refine ⟨rfl,funext fun u => ?_⟩
  change (frame d false (I:=I)).enc none (0+0+u)
    ((Tape.loaded (Uniform.FenceInit.plain none) (width.map Uniform.FenceInit.plain)).view u) = _
  rw [loaded_plain]
  exact (load_view d width u).symm

end StagingMarks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingWidth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_start _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the fixed fence width from literal input

The width tape receives a block before scanning and a further block for every
bit of the first operand. Its delimiter therefore falls at the exact common
radius. The output head returns to zero while the source stays on the public
separator, preserving all source symbols.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingWidth

open IntegerMultiplication TM Code Bits CommonAlphabet
open CommonAlphabet.Expand (cfg pair)
open ChunkControl (Driver)
open StagingSerialize (content put read raw)

theorem first_length (d : Driver) (C n : ℕ) :
    (first d C n).length = StagingProtection.Rpub C n := by simp [first]
theorem first_delim (d : Driver) (C n : ℕ) : delimiter d ∉ first d C n := by simp [first,token,delimiter]
theorem first_blank (d : Driver) (C n : ℕ) : none ∉ first d C n := by simp [first,token]

private theorem appended (d : Driver) (j : ℕ) :
    Function.update (content d (zeros j)) (j:ℤ) (put d (.bit false)) = content d (zeros (j+1)) := by
  simpa only [zeros,List.length_replicate,List.replicate_succ'] using
    StagingSerialize.content_snoc d (zeros j) (.bit false)

private theorem emit (d : Driver) (C : ℕ) (s : List Ltr) (p : ℤ) (a : ℕ) :
    Trace (advance (rule d C)) (cfg (start C) p a (content d s) (content d (zeros a)))
      (block C) (cfg .scan p (a+block C : ℕ) (content d s) (content d (zeros (a+block C)))) := by
  let F (j : ℕ) := cfg (emitAt C j) p (a+j : ℕ) (content d s) (content d (zeros (a+j)))
  have hist := Expand.steps (rule d C) F (block C) fun j hj => by
    have pc : emitAt C j = .emit ⟨j,hj⟩ := dite_eq_left hj
    have one := Expand.step (rule d C) (emitAt C j) (emitAt C (j+1)) p (a+j : ℕ)
      (content d s) (content d (zeros (a+j))) (put d (.bit false)) .stay .right (by rw [pc]; rfl)
    rw [appended] at one
    simpa only [F,Move.shift,add_zero,Nat.cast_add,Nat.cast_one,add_assoc] using one
  have term : emitAt C (block C) = .scan := dite_eq_right (lt_irrefl _)
  simpa only [F,start,term,Nat.add_zero] using hist

private theorem forward (d : Driver) (C : ℕ) (x y : Word) (j : ℕ) (hj : j ≤ x.length) :
    let count := block C * (j+1)
    Trace (advance (rule d C)) (initial d C x y) (block C+(block C+1)*j)
      (cfg .scan j count (content d (_root_.OAI.Computability.NearSquareRoot.StagingSerialize.raw x y)) (content d (zeros count))) := by
  dsimp only
  induction j with
  | zero =>
    have first := emit d C (_root_.OAI.Computability.NearSquareRoot.StagingSerialize.raw x y) 0 0
    simpa only [initial,StagingSerialize.tapes,cfg,zeros,List.replicate_zero,
      StagingSerialize.at_zero,List.map_nil,Nat.cast_zero,Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
      using first
  | succ j ih =>
    have h := ih (by omega)
    have bound : j < x.length := by omega
    let count := block C*(j+1)
    have get : content d (_root_.OAI.Computability.NearSquareRoot.StagingSerialize.raw x y) j = put d (.bit x[j]) := by
      simp [StagingSerialize.content_at,_root_.OAI.Computability.NearSquareRoot.StagingSerialize.raw,
        List.getElem?_append_left (by simpa using bound : j < (x.map Ltr.bit).length),
        List.getElem?_eq_getElem bound]
    have shift := Expand.move (rule d C) .scan (start C) j count
      (content d (_root_.OAI.Computability.NearSquareRoot.StagingSerialize.raw x y)) (content d (zeros count)) .right .stay (by simp [rule,pair,get])
    have extra := emit d C (_root_.OAI.Computability.NearSquareRoot.StagingSerialize.raw x y) (↑j+1) count
    have one := (Trace.single (by simpa only [Move.shift,add_zero] using shift :
      advance (rule d C) _ = some (cfg (start C) (↑j+1) count (content d (_root_.OAI.Computability.NearSquareRoot.StagingSerialize.raw x y)) (content d (zeros count))))).trans extra
    convert h.trans one using 1
    all_goals try with_reducible_and_instances rfl
    all_goals simp only [count,Nat.cast_succ,Nat.mul_succ]
    all_goals omega

private theorem rewind (d : Driver) (C : ℕ) (s out : List Ltr) (p : ℤ) (j : ℕ) (hj : j ≤ out.length) :
    Trace (advance (rule d C)) (cfg .back p ((j : ℤ)-1) (content d s) (content d out)) (j+1)
      (cfg .done p 0 (content d s) (content d out)) := by
  induction j with
  | zero =>
    have step := Expand.move (rule d C) .back .done p (-1) (content d s) (content d out)
      .stay .right (by simp [rule,pair])
    simpa [Move.shift] using Trace.single step
  | succ j ih =>
    have step := Expand.move (rule d C) .back .back p j (content d s) (content d out)
      .stay .left (by simp [rule,pair,StagingSerialize.content_get d out j (by omega)])
    have one := Trace.single (by simpa only [Move.shift,add_zero,sub_eq_add_neg] using step :
      advance (rule d C) _ = some (cfg .back p ((j:ℤ)-1) (content d s) (content d out)))
    simpa [Nat.add_comm 1] using one.trans (ih (by omega))

/-- The physical clock includes writing and rewinding every radius cell.
The parked source head finishes exactly on the original separator. -/
theorem run (d : Driver) (C : ℕ) (x y : Word) :
    let R := StagingProtection.Rpub C x.length
    Trace (advance (rule d C)) (initial d C x y) (2*R+x.length+3) (doneConfig d C x y) ∧
      advance (rule d C) (doneConfig d C x y) = none := by
  let R := StagingProtection.Rpub C x.length
  let s := _root_.OAI.Computability.NearSquareRoot.StagingSerialize.raw x y
  let out := zeros R ++ [.sep]
  have go := forward d C x y x.length le_rfl
  have fin : content d s x.length = put d .sep := by
    simpa only [s,_root_.OAI.Computability.NearSquareRoot.StagingSerialize.raw,List.length_map] using StagingSerialize.content_next d (x.map Ltr.bit) (y.map Ltr.bit) .sep
  have mark := Expand.step (rule d C) .scan .back x.length R (content d s) (content d (zeros R))
    (put d .sep) .stay .stay (by simp [rule,pair,fin])
  have upd := StagingSerialize.content_snoc d (zeros R) .sep
  simp only [zeros,List.length_replicate] at upd
  change Function.update (content d (zeros R)) (R:ℤ) (put d .sep) = content d out at upd
  rw [upd] at mark
  have marked := Trace.single (by simpa only [Move.shift,add_zero] using mark :
    advance (rule d C) _ = some (cfg .back x.length R (content d s) (content d out)))
  have back := rewind d C s out x.length out.length le_rfl
  have len : out.length = R+1 := by simp [out,zeros]
  rw [len] at back
  simp only [Nat.cast_succ,add_sub_cancel_right] at back
  have all := (go.trans marked).trans back
  have dst : Reset.atHead 0 (content d out) = widthTape d C x.length := by
    rw [StagingSerialize.at_zero]
    simp [out,zeros,widthTape,first,List.map_replicate]
    rfl
  have endpoint : cfg (.done : Phase C) x.length 0 (content d s) (content d out) = doneConfig d C x y := by
    simp only [cfg,dst,doneConfig,s]
  rw [endpoint] at all
  refine ⟨?_,rfl⟩
  convert all using 1
  all_goals try with_reducible_and_instances rfl
  change 2*(block C*(x.length+1))+x.length+3 = _
  change _ = block C+(block C+1)*x.length+1+(block C*(x.length+1)+1+1)
  ring

end StagingWidth

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_check _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_false _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_true _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_ready _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_rejected _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnIn _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnOut _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_start _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_turn _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical routes from public tapes to the guarded staged bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingStartup

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open StagingProtection (Cell Tapes)

variable {I P Q A X Y : Type} (d : Driver)

theorem mapped_trace (r : Route X Y) (rest : Y → Tape A) (m : Rule A Q X) {x y t}
    (h : Trace (advance m) x t y) :
    Trace (advance (r.rule m)) (mapper r rest x) t (mapper r rest y) := by
  simpa only [mapper,Route.put_eq,Route.rule_eq,CommonTapes.config] using CommonTapes.trace r.index m rest h

theorem mapped_step (r : Route X Y) (rest : Y → Tape A) (m : Rule A Q X) (x : Config A Q X) :
    advance (r.rule m) (mapper r rest x) = (advance m x).map (mapper r rest) := by
  have eq : mapper (Q:=Q) r rest = CommonTapes.config r.index rest := by
    funext z
    simp [mapper,Route.put_eq,CommonTapes.config]
  rw [eq,Route.rule_eq,CommonTapes.advance_config]

theorem serial_trace (k : ℕ) {x y t} (h : Trace (advance (StagingSerialize.rule d k)) x t y) :
    Trace (advance (serial d k)) x t y :=
  StagingReject.lift _ _ (fun ⟨q,T⟩ h => by cases q <;> first | rfl | contradiction) h

variable [DecidableEq I] [DecidableEq (StagingControl.Letter d)]

omit [DecidableEq (StagingControl.Letter d)] in
theorem after_serial (p : ChunkTask.Input) :
    (mapper (inputRoute (inputReg d (I:=I))) (fun _ => blankTape d) (StagingSerialize.ready d p)).tape =
      store (rawTape d p.x p.y) (blankTape d) (particles d (ChunkPhases.input p)) := by
  funext i
  rcases i with (_|_)|j
  · rfl
  · rfl
  · by_cases eq : j=inputReg d
    · simp [mapper,Route.put,inputRoute,store,particles,eq,StagingSerialize.ready,StagingSerialize.tapes,
        CommonAlphabet.Expand.pair]
    · simp [mapper,Route.put,inputRoute,store,particles,eq]

omit [DecidableEq (StagingControl.Letter d)] in
theorem begin_serial (k : ℕ) (x y : Word) :
    (mapper (inputRoute (inputReg d (I:=I))) (fun _ => blankTape d) (StagingSerialize.initial d k x y)).tape =
      (initial (P:=P) d k x y).tape := by
  funext i
  rcases i with (_|_)|j
  · change rawTape d x y = _
    simp [initial,initialConfig,rawTape,StagingSerialize.raw,List.map_map,Function.comp_def,
      StagingSerialize.put,List.append_assoc]
    rfl
  · simp [initial,initialConfig,mapper,Route.put,inputRoute,StagingSerialize.initial,blankTape]
  · by_cases eq : j=inputReg d
    · subst j
      simp [initial,initialConfig,mapper,Route.put,inputRoute,StagingSerialize.initial,StagingSerialize.tapes,
        CommonAlphabet.Expand.pair]
    · simp [initial,initialConfig,mapper,Route.put,inputRoute,eq,blankTape]

omit [DecidableEq (StagingControl.Letter d)] in
theorem marks_before (s : List Ltr) (raw : Tape (Cell d)) (w : List (StagingControl.Letter d)) :
    let width := Tape.loaded (StagingMarks.plain d none) (w.map (StagingMarks.plain d))
    (mapper (markRoute d (I:=I)) (store raw width (particles d s))
      (StagingMarks.before d w (StagingMarks.words d s))).tape = store raw width (particles d s) := by
  funext i
  rcases i with (_|_)|(_|j)
  · rfl
  · rfl
  · rfl
  · cases j with
    | none => rfl
    | some ax =>
      cases ax with
      | inr => rfl
      | inl i =>
        by_cases eq : i=ChunkDispatch.output (StagingOpen.cmd d)
        · subst i
          simp [mapper,markRoute,Route.put,StagingMarks.before,StagingMarks.words,particles,store,
            inputReg,StagingOuterOutput.source,List.map_map,Function.comp_def]
          rfl
        · simp [mapper,markRoute,Route.put,StagingMarks.before,StagingMarks.words,particles,store,blankTape,
            inputReg,StagingOuterOutput.source,eq]
          rfl

omit [DecidableEq (StagingControl.Letter d)] in
theorem marks_after (k C n : ℕ) (s : List Ltr) (raw : Tape (Cell d))
    (w : List (StagingControl.Letter d)) :
    let width := Tape.loaded (StagingMarks.plain d none) (w.map (StagingMarks.plain d))
    (mapper (markRoute d (I:=I)) (store raw width (particles d s))
      (StagingMarks.image d (ChunkGuard.afterInit none w (StagingMarks.words d s) (StagingProtection.Rpub C n)))).tape =
      (prepared (P:=P) d k C n s raw width).tape := by
  funext i
  rcases i with (_|_)|(_|j)
  · rfl
  · exact StagingMarks.width_parked ..
  · exact (StagingProtection.initial_output d C n s).symm
  · exact StagingMarks.installed d C n s w j

end StagingStartup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFallbackRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact physical routing of a positive candidate into the shared fallback bank

The candidate uses the standard literal input and output ports. All added
tapes start blank, stay parked, and contribute no head excursion. A halting
shared trace reflects to the corresponding halting local trace at exactly
the same step count.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingFallbackRoute

open IntegerMultiplication TM CommonAlphabet.Pipeline
open ChunkControl (Driver)

variable {A Q I J : Type} (r : Route I J)

private theorem config_eq (blank : A) (x : Config A Q I) :
    routed r blank x = CommonTapes.config r.index (fun _ => Tape.loaded blank []) x :=
  congrArg (Config.mk x.pc) (r.put_eq _ _)

@[simp] theorem tape_at (blank : A) (x : Config A Q I) (i : I) :
    (routed r blank x).tape (r.index i) = x.tape i := by
  simp [routed,r.put_eq]

theorem tape_off (blank : A) (x : Config A Q I) (j : J) (h : ¬∃ i, r.index i = j) :
    (routed r blank x).tape j = Tape.loaded blank [] := by
  simp [routed,r.put_eq,CommonTapes.extend_off _ _ _ _ h]

/-- Embedding an ordinary two-operand input onto an initially empty bank
gives exactly the ordinary input configuration at the routed port. -/
theorem initial_routed (start : Q) (inp : I) (bit : Bool → A) (sep blank : A) (x y : List Bool) :
    routed r blank (initialConfig start inp bit sep blank x y) =
      initialConfig start (r.index inp) bit sep blank x y := by
  classical
  apply congrArg (Config.mk start)
  funext j
  change (routed r blank (initialConfig start inp bit sep blank x y)).tape j =
    (initialConfig start (r.index inp) bit sep blank x y).tape j
  by_cases h : ∃ i, r.index i = j
  · obtain ⟨i,rfl⟩ := h
    rw [tape_at]
    simp [initialConfig]
  · rw [tape_off _ _ _ _ h]
    simp [initialConfig,show j ≠ r.index inp from fun e => h ⟨inp,e.symm⟩]

theorem advance_routed (blank : A) (m : Rule A Q I) (x : Config A Q I) :
    advance (r.rule m) (routed r blank x) = (advance m x).map (routed r blank) := by
  rw [r.rule_eq,config_eq,CommonTapes.advance_config]
  cases advance m x with
  | none => rfl
  | some y => exact congrArg some (config_eq r blank y).symm

theorem trace (blank : A) (m : Rule A Q I) {x y t} (h : Trace (advance m) x t y) :
    Trace (advance (r.rule m)) (routed r blank x) t (routed r blank y) := by
  rw [r.rule_eq,config_eq,config_eq]
  exact CommonTapes.trace _ _ _ h

theorem reflect_trace (blank : A) (m : Rule A Q I) {x w t}
    (run : Trace (advance (r.rule m)) (routed r blank x) t w) :
    ∃ z, Trace (advance m) x t z ∧ w = routed r blank z := by
  rw [r.rule_eq,config_eq] at run
  obtain ⟨z,hz,he⟩ := CommonTapes.reflectTrace _ m _ run
  exact ⟨z,hz,he.symm.trans (config_eq r blank z).symm⟩

/-- A head bound on arbitrary local prefixes also covers arbitrary shared
prefixes, including cutoffs reached before the candidate halts. -/
theorem prefix_within (blank : A) (m : Rule A Q I) {R : ℕ} {x : Config A Q I}
    (bound : ∀ {k z}, Trace (advance m) x k z → ∀ i,
      -(R : ℤ) ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ R)
    {t w} (run : Trace (advance (r.rule m)) (routed r blank x) t w) (j : J) :
    -(R : ℤ) ≤ (w.tape j).pos ∧ (w.tape j).pos ≤ R := by
  obtain ⟨z,hz,rfl⟩ := reflect_trace r blank m run
  by_cases h : ∃ i, r.index i = j
  · obtain ⟨i,rfl⟩ := h
    simpa using bound hz i
  · rw [tape_off r blank z j h]
    change -(R : ℤ) ≤ 0 ∧ 0 ≤ (R : ℤ)
    omega

theorem reflect_halt (blank : A) (m : Rule A Q I) {x w t}
    (run : Trace (advance (r.rule m)) (routed r blank x) t w) (stop : advance (r.rule m) w = none) :
    ∃ z, Trace (advance m) x t z ∧ advance m z = none ∧ w = routed r blank z := by
  obtain ⟨z,hz,rfl⟩ := reflect_trace r blank m run
  rw [advance_routed,Option.map_eq_none_iff] at stop
  exact ⟨z,hz,stop,rfl⟩

theorem run_fenced (blank : A) (m : Rule A Q I) {R : ℕ} {x y t}
    (run : FencedRun m (fun _ => -(R : ℤ)) (fun _ => R) x t y) :
    FencedRun (r.rule m) (fun _ => -(R : ℤ)) (fun _ => R)
      (routed r blank x) t (routed r blank y) := by
  classical
  refine ⟨trace r blank m run.1,fun k hk z hf j => ?_⟩
  obtain ⟨v,hv,_⟩ := trace_split run.1 hk
  rw [trace_endpoint_unique hf (trace r blank m hv)]
  by_cases h : ∃ i, r.index i = j
  · obtain ⟨i,rfl⟩ := h
    rw [tape_at]
    exact run.2 k hk v hv i
  · rw [tape_off r blank v j h]
    change -(R : ℤ) ≤ 0 ∧ 0 ≤ (R : ℤ)
    omega

section Positive

open StagingFallback

variable (d : Driver) (I : Type)

local notation "bank" => positiveRoute d I
local notation "B" => StagingProtection.blank d
local notation "b" => StagingProtection.bit d
local notation "sep" => StagingSerialize.put d Code.Ltr.sep

theorem positive_initial (q : Q) (x y : List Bool) :
    routed bank B (initialConfig q (.inl false) b sep B x y) =
    initialConfig q (inp d I) b sep B x y :=
  initial_routed bank q (.inl false) b sep B x y

/-- A shared positive halt has the actual local endpoint on every positive
port, while all schoolbook-only tapes still contain precisely the blank tape. -/
theorem positive_halt (m : Rule (StagingProtection.Cell d) Q (Local d I)) (q : Q)
    (x y : List Bool) {t w}
    (run : Trace (advance ((positiveRoute d I).rule m)) (initialConfig q (inp d I) b sep B x y) t w)
    (stop : advance ((positiveRoute d I).rule m) w = none) :
    ∃ z, Trace (advance m) (initialConfig q (.inl false) b sep B x y) t z ∧
      advance m z = none ∧ w = routed bank B z ∧ w.pc = z.pc ∧
      (∀ j, w.tape (.inl j) = z.tape j) ∧ (∀ j, w.tape (.inr j) = Tape.loaded B []) := by
  rw [← positive_initial d I q] at run
  obtain ⟨z,hz,halt,rfl⟩ := reflect_halt bank B m run stop
  exact ⟨z,hz,halt,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem positive_prefix (m : Rule (StagingProtection.Cell d) Q (Local d I)) (q : Q)
    (x y : List Bool) {R : ℕ}
    (bound : ∀ {k v}, Trace (advance m) (initialConfig q (.inl false) b sep B x y) k v →
      ∀ i, -(R : ℤ) ≤ (v.tape i).pos ∧ (v.tape i).pos ≤ R)
    {t w} (run : Trace (advance ((positiveRoute d I).rule m))
      (initialConfig q (inp d I) b sep B x y) t w) (j : Axes d I) :
    -(R : ℤ) ≤ (w.tape j).pos ∧ (w.tape j).pos ≤ R := by
  rw [← positive_initial d I q] at run
  exact prefix_within bank B m bound run j

/-- The chosen positive candidate has exactly the same time, radius, and
literal output on the shared positive and fallback machine bank. -/
theorem positive_run (m : Rule (StagingProtection.Cell d) Q (Local d I)) (q : Q)
    (x y z : List Bool) {R t : ℕ} {v}
    (run : FencedRun m (fun _ => -(R : ℤ)) (fun _ => R)
      (initialConfig q (.inl false) b sep B x y) t v)
    (stop : advance m v = none) (word : whole B (z.map b) (v.tape (.inr none))) :
    FencedRun ((positiveRoute d I).rule m) (fun _ => -(R : ℤ)) (fun _ => R)
      (initialConfig q (inp d I) b sep B x y) t (routed bank B v) ∧
    advance ((positiveRoute d I).rule m) (routed bank B v) = none ∧
    whole B (z.map b) ((routed bank B v).tape (out d I)) := by
  rw [← positive_initial d I q]
  refine ⟨run_fenced bank B m run, ?_,word⟩
  rw [advance_routed,stop]
  rfl

end Positive
end StagingFallbackRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupReject
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Oversize split exponents on the complete physical startup machine

An oversized threshold is detected on the separator. Rejection becomes a
stationary self-loop before width generation or any candidate computation.
Thus every time cutoff sees the same linear strip, with no halting endpoint.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingStartup

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open _root_.OAI.Computability.NearSquareRoot (TapeSequence.first_step)
open StagingProtection (Cell Tapes)

variable {I Q : Type} [DecidableEq I] (d : Driver) [DecidableEq (StagingControl.Letter d)]

omit [DecidableEq (StagingControl.Letter d)] in
private theorem serial_initial (k C : ℕ) (x y : Word) :
    serialConfig (I:=I) (Q:=Q) d k C (StagingSerialize.initial d k x y) =
      initialMachine d k C x y := by
  change Config.mk _ _ = Config.mk _ _
  rw [Config.mk.injEq]
  exact ⟨rfl,begin_serial (P:=StagingWidth.Phase C) d k x y⟩

private theorem serial_prefix {k C : ℕ} (post : Rule (Cell d) Q (Tapes d I)) (q : Q)
    {x y : Config (Cell d) (StagingSerialize.Phase k) Bool} {t : ℕ}
    (hist : Trace (advance (serial d k)) x t y) :
    Trace (advance (machine d k C post q)) (serialConfig d k C x) t (serialConfig d k C y) := by
  apply TapeSequence.first_trace
  apply TapeSequence.first_trace
  apply TapeSequence.first_trace
  exact mapped_trace (inputRoute (inputReg d)) (fun _ => blankTape d) (serial d k) hist

/-- At the exact first rejecting time the assembled machine enters a fixed
configuration on which its next physical transition is the identity. -/
theorem reject_loop (k C : ℕ) (post : Rule (Cell d) Q (Tapes d I)) (q : Q) (x y : Word)
    (tooLarge : x.length < 2^k) :
    ∃ z, Trace (advance (machine d k C post q)) (initialMachine d k C x y) (x.length+1) z ∧
      advance (machine d k C post q) z = some z := by
  obtain ⟨hist,_⟩ := StagingSerialize.reject d k x y tooLarge
  have tr := serial_prefix (C:=C) d post q (serial_trace d k hist)
  rw [serial_initial] at tr
  refine ⟨_,tr,?_⟩
  have h : advance (serial d k) (StagingSerialize.rejected d k x y) = some (StagingSerialize.rejected d k x y) := by
    rw [serial,StagingReject.step]
    rfl
  apply TapeSequence.first_step
  apply TapeSequence.first_step
  apply TapeSequence.first_step
  rw [mapped_step,h]
  rfl

private theorem frozen {V : Type} {f : V → Option V} {a b : V} {j : ℕ}
    (h : Trace f a j b) (loop : f a = some a) : b = a := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [loop] at h
    cases h
    exact ih loop

theorem oversize_ne_halt (k C : ℕ) (post : Rule (Cell d) Q (Tapes d I)) (q : Q)
    (x y : Word) (tooLarge : x.length < 2^k) {t z}
    (hist : Trace (advance (machine d k C post q)) (initialMachine d k C x y) t z) :
    advance (machine d k C post q) z ≠ none := by
  obtain ⟨v,tr,loop⟩ := reject_loop d k C post q x y tooLarge
  intro stop
  have passed := Uniform.before_halt hist stop tr
  obtain ⟨u,pre,tail⟩ := trace_split hist passed
  have end_eq := trace_endpoint_unique pre tr
  subst u
  rw [frozen tail loop,loop] at stop
  cases stop

/-- All heads stay within the first-operand length plus the delimiter at
every trial cutoff, independently of the digit routine and its tape count. -/
theorem oversize_prefix (k C : ℕ) (post : Rule (Cell d) Q (Tapes d I)) (q : Q)
    (x y : Word) (tooLarge : x.length < 2^k) {t z}
    (hist : Trace (advance (machine d k C post q)) (initialMachine d k C x y) t z) (i : Axis d I) :
    -((x.length+1 : ℕ):ℤ) ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ (x.length+1 : ℕ) := by
  have origin : ((initialMachine (Q:=Q) d k C x y).tape i).pos = 0 := rfl
  by_cases h : t ≤ x.length+1
  · obtain ⟨lo,hi⟩ := head_excursion hist i
    rw [origin] at lo hi
    omega
  · obtain ⟨v,tr,loop⟩ := reject_loop d k C post q x y tooLarge
    obtain ⟨u,pre,tail⟩ := trace_split hist (k:=x.length+1) (by omega)
    have end_eq := trace_endpoint_unique pre tr
    subst u
    rw [frozen tail loop]
    obtain ⟨lo,hi⟩ := head_excursion tr i
    rw [origin] at lo hi
    omega

end StagingStartup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_back _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_check _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_false _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_payload_true _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_ready _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_rejected _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnIn _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_returnOut _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_scan _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_turn _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingFallbackRoute.tape_at _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From a literal pair to the call-ready physical workspace

The initialization executes the split check, copies the serialized request,
generates the radius, installs both marker layers, and hands off at the
prescribed control state. Every intermediate state counts towards its clock.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingStartup

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open StagingProtection (Cell Tapes)

variable {I P Q A X Y : Type} (d : Driver)

private theorem sequence {m : Rule A P I} {n : Rule A Q I} {x y : Config A P I} {v w : Config A Q I}
    {t s : ℕ} (h : Trace (advance m) x t y) (halt : advance m y = none)
    (g : Trace (advance n) v s w) (stop : advance n w = none) (same : v.tape = y.tape) :
    let r := TapeSequence.rule m n v.pc
    Trace (advance r) (TapeSequence.relabel Sum.inl x) (t+1+s) (TapeSequence.relabel Sum.inr w) ∧
      advance r (TapeSequence.relabel Sum.inr w) = none := by
  apply TapeSequence.run m n v.pc h halt _ stop
  simpa only [← same] using g

variable [DecidableEq I] [DecidableEq (StagingControl.Letter d)]

/-- The bounded trace ends on exactly the protected work tapes used by the
staged program. The two startup tapes are parked at explicitly known heads. -/
theorem prepares (C : ℕ) (p : ChunkTask.Input) :
    let dst := prepared d p.k C p.n (ChunkPhases.input p) (sourceAt d p.x p.y) (StagingWidth.widthTape d C p.n)
    ∃ t ≤ budget C p.n, Trace (advance (prepRule d (I:=I) p.k C)) (initial d p.k p.x p.y) t dst ∧
      advance (prepRule d p.k C) dst = none := by
  let s := ChunkPhases.input p
  let W := StagingWidth.first d C p.n ++ [StagingWidth.delimiter d]
  let width := StagingWidth.widthTape d C p.n
  let source := sourceAt d p.x p.y
  let r := inputRoute (inputReg d (I:=I))
  let r' := publicRoute (Tapes d I)
  let b := blankTape d
  let park := particles d (I:=I) s
  let orig := store (rawTape d p.x p.y) b park
  let last := store source width park
  obtain ⟨t,ht,first,fhalt⟩ := StagingSerialize.run d p
  let x := mapper r (fun _ => b) (StagingSerialize.initial d p.k p.x p.y)
  let y := mapper r (fun _ => b) (StagingSerialize.ready d p)
  have fst : Trace (advance (r.rule (serial d p.k))) x t y :=
    mapped_trace _ _ _ (serial_trace d p.k first)
  have fstop : advance (r.rule (serial d p.k)) y = none := by
    rw [show y = mapper r (fun _ => b) (StagingSerialize.ready d p) from rfl,mapped_step]
    rfl
  obtain ⟨wh,whalt⟩ := StagingWidth.run d C p.x p.y
  let v := mapper r' orig (StagingWidth.initial d C p.x p.y)
  let w := mapper r' orig (StagingWidth.doneConfig d C p.x p.y)
  have second := mapped_trace r' orig _ wh
  have wstop : advance (r'.rule (StagingWidth.rule d C)) w = none := by
    dsimp only [w]; rw [mapped_step,whalt]; rfl
  have same : v.tape = y.tape := by
    rw [show y.tape = orig from after_serial d p]
    funext i
    rcases i with (_|_)|j <;> rfl
  obtain ⟨double,stop₂⟩ := sequence fst fstop second wstop same
  have hh := StagingMarks.install d (StagingWidth.delimiter d) (StagingWidth.first d C p.n) []
    (StagingMarks.words d (I:=I) s) (StagingWidth.first_delim d C p.n) (StagingWidth.first_blank d C p.n) (by simp [StagingWidth.delimiter])
  rw [StagingWidth.first_length] at hh
  obtain ⟨hmarks,haltMarks⟩ := hh
  let a := StagingMarks.before d W (StagingMarks.words d (I:=I) s)
  let z := StagingMarks.image d (ChunkGuard.afterInit none W (StagingMarks.words d (I:=I) s) (StagingProtection.Rpub C p.n))
  let mr := StagingMarks.rule d (I:=I) (StagingWidth.delimiter d)
  let θ := markRoute d (I:=I)
  have third : Trace (advance (θ.rule mr)) (mapper θ last a) (4*StagingProtection.Rpub C p.n+7)
      (mapper θ last z) := mapped_trace _ _ _ hmarks
  have endH : advance (θ.rule mr) (mapper θ last z) = none := by rw [mapped_step,haltMarks]; rfl
  have glued : (mapper θ last a).tape = (TapeSequence.relabel Sum.inr w : Config _ (StagingSerialize.Phase p.k ⊕ _) _).tape := by
    have eq := marks_before (I:=I) d s source W
    change (mapper θ last a).tape = w.tape
    rw [show (mapper θ last a).tape = last from eq]
    funext i
    rcases i with (_|_)|j <;> rfl
  obtain ⟨all,stop⟩ := sequence double stop₂ third endH glued
  have firstEq : TapeSequence.relabel Sum.inl (TapeSequence.relabel Sum.inl x) =
      initial (P:=StagingWidth.Phase C) d p.k p.x p.y := by
    change Config.mk _ _ = Config.mk _ _
    rw [Config.mk.injEq]
    exact ⟨rfl,begin_serial (P:=StagingWidth.Phase C) d p.k p.x p.y⟩
  have lastEq : TapeSequence.relabel Sum.inr (mapper θ last z) =
      prepared (P:=StagingWidth.Phase C) d p.k C p.n s source width := by
    change Config.mk _ _ = Config.mk _ _
    rw [Config.mk.injEq]
    exact ⟨rfl,marks_after (P:=StagingWidth.Phase C) d p.k C p.n s source W⟩
  change Trace (advance (prepRule d p.k C)) _ _ _ at all
  rw [firstEq,lastEq] at all
  rw [lastEq] at stop
  refine ⟨_,?_,all,stop⟩
  change t+1+(2*StagingProtection.Rpub C p.n+p.n+3)+1+
    (4*StagingProtection.Rpub C p.n+7) ≤ budget C p.n
  unfold budget StagingProtection.Rpub StagingOuter.radius
  nlinarith

end StagingStartup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupExecution
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingFallbackRoute.tape_at _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical execution from unmarked public input

A completed initialization can be followed by an arbitrary staged machine.
Actual halting traces reflect to the post-initialization machine. Their public
output is the same complete tape at the routed output address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingStartup

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open StagingProtection (Cell Tapes)
open _root_.OAI.Computability.NearSquareRoot.TapeSequence (second_step)

variable {I P Q A : Type} (d : Driver)

private theorem expose_step (m : Rule A P (Index I)) (n : Rule A Q I) (q : Q)
    (src wd : Tape A) (x : Config A Q I) :
    advance (TapeSequence.rule m ((coreRoute I).rule n) q) (expose src wd x) =
      (advance n x).map (expose src wd) := by
  let bg := store src wd x.tape
  have eq (v : Config A Q I) : TapeSequence.relabel (T:=P ⊕ Q) Sum.inr (mapper (coreRoute I) bg v) =
      expose src wd v := by
    change Config.mk _ _ = Config.mk _ _
    rw [Config.mk.injEq]
    exact ⟨rfl,core_store ..⟩
  rw [← eq x,second_step,mapped_step,Option.map_map]
  exact congrArg (fun f => (advance n x).map f) (funext eq)

private theorem expose_trace (m : Rule A P (Index I)) (n : Rule A Q I) (q : Q)
    (src wd : Tape A) {x y : Config A Q I} {u : ℕ} (run : Trace (advance n) x u y) :
    Trace (advance (TapeSequence.rule m ((coreRoute I).rule n) q)) (expose src wd x) u (expose src wd y) := by
  induction run with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by rw [expose_step,hs]; rfl) ih

private theorem expose_reflect (m : Rule A P (Index I)) (n : Rule A Q I) (q : Q)
    (src wd : Tape A) {x : Config A Q I} {y u}
    (run : Trace (advance (TapeSequence.rule m ((coreRoute I).rule n) q)) (expose src wd x) u y) :
    ∃ v, Trace (advance n) x u v ∧ y = expose src wd v := by
  generalize eq : expose (P:=P) src wd x = a at run
  induction run generalizing x with
  | nil => exact ⟨x,.nil _,eq.symm⟩
  | @cons a b c t h _ ih =>
    subst a
    rw [expose_step] at h
    cases hx : advance n x with
    | none => simp [hx] at h
    | some v =>
      obtain ⟨w,tail,hw⟩ := ih (by simpa [hx] using h)
      exact ⟨w,.cons hx tail,hw⟩

variable [DecidableEq I] [DecidableEq (StagingControl.Letter d)]

/-- Finite control reaches the configured candidate from the literal two
operands, with no preloaded table, split, radius, or initialized mark tape. -/
theorem launch (C : ℕ) (p : ChunkTask.Input) (post : Rule (Cell d) Q (Tapes d I)) (q : Q) :
    ∃ t ≤ budget C p.n + 1, Trace (advance (machine d p.k C post q))
      (initialMachine d p.k C p.x p.y) t (active d C p (staged d q C p.n (ChunkPhases.input p))) := by
  obtain ⟨t,ht,h,stop⟩ := prepares (I:=I) d C p
  have first := TapeSequence.first_trace _ ((coreRoute _).rule post) q h
  have jump := TapeSequence.handoff _ ((coreRoute _).rule post) q stop
  exact ⟨t+1,by omega,first.trans (.single jump)⟩

/-- The source program's clock plus the common linear initialization cost
suffice for the ordinary one-input-tape machine. -/
theorem execute (C : ℕ) (p : ChunkTask.Input) (post : Rule (Cell d) Q (Tapes d I)) (q : Q)
    {t z} (run : Trace (advance post) (staged d q C p.n (ChunkPhases.input p)) t z)
    (halt : advance post z = none) :
    ∃ u ≤ budget C p.n+1+t, Trace (advance (machine d p.k C post q))
      (initialMachine d p.k C p.x p.y) u (active d C p z) ∧
      advance (machine d p.k C post q) (active d C p z) = none := by
  obtain ⟨s,hs,init⟩ := launch d C p post q
  refine ⟨_,by omega,init.trans (expose_trace _ _ _ _ _ run),?_⟩
  rw [machine,active,expose_step,halt]
  rfl

/-- Every actual halt on legal input is a halt of the underlying candidate
on the correctly serialized and fenced instance. -/
theorem reflect (C : ℕ) (p : ChunkTask.Input) (post : Rule (Cell d) Q (Tapes d I)) (q : Q)
    {u y} (run : Trace (advance (machine d p.k C post q)) (initialMachine d p.k C p.x p.y) u y)
    (halt : advance (machine d p.k C post q) y = none) :
    ∃ t ≤ u, ∃ z, Trace (advance post) (staged d q C p.n (ChunkPhases.input p)) t z ∧
      advance post z = none ∧ y = active d C p z := by
  obtain ⟨s,_,init⟩ := launch d C p post q
  have le := Uniform.before_halt run halt init
  obtain ⟨mid,front,tail⟩ := trace_split run le
  rw [trace_endpoint_unique front init] at tail
  obtain ⟨z,orig,eq⟩ := expose_reflect _ post q _ _ tail
  rw [eq] at halt
  have stop : advance post z = none := by simpa only [machine,expose_step,Option.map_eq_none_iff] using halt
  exact ⟨_,Nat.sub_le ..,z,orig,stop,eq⟩

/-- On a fitting split the startup uses a fixed linear clock. Subsequently
the held input and width heads stay fixed, so the supplied head bound for
the candidate covers every remaining transition even on nonhalting attempts. -/
theorem prefix_fit (C : ℕ) (p : ChunkTask.Input) (post : Rule (Cell d) Q (Tapes d I)) (q : Q)
    (bound : ∀ {a v}, Trace (advance post) (staged d q C p.n (ChunkPhases.input p)) a v →
      ∀ i, -(StagingProtection.Rpub C p.n : ℤ) ≤ (v.tape i).pos ∧ (v.tape i).pos ≤ StagingProtection.Rpub C p.n)
    {u y} (run : Trace (advance (machine d p.k C post q)) (initialMachine d p.k C p.x p.y) u y)
    (i : Axis d I) : -((budget C p.n+1 : ℕ) : ℤ) ≤ (y.tape i).pos ∧ (y.tape i).pos ≤ budget C p.n+1 := by
  obtain ⟨s,hs,init⟩ := launch d C p post q
  by_cases h : u ≤ s
  · obtain ⟨lo,hi⟩ := head_excursion run i
    have pos : ((initialMachine (Q:=Q) d p.k C p.x p.y).tape i).pos = 0 := rfl
    rw [pos] at lo hi
    omega
  · obtain ⟨mid,front,tail⟩ := trace_split run (k:=s) (by omega)
    rw [trace_endpoint_unique front init] at tail
    obtain ⟨z,hz,rfl⟩ := expose_reflect _ post q _ _ tail
    have sizes : StagingProtection.Rpub C p.n + p.n ≤ budget C p.n := by
      unfold StagingProtection.Rpub StagingOuter.radius budget
      nlinarith
    rcases i with (_|_)|i
    · change -((budget C p.n+1 : ℕ) : ℤ) ≤ (p.n : ℤ) ∧ (p.n : ℤ) ≤ budget C p.n+1
      omega
    · change -((budget C p.n+1 : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ budget C p.n+1
      omega
    · have := bound hz i
      change -((budget C p.n+1 : ℕ) : ℤ) ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ budget C p.n+1
      omega

end StagingStartup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupCandidate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Raw-input candidate family for the uniform schedule

The split exponent belongs to finite control. Every attempt begins with two
bare binary strings and a separator on the public input. A halt returns the
whole padded product on a separate public output tape. The common space
bound also covers an aborted guard and an inadmissible split.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingStartupCandidate

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline Filter
open ChunkControl (Driver)
open ChunkTask ChunkLoop ChunkPhases
open StagingProtection (Cell Tapes)

variable {I Q : Type} [Fintype I] [DecidableEq I] (d : Driver)

variable [DecidableEq (StagingControl.Letter d)]

omit [Fintype I] [DecidableEq I] [DecidableEq (StagingControl.Letter d)] in
theorem installed (C n : ℕ) (s : List Ltr) :
    StagingStartup.staged (I:=I) d (entry (I:=I) (Q:=Q) d) C n s =
      StagingProtection.initial d C n s := rfl

/-- Any successful post-startup computation executes from the ordinary
one-tape initial configuration with only the common linear startup cost. -/
theorem execute (C : ℕ) (m : Operands → Word) (g : Rule Public.Letter Q (Index I)) (q : Q)
    (p : Input) {t} (h : StagingProduct.Returns d C m g q p t) :
    ∃ u ≤ StagingStartup.budget C p.n+1+t, ∃ z,
      Trace (advance (rule d p.k C g q)) (initial d p.k C p.x p.y) u z ∧
      advance (rule d p.k C g q) z = none ∧
      whole (StagingProtection.blank d) ((answer m p).map (StagingProtection.bit d)) (z.tape (.inr none)) := by
  obtain ⟨y,tr,halt,out⟩ := StagingReject.success d C m g q p t h
  have hist : Trace (advance (StagingReject.successful d g q))
      (StagingStartup.staged d (entry d) C p.n (input p)) t y := by
    rw [installed]
    exact tr.1
  obtain ⟨u,hu,actual,stop⟩ := StagingStartup.execute d C p _ _ hist halt
  exact ⟨u,hu,_,actual,stop,out⟩

/-- Every halt at every fixed split returns the properly padded product.
Oversized exponents are excluded by their physical stationary rejection loop. -/
theorem sound (k C : ℕ) (m : Operands → Word) (g : Rule Public.Letter Q (Index I)) (q : Q)
    (T S : ℕ → ℕ) (ctl : ∀ p : Input, StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p
      ((answer m p).map Ltr.bit))
    (callee : StagingCall.Computes g q m T S) (width : StagingProduct.HasWidth m)
    (correct : StagingProduct.Multiplies m) (x y : Word) (same : y.length = x.length)
    {t z} (hist : Trace (advance (rule d k C g q)) (initial d k C x y) t z)
    (halt : advance (rule d k C g q) z = none) :
    ∃ w : Word, whole (StagingProtection.blank d) (w.map (StagingProtection.bit d)) (z.tape (.inr none)) ∧
      w.length = 2*x.length ∧ bitValue w = bitValue x * bitValue y := by
  by_cases fit : 2^k ≤ x.length
  · let p : Input := ⟨x,y,k,same,fit⟩
    obtain ⟨_,_,v,tr,stop,eq⟩ := StagingStartup.reflect d C p (StagingReject.successful d g q) (entry d) hist halt
    rw [installed] at tr
    rw [eq]
    exact ⟨_,StagingReject.sound d C m p g q T S (ctl p) callee width correct tr stop⟩
  · exact False.elim ((StagingStartup.oversize_ne_halt d k C (StagingReject.successful d g q) (entry d)
      x y (by omega) hist) halt)

theorem prefix_within (k C : ℕ) (g : Rule Public.Letter Q (Index I)) (q : Q)
    (x y : Word) (same : y.length = x.length) {t z}
    (hist : Trace (advance (rule d k C g q)) (initial d k C x y) t z) (i : StagingStartup.Axis d I) :
    -((StagingStartup.budget C x.length+1 : ℕ):ℤ) ≤ (z.tape i).pos ∧
      (z.tape i).pos ≤ StagingStartup.budget C x.length+1 := by
  by_cases fit : 2^k ≤ x.length
  · let p : Input := ⟨x,y,k,same,fit⟩
    apply StagingStartup.prefix_fit d C p (StagingReject.successful d g q) (entry d) _ hist i
    intro a v h j
    rw [installed] at h
    obtain ⟨_,_,tr⟩ := StagingReject.reflect _ _ h
    exact StagingProtection.prefix_within d C p.n (input p) (StagingProduct.digit d g q) StagingDigit.start tr j
  · have small := StagingStartup.oversize_prefix d k C (StagingReject.successful d g q) (entry d)
      x y (by omega) hist i
    have size : x.length ≤ StagingStartup.budget C x.length := by unfold StagingStartup.budget; nlinarith
    omega

/-- The initialization clock is absorbed into the selected candidate's
original logarithmic rate on all positive input lengths. -/
theorem startup_rate (C n t u : ℕ) (e H : ℝ) (hn : 1 ≤ n) (he : 0 ≤ e)
    (source : ((t+1:ℕ):ℝ) ≤ H*n*logScale n^e)
    (cost : u ≤ StagingStartup.budget C n+1+t) :
    ((u+1:ℕ):ℝ) ≤ (H+(2*(24*(C+50)+77)+1 : ℕ))*n*logScale n^e := by
  let B := 24*(C+50)+77
  have extra : StagingStartup.budget C n+1 ≤ (2*B+1)*n := by
    change B*(n+1)+1 ≤ (2*B+1)*n
    have := Nat.mul_le_mul_left B hn
    nlinarith
  have sum : u+1 ≤ (2*B+1)*n+(t+1) := by omega
  have sumR : (u+1:ℝ) ≤ (2*B+1)*n+(t+1) := by exact_mod_cast sum
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ logScale n^e := Real.one_le_rpow (by unfold logScale; linarith [Real.log_nonneg hn']) he
  have lin : (2*(B:ℝ)+1)*n ≤ (2*(B:ℝ)+1)*n*logScale n^e :=
    le_mul_of_one_le_right (by positivity) hlog
  rw [Nat.cast_add,Nat.cast_one] at source ⊢
  change (u:ℝ)+1 ≤ (H+((2*B+1:ℕ):ℝ))*n*logScale n^e
  push_cast
  linarith only [sumR,source,lin]

/-- For each candidate with a linear-space digit implementation and the
indicated logarithmic exponent, one hardcoded split succeeds on all large
equal-width ordinary input pairs. This includes the initial tape preparation. -/
theorem selected (C : ℕ) (m : Operands → Word) (g : Rule Public.Letter Q (Index I)) (q : Q)
    (T S : ℕ → ℕ) (ctl : ∀ p : Input, StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p
      ((answer m p).map Ltr.bit))
    (callee : StagingCall.Computes g q m T S) (width : StagingProduct.HasWidth m)
    (correct : StagingProduct.Multiplies m) (L : ℕ) (linear : ∀ᶠ u : ℕ in atTop, S u ≤ L*(u+1))
    (e A : ℝ) (he : 0 ≤ e) (hA : 0 ≤ A)
    (time : ∀ᶠ u : ℕ in atTop, (T u : ℝ) ≤ A*u*logScale u^e) :
    ∃ k : ℕ, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : Word, x.length = n → y.length = n →
      ∃ t z w, ((t+1:ℕ):ℝ) ≤ H*n*logScale n^e ∧
        Trace (advance (rule d k C g q)) (initial d k C x y) t z ∧ advance (rule d k C g q) z = none ∧
        whole (StagingProtection.blank d) (w.map (StagingProtection.bit d)) (z.tape (.inr none)) ∧
        w.length = 2*n ∧ bitValue w = bitValue x * bitValue y := by
  obtain ⟨k,H,hH,late⟩ := StagingProduct.selected d C m g q T S ctl callee width correct L linear e A he hA time
  refine ⟨k,H+((2*(24*(C+50)+77)+1:ℕ):ℝ),by positivity,?_⟩
  filter_upwards [late,eventually_ge_atTop (1:ℕ)] with n hs hn
  intro x y hx hy
  let p : Input := ⟨x,y,k,hy.trans hx.symm,hx ▸ hs.1⟩
  obtain ⟨t,ht,ret⟩ := hs.2 p hx rfl
  obtain ⟨u,hu,z,tr,stop,out⟩ := execute d C m g q p ret
  have spec := answer_spec m correct p
  change u ≤ StagingStartup.budget C x.length+1+t at hu
  rw [hx] at hu
  exact ⟨u,z,answer m p,startup_rate C n t u e H hn he ht hu,tr,stop,out,
    spec.1.trans (congrArg (2*·) hx),spec.2⟩

end StagingStartupCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingComparisonPositive
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Positive generated comparisons on the common physical bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingComparisonPositive

open IntegerMultiplication TM Code Bits CommonAlphabet Filter Generator
open Generator.Staged (positive positiveStart fullFast)
open StagingFallback (Axes inp out)
open ChunkControl (Driver)
open ChunkTask ChunkLoop ChunkPhases

variable {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type}
    (d : Driver) [DecidableEq (StagingControl.Letter d)] (C : ℕ)
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)

local notation "B" => StagingProtection.blank d
local notation "b" => StagingProtection.bit d

theorem prefix_within (l : ℕ) (x y : Word) (same : y.length = x.length) {t z}
    (hist : Trace (advance (fullFast d C g e l)) (initial (Q:=Q) d C l x y) t z)
    (i : Axes d I) :
    -((StagingStartup.budget C x.length+1 : ℕ):ℤ) ≤ (z.tape i).pos ∧
      (z.tape i).pos ≤ StagingStartup.budget C x.length+1 := by
  apply StagingFallbackRoute.positive_prefix d I (positive d C g e l) _ x y _ hist i
  intro k v run j
  exact StagingStartupCandidate.prefix_within d (IndexedRules.split l) C _ _ x y same run j

theorem visited (l : ℕ) (x y : Word) (same : y.length = x.length) (clock : ℕ) :
    VisitsAtMost (fullFast d C g e l) (initial (Q:=Q) d C l x y) clock (D d I C*(x.length+1)) := by
  classical
  let _ : Fintype (Axes d I) := Fintype.ofFinite _
  let R := StagingStartup.budget C x.length+1
  obtain ⟨cells,size,cover⟩ := visitsAtMost_of_common_fence (steps:=clock) (-(R:ℤ)) (R:ℤ)
    (fun _ _ _ run i => prefix_within d C g e l x y same run i)
  refine ⟨cells,size.trans ?_,cover⟩
  rw [← Nat.card_eq_fintype_card,show ((R:ℤ)+1-(-(R:ℤ))).toNat = 2*R+1 by omega]
  unfold D
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  dsimp [R,StagingStartup.budget]
  nlinarith

/-- An arbitrary generated positive halt publishes the full product. This
applies to all equal-width inputs and imposes no space-fit hypothesis. -/
theorem sound (l : ℕ) (m : Operands → Word) (T S : ℕ → ℕ)
    (ctl : ∀ p : ChunkTask.Input, StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p
      ((answer m p).map Ltr.bit))
    (callee : StagingCall.Computes (g (IndexedRules.template l)) (e (IndexedRules.template l)) m T S)
    (width : StagingProduct.HasWidth m) (correct : StagingProduct.Multiplies m)
    (x y : Word) (same : y.length = x.length) {t z}
    (hist : Trace (advance (fullFast d C g e l)) (initial (Q:=Q) d C l x y) t z)
    (halt : advance (fullFast d C g e l) z = none) :
    ∃ w : Word, whole B (w.map b) (z.tape (out d I)) ∧ w.length = 2*x.length ∧
      bitValue w = bitValue x * bitValue y := by
  obtain ⟨v,tr,stop,rfl,_,_,_⟩ := StagingFallbackRoute.positive_halt d I (positive d C g e l)
    (positiveStart d C l) x y hist halt
  obtain ⟨w,hw,hl,hv⟩ := StagingStartupCandidate.sound d (IndexedRules.split l) C m _ _ T S
    ctl callee width correct x y same tr stop
  exact ⟨w,hw,hl,hv⟩

private theorem reindex {j j' k k' n : ℕ} {x y : Word} {E H : ℝ} (hj : j = j') (hk : k = k')
    (h : LocalFinishes d C (g j) (e j) k n x y E H) :
    LocalFinishes d C (g j') (e j') k' n x y E H := by
  subst j' k'
  exact h

private theorem finishes (l n : ℕ) (x y : Word) (hx : x.length = n) (hy : y.length = n) (E H : ℝ)
    (h : LocalFinishes d C (g (IndexedRules.template l)) (e (IndexedRules.template l))
      (IndexedRules.split l) n x y E H) : Finishes d C g e l n x y E H := by
  obtain ⟨t,z,w,ht,run,stop,word,width,value⟩ := h
  have same := hy.trans hx.symm
  have localRun : FencedRun (positive d C g e l) (fun _ => -((StagingStartup.budget C n+1:ℕ):ℤ))
      (fun _ => ((StagingStartup.budget C n+1:ℕ):ℤ))
      (StagingStartupCandidate.initial d (IndexedRules.split l) C x y) t z :=
    ⟨run,fun _ _ _ hz i => hx ▸ StagingStartupCandidate.prefix_within d _ C _ _ x y same hz i⟩
  obtain ⟨physical,halt,output⟩ := StagingFallbackRoute.positive_run d I (positive d C g e l)
    (positiveStart d C l) x y w localRun stop word
  exact ⟨t,_,w,ht,physical,halt,output,width,value,hx ▸ visited d C g e l x y same t⟩

/-- For the positive template numbered `j+1`, one fixed index `Nat.pair j k`
meets the indicated rate on all sufficiently large equal-width pairs. -/
theorem selected (j : ℕ) (m : Operands → Word) (T S : ℕ → ℕ)
    (ctl : ∀ p : ChunkTask.Input, StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C m p
      ((answer m p).map Ltr.bit))
    (callee : StagingCall.Computes (g (j+1)) (e (j+1)) m T S)
    (width : StagingProduct.HasWidth m) (correct : StagingProduct.Multiplies m)
    (L : ℕ) (linear : ∀ᶠ u : ℕ in atTop, S u ≤ L*(u+1))
    (E A : ℝ) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (time : ∀ᶠ u : ℕ in atTop, (T u : ℝ) ≤ A*u*logScale u^E) :
    ∃ k : ℕ, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : Word, x.length = n → y.length = n →
      Finishes d C g e (Nat.pair j k) n x y E H := by
  obtain ⟨k,H,hH,late⟩ := StagingStartupCandidate.selected d C m _ _ T S ctl callee width correct
    L linear E A hE hA time
  refine ⟨k,H,hH,?_⟩
  filter_upwards [late] with n good
  intro x y hx hy
  apply finishes d C g e _ n x y hx hy E H
  exact reindex d C g e (IndexedRules.template_pair j k).symm (IndexedRules.split_pair j k).symm
    (good x y hx hy)

end StagingComparisonPositive

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingFallbackComparison
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The literal common-alphabet schoolbook comparison at index zero -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingFallback

open IntegerMultiplication TM ScheduleMachine GeneratorInputRun Uniform.IndexedSlot
open ChunkControl (Driver)
open scoped Classical

variable (d : Driver) (I : Type) [Finite I]

omit [Finite I] in
theorem sound (n : ℕ) (x : ScheduleMachine.Input n) {u z}
    (hist : Trace (advance (machine d I)) (input d I n x) u z) (halt : advance (machine d I) z = none) :
    ∃ w, Source.Valid n x w ∧ whole (ports d I).blank (w.map (ports d I).bit) (z.tape (ports d I).out) := by
  obtain ⟨t,y,_,run,stop,out⟩ := runs_q684 d I n x
  obtain ⟨_,rfl⟩ := halting_trace_unique hist halt run.1 stop
  let a := (xbits x,ybits x)
  refine ⟨Lea.answer a,?_,?_⟩
  · exact (ProductRecovery.product_postcondition_iff _ _ _ (xbits_length x) (ybits_length x)).mpr rfl
  · rw [out]
    rfl

theorem completes (n : ℕ) (x : ScheduleMachine.Input n) :
    ∃ t y, t+1 ≤ time*(n+1)^2 ∧ Trace (advance (machine d I)) (input d I n x) t y ∧
      advance (machine d I) y = none ∧ VisitsAtMost (machine d I) (input d I n x) t (cells d I*(n+1)) := by
  let : Fintype (Axes d I) := Fintype.ofFinite _
  obtain ⟨t,y,ht,path,halt,_⟩ := runs_q684 d I n x
  refine ⟨t,y,ht,path.1,halt,?_⟩
  obtain ⟨v,card,covered⟩ := visitsAtMost_of_common_fence
    (-((space*(n+1):ℕ):ℤ)) (((space*(n+1):ℕ):ℤ)) path.2
  refine ⟨v,card.trans ?_,covered⟩
  unfold cells
  rw [Nat.card_eq_fintype_card,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  let b := space*(n+1)
  change ((b:ℤ)+1-(-b)).toNat ≤ _
  rw [show ((b:ℤ)+1-(-b)).toNat = 2*b+1 by omega]
  dsimp only [b]
  nlinarith

end StagingFallback

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingComparisons
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Comparison certificates for the very same indexed programs whose ROMs are emitted -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged

open IntegerMultiplication TM CommonAlphabet Filter ScheduleMachine GeneratorInputRun
open ChunkControl (Driver)
open scoped Classical

private theorem enlarge {A Q I : Type} {m : Rule A Q I} {x t B n} (D : ℕ) (h : B ≤ D)
    (visited : VisitsAtMost m x t (B*(n+1))) : VisitsAtMost m x t (D*(n+1)) := by
  obtain ⟨v,size,cover⟩ := visited
  exact ⟨v,size.trans (Nat.mul_le_mul_right _ h),cover⟩

/-- The zero code is the ordinary polynomial multiplier. All positive codes
are sound. Each target exponent needs just one template with eventual
linear digit space and that exponent; the other templates can use arbitrary
space. The finite alphabet and the linear space coefficient are shared. -/
theorem comparisons_q684_oai {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type}
    (d : Driver) (C : ℕ) (ctl : StagingLiteral.Spec d C)
    (q : ∀ j, CNumbering (Q j)) (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)
    (T S : ℕ → ℕ → ℕ)
    (all : ∀ j, StagingCall.Computes (g j) (e j) Lea.answer (T j) (S j))
    (good : ∀ h : ℕ, ∃ (j L : ℕ) (A : ℝ), 0 ≤ A ∧
      (∀ᶠ n : ℕ in atTop, S (j+1) n ≤ L*(n+1)) ∧
      ∀ᶠ n : ℕ in atTop, (T (j+1) n : ℝ) ≤ A*n*logScale n^((1:ℝ)/2+1/(h+2:ℝ))) :
    (programs d C q g e).Comparisons (StagingFallback.ports d I) (coverage d I C) StagingFallback.time 2 := by
  let : DecidableEq (StagingControl.Letter d) := Classical.decEq _
  have width : StagingProduct.HasWidth Lea.answer := fun _ => Lea.date_length _
  have correct : StagingProduct.Multiplies Lea.answer := fun a => Lea.value_answer a.property.1
  refine ⟨?_,?_,?_⟩
  · intro i n x t y hist halt
    cases i with
    | zero => exact StagingFallback.sound d I n x hist halt
    | succ l =>
      obtain ⟨w,out,len,val⟩ := StagingComparisonPositive.sound d C g e l Lea.answer
        (T (IndexedRules.template l)) (S (IndexedRules.template l)) ctl (all _) width correct
        (xbits x) (ybits x) (by simp) hist halt
      exact ⟨w,⟨by simpa using len,val⟩,out⟩
  · intro n x
    obtain ⟨t,y,ht,run,halt,vis⟩ := StagingFallback.completes d I n x
    exact ⟨t,⟨y,run,halt,enlarge _ (Nat.le_max_left ..) vis⟩,ht⟩
  · intro h
    obtain ⟨j,L,A,hA,linear,time⟩ := good h
    obtain ⟨k,H,hH,late⟩ := StagingComparisonPositive.selected d C g e j Lea.answer
      (T (j+1)) (S (j+1)) ctl (all _) width correct L linear _ A (by positivity) hA time
    refine ⟨Nat.pair j k+1,H,hH,?_⟩
    filter_upwards [late] with n fit
    intro x
    obtain ⟨t,y,_,ht,path,halt,_,_,_,vis⟩ := fit (xbits x) (ybits x) (xbits_length x) (ybits_length x)
    exact ⟨t,⟨y,path.1,halt,enlarge _ (Nat.le_max_right ..) vis⟩,ht⟩

end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.Generator.Staged.comparisons_q684_oai := @OAI.Computability.NearSquareRoot.Generator.Staged.comparisons_q684_oai
