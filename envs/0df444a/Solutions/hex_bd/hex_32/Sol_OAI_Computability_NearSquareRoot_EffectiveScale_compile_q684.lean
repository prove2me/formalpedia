-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.EffectiveScale.compile_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:13.031193+00:00
-- url     : https://prove2.me/submissions/215d8400-0fbd-49f4-8a5e-87b5052a567b

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_a4.hex_c7.Def_OAIQ684N021

section
-- module Solutions.OAIQ684N.NearSquareRoot_CartesianSize
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Encoded volumes of Cartesian-product rows

Replicating the right input and then storing all pairs costs one copy of
each encoded entry for every choice in the other input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Cartesian

open IntegerMultiplication.Code

variable {X Y : Type*} [Codec X] [Codec Y]

/-- Encoded size of all pairs in a row with fixed first entry. -/
theorem size_pair_row (x : X) (r : List Y) :
    size (r.map fun y => (x, y)) = size r + r.length * (size x + 1) := by
  induction r with
  | nil => simp
  | cons y r ih => simp [ih, Nat.add_mul]; omega

/-- The intermediate rows, their individual processing budgets, and the list
of output rows fit within three times the Cartesian traversal budget. -/
theorem cartesian_row_budget (l : List X) (r : List Y) :
    size (l.map fun x => (x, r)) +
      costSum (fun z : X × List Y => (z.2.length + 1) * size z.1 + size z.2)
        (l.map fun x => (x, r)) +
      size (l.map fun x => r.map fun y => (x, y)) ≤
      3 * (size l * (r.length + 1) + size r * (l.length + 1) + 1) := by
  induction l with
  | nil => simp; omega
  | cons x l ih =>
    simp only [List.map_cons, costSum_cons, size_cons, size_prod, size_pair_row,
      List.length_cons]
    nlinarith

end Cartesian

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterWitness
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Register bounds for concrete command witnesses

The P192 `Task` and the bounded-space variant both assert the existence of a
command. `Checked` records, for the same command, a bound on the registers it
uses; Lean checks the bound at every introduced command, including all the
branches of each inspection.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterWitness
open IntegerMultiplication Code CommonRegisters

theorem forget {R : ℕ} {P : Cmd → Prop} (h : Checked R P) : ∃ c, P c := by
  obtain ⟨c,_,hc⟩ := h
  exact ⟨c,hc⟩

theorem combine {R : ℕ} {P : Cmd → Prop} {Q : Prop} (h : Checked R P)
    (f : ∀ c, Within R c → P c → Q) : Q := by
  obtain ⟨c,hR,hc⟩ := h
  exact f c hR hc

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterConstructors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-register constructors for P192 commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterWitness
open IntegerMultiplication Code

namespace Easy
variable {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z] {R : ℕ}
variable {f : X → Y} {g : Y → Z}

theorem identity : Easy R (id (α := X)) :=
  (
      Exists.intro Prog.pass
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R Prog.pass),
          Exists.intro 1 fun (x : X) (env : Env) (r : Deck) =>
            Fits.mono (Fits.pass (pile 0 (send x) r))
              (Eq.mpr (id (congrArg (fun (_a : ℕ) => 1 ≤ _a) (one_mul (size x + 1)))) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≤ size x + 1)))⟩)

theorem compose (h : Easy R f) (e : Easy R g) : Easy R (fun x => g (f x)) :=
  (
      Exists.elim (Easy.length (forget h)) fun (w : ℕ) (hw : ∀ (x : X), size (f x) ≤ w * size x) =>
        combine
          (combine h
            fun (w : Cmd) (within : CommonRegisters.Within R w)
              (hw :
                ∃ (C : ℕ),
                  ∀ (x : X) (env : Env), Fits.value env w 0 (send x) ((fun (x : X) => send (f x)) x) (C * (size x + 1))) =>
            Exists.elim hw
              fun (w_1 : ℕ)
                (hw :
                  ∀ (x : X) (env : Env), Fits.value env w 0 (send x) ((fun (x : X) => send (f x)) x) (w_1 * (size x + 1))) =>
              combine
                (combine e
                  fun (w : Cmd) (within : CommonRegisters.Within R w)
                    (hw :
                      ∃ (C : ℕ),
                        ∀ (x : Y) (env : Env),
                          Fits.value env w 0 (send x) ((fun (x : Y) => send (g x)) x) (C * (size x + 1))) =>
                  Exists.elim hw
                    fun (w_2 : ℕ)
                      (hw :
                        ∀ (x : Y) (env : Env),
                          Fits.value env w 0 (send x) ((fun (x : Y) => send (g x)) x) (w_2 * (size x + 1))) =>
                    Exists.intro w ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w), Exists.intro w_2 fun (x : X) => hw (f x)⟩)
                fun (w_2 : Cmd) (within : CommonRegisters.Within R w_2)
                  (hw_1 :
                    ∃ (C : ℕ),
                      ∀ (x : X) (env : Env),
                        Fits.value env w_2 0 ((fun (x : X) => send (f x)) x) ((fun (x : X) => send ((g ∘ f) x)) x)
                          (C * ((fun (i : X) => size (f i)) x + 1))) =>
                Exists.elim hw_1
                  fun (w_3 : ℕ)
                    (hw_2 :
                      ∀ (x : X) (env : Env),
                        Fits.value env w_2 0 ((fun (x : X) => send (f x)) x) ((fun (x : X) => send ((g ∘ f) x)) x)
                          (w_3 * ((fun (i : X) => size (f i)) x + 1))) =>
                  Exists.intro (Prog.join w w_2)
                    ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join w w_2)),
                      Exists.intro (w_1 + w_3 + 2) fun (x : X) (env : Env) (y : Deck) =>
                        Fits.mono (Fits.join (hw x env y) (hw_2 x env y))
                          (Eq.mpr
                            (id
                              (congrArg
                                (fun (_a : ℕ) => w_1 * (size x + 1) + w_3 * ((fun (i : X) => size (f i)) x + 1) + 2 ≤ _a)
                                (Nat.add_mul (w_1 + w_3) 2 (size x + (fun (i : X) => size (f i)) x + 1))))
                            (Eq.mpr
                              (id
                                (congrArg
                                  (fun (_a : ℕ) =>
                                    w_1 * (size x + 1) + w_3 * ((fun (i : X) => size (f i)) x + 1) + 2 ≤
                                      _a + 2 * (size x + (fun (i : X) => size (f i)) x + 1))
                                  (Nat.add_mul w_1 w_3 (size x + (fun (i : X) => size (f i)) x + 1))))
                              (have hx :=
                                Nat.mul_le_mul_left w_1 ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : size x + 1 ≤ size x + (fun (i : X) => size (f i)) x + 1));
                              have hy :=
                                Nat.mul_le_mul_left w_3
                                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (fun (i : X) => size (f i)) x + 1 ≤ size x + (fun (i : X) => size (f i)) x + 1));
                              (by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : w_1 * (size x + 1) ≤ w_1 * (size x + (fun (i : X) => size (f i)) x + 1) → w_3 * ((fun (i : X) => size (f i)) x + 1) ≤ w_3 * (size x + (fun (i : X) => size (f i)) x + 1) → w_1 * (size x + 1) + w_3 * ((fun (i : X) => size (f i)) x + 1) + 2 ≤ w_1 * (size x + (fun (i : X) => size (f i)) x + 1) + w_3 * (size x + (fun (i : X) => size (f i)) x + 1) + 2 * (size x + (fun (i : X) => size (f i)) x + 1))
                                hx hy)))⟩)
          fun (w_1 : Cmd) (within : CommonRegisters.Within R w_1)
            (hw_1 :
              ∃ (C : ℕ),
                ∀ (x : X) (env : Env),
                  Fits.value env w_1 0 (send x) ((fun (x : X) => send ((g ∘ f) x)) x)
                    (C * ((fun (i : X) => size i + size (f i)) x + 1))) =>
          Exists.elim hw_1
            fun (w_2 : ℕ)
              (hw_2 :
                ∀ (x : X) (env : Env),
                  Fits.value env w_1 0 (send x) ((fun (x : X) => send ((g ∘ f) x)) x)
                    (w_2 * ((fun (i : X) => size i + size (f i)) x + 1))) =>
            Exists.intro w_1
              ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w_1),
                Exists.intro (w_2 * (1 + w + 1)) fun (i : X) (env : Env) (r : Deck) =>
                  Fits.mono (hw_2 i env r)
                    (Eq.mpr
                      (id
                        (congrArg (LE.le (w_2 * ((fun (i : X) => size i + size (f i)) i + 1)))
                          (Nat.mul_assoc w_2 (1 + w + 1) (size i + 1))))
                      (Nat.mul_le_mul_left w_2
                        ((fun (x : X) =>
                            have hh :=
                              (fun (x : X) =>
                                  Eq.mpr (id (congrArg (fun (_a : ℕ) => size x + size (f x) ≤ _a) (Nat.add_mul 1 w (size x))))
                                    (Eq.mpr
                                      (id
                                        (congrArg (fun (_a : ℕ) => size x + size (f x) ≤ _a + w * size x)
                                          (Nat.one_mul (size x))))
                                      (Nat.add_le_add_left (hw x) (size x))))
                                x;
                            Eq.mpr
                              (id
                                (congrArg (fun (_a : ℕ) => (fun (i : X) => size i + size (f i)) x + 1 ≤ _a)
                                  (Nat.add_mul (1 + w) 1 (size x + 1))))
                              (Eq.mpr
                                (id
                                  (congrArg
                                    (fun (_a : ℕ) => (fun (i : X) => size i + size (f i)) x + 1 ≤ _a + 1 * (size x + 1))
                                    (Nat.mul_add (1 + w) (size x) 1)))
                                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (fun (i : X) => size i + size (f i)) x ≤ (1 + w) * size x → (fun (i : X) => size i + size (f i)) x + 1 ≤ (1 + w) * size x + (1 + w) * 1 + 1 * (size x + 1))
                                  hh)))
                          i)))⟩)

theorem fst (hR : 4 ≤ R) : Easy R (Prod.fst : X × Y → X) :=
  (
      combine
        (combine
          (combine
            (Exists.intro
              (splitRoot 0 (fun (x : Bool) => Prog.pass)
                (Prog.join (move 0 1 2) (Prog.join (move 0 3 2) (Prog.join (move 1 0 2) (Prog.join (move 3 0 2) (pack 0))))))
              ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (splitRoot 0 (fun (x : Bool) => Prog.pass) (Prog.join (move 0 1 2) (Prog.join (move 0 3 2) (Prog.join (move 1 0 2) (Prog.join (move 3 0 2) (pack 0))))))),
                Exists.intro 90 fun (x : X × Y) (env : Env) (r : Deck) =>
                  have h₁ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) ((fun (x : X × Y) => send x.1) x) env
                      (pile 0 ((fun (x : X × Y) => send x.2) x) r);
                  have h₂ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 3)) ((fun (x : X × Y) => send x.2) x) env
                      (pile 1 ((fun (x : X × Y) => send x.1) x) r);
                  have h₃ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) ((fun (x : X × Y) => send x.1) x) env
                      (pile 3 ((fun (x : X × Y) => send x.2) x) r);
                  have h₄ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 3 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) ((fun (x : X × Y) => send x.2) x) env
                      (pile 0 ((fun (x : X × Y) => send x.1) x) r);
                  Fits.mono
                    (fits_pair
                      (Fits.join
                        (Eq.mp
                          (congrArg
                            (fun (_a : Deck) =>
                              Fits env (move 0 1 2)
                                (pile 0 ((fun (x : X × Y) => send x.1) x) (pile 0 ((fun (x : X × Y) => send x.2) x) r)) _a
                                (42 * ((fun (x : X × Y) => send x.1) x).count))
                            (pile_comm 1 ((fun (x : X × Y) => send x.1) x) r 0 ((fun (x : X × Y) => send x.2) x)
                              ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                          h₁)
                        (Fits.join
                          (Eq.mp
                            (congrArg
                              (fun (_a : Deck) =>
                                Fits env (move 0 3 2)
                                  (pile 0 ((fun (x : X × Y) => send x.2) x) (pile 1 ((fun (x : X × Y) => send x.1) x) r)) _a
                                  (42 * ((fun (x : X × Y) => send x.2) x).count))
                              (pile_comm 3 ((fun (x : X × Y) => send x.2) x) r 1 ((fun (x : X × Y) => send x.1) x)
                                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 3 ≠ 1))))
                            h₂)
                          (Fits.join
                            (Eq.mp
                              (congrArg
                                (fun (_a : Deck) =>
                                  Fits env (move 1 0 2)
                                    (pile 1 ((fun (x : X × Y) => send x.1) x) (pile 3 ((fun (x : X × Y) => send x.2) x) r)) _a
                                    (42 * ((fun (x : X × Y) => send x.1) x).count))
                                (pile_comm 0 ((fun (x : X × Y) => send x.1) x) r 3 ((fun (x : X × Y) => send x.2) x)
                                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 3))))
                              h₃)
                            (Fits.join h₄
                              (fits_pack ((fun (x : X × Y) => send x.2) x) ((fun (x : X × Y) => send x.1) x) r 0 env))))))
                    (id
                      ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * ((fun (x : X × Y) => send x.1) x).count + (42 * ((fun (x : X × Y) => send x.2) x).count + (42 * ((fun (x : X × Y) => send x.1) x).count + (42 * ((fun (x : X × Y) => send x.2) x).count + 1 + 2) + 2) + 2) + 2 + 4 ≤ 90 * (((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count + 1))))⟩)
            fun (w : Cmd) (within : CommonRegisters.Within R w)
              (hw :
                ∃ (C : ℕ),
                  ∀ (x : X × Y) (env : Env),
                    Fits.value env w 0
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                      (C *
                        ((fun (x : X × Y) =>
                              ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                            x +
                          1))) =>
            Exists.elim hw
              fun (w_1 : ℕ)
                (hw :
                  ∀ (x : X × Y) (env : Env),
                    Fits.value env w 0
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                      (w_1 *
                        ((fun (x : X × Y) =>
                              ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                            x +
                          1))) =>
              combine
                (Exists.intro (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))
                  ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))),
                    Exists.intro 22 fun (x : X × Y) (env : Env) (r : Deck) =>
                      Fits.mono
                        (fits_pair
                          (fits_discard 0 ((fun (x : X × Y) => send x.2) x) env (pile 0 ((fun (x : X × Y) => send x.1) x) r)))
                        (id
                          ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 17 * ((fun (x : X × Y) => send x.2) x).count + 4 ≤ 22 * (((fun (x : X × Y) => send x.2) x).count + 1))))⟩)
                fun (w_2 : Cmd) (within : CommonRegisters.Within R w_2)
                  (hw_1 :
                    ∃ (C : ℕ),
                      ∀ (x : X × Y) (env : Env),
                        Fits.value env w_2 0
                          ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                          ((fun (x : X × Y) => send x.1) x)
                          (C * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1))) =>
                Exists.elim hw_1
                  fun (w_3 : ℕ)
                    (hw_2 :
                      ∀ (x : X × Y) (env : Env),
                        Fits.value env w_2 0
                          ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                          ((fun (x : X × Y) => send x.1) x)
                          (w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1))) =>
                  Exists.intro (Prog.join w w_2)
                    ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join w w_2)),
                      Exists.intro (w_1 + w_3 + 2) fun (x : X × Y) (env : Env) (y : Deck) =>
                        Fits.mono (Fits.join (hw x env y) (hw_2 x env y))
                          (Eq.mpr
                            (id
                              (congrArg
                                (fun (_a : ℕ) =>
                                  w_1 *
                                          ((fun (x : X × Y) =>
                                                ((fun (x : X × Y) => send x.1) x).count +
                                                  ((fun (x : X × Y) => send x.2) x).count)
                                              x +
                                            1) +
                                        w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) +
                                      2 ≤
                                    _a)
                                (Nat.add_mul (w_1 + w_3) 2
                                  ((fun (x : X × Y) =>
                                          ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                                        x +
                                      (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x +
                                    1))))
                            (Eq.mpr
                              (id
                                (congrArg
                                  (fun (_a : ℕ) =>
                                    w_1 *
                                            ((fun (x : X × Y) =>
                                                  ((fun (x : X × Y) => send x.1) x).count +
                                                    ((fun (x : X × Y) => send x.2) x).count)
                                                x +
                                              1) +
                                          w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) +
                                        2 ≤
                                      _a +
                                        2 *
                                          ((fun (x : X × Y) =>
                                                  ((fun (x : X × Y) => send x.1) x).count +
                                                    ((fun (x : X × Y) => send x.2) x).count)
                                                x +
                                              (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x +
                                            1))
                                  (Nat.add_mul w_1 w_3
                                    ((fun (x : X × Y) =>
                                            ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                                          x +
                                        (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x +
                                      1))))
                              (have hx :=
                                Nat.mul_le_mul_left w_1
                                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + 1 ≤ (fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1));
                              have hy :=
                                Nat.mul_le_mul_left w_3
                                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1 ≤ (fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1));
                              (by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + 1) ≤ w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) → w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) ≤ w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) → w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + 1) + w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) + 2 ≤ w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) + w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) + 2 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1))
                                hx hy)))⟩)
          fun (w : Cmd) (within : CommonRegisters.Within R w)
            (hw :
              ∃ (C : ℕ),
                ∀ (x : X × Y) (env : Env),
                  Fits.value env w 0
                    ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                    ((fun (x : X × Y) => send x.1) x)
                    (C *
                      ((fun (x : X × Y) =>
                            ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count +
                              ((fun (x : X × Y) => send x.2) x).count)
                          x +
                        1))) =>
          Exists.elim hw
            fun (w_1 : ℕ)
              (hw :
                ∀ (x : X × Y) (env : Env),
                  Fits.value env w 0
                    ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                    ((fun (x : X × Y) => send x.1) x)
                    (w_1 *
                      ((fun (x : X × Y) =>
                            ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count +
                              ((fun (x : X × Y) => send x.2) x).count)
                          x +
                        1))) =>
            Exists.intro w
              ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w),
                Exists.intro (w_1 * 2) fun (i : X × Y) (env : Env) (r : Deck) =>
                  Fits.mono (hw i env r)
                    (Eq.mpr
                      (id
                        (congrArg
                          (LE.le
                            (w_1 *
                              ((fun (x : X × Y) =>
                                    ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count +
                                      ((fun (x : X × Y) => send x.2) x).count)
                                  i +
                                1)))
                          (Nat.mul_assoc w_1 2
                            ((fun (x : X × Y) =>
                                  ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                                i +
                              1))))
                      (Nat.mul_le_mul_left w_1
                        ((fun (x : X × Y) =>
                            (by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count + ((fun (x : X × Y) => send x.2) x).count + 1 ≤ 2 * (((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count + 1)))
                          i)))⟩)
        fun (w : Cmd) (within : CommonRegisters.Within R w)
          (hw :
            ∃ (C : ℕ),
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.1) x)
                  (C * ((fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1))) =>
        Exists.elim hw
          fun (w_1 : ℕ)
            (hw :
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.1) x)
                  (w_1 * ((fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1))) =>
          Exists.intro w
            ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w),
              Exists.intro (w_1 * 1) fun (i : X × Y) (env : Env) (r : Deck) =>
                Fits.mono (hw i env r)
                  (Eq.mpr
                    (id
                      (congrArg (LE.le (w_1 * ((fun (x : X × Y) => (send x.1).count + (send x.2).count) i + 1)))
                        (Nat.mul_assoc w_1 1 (size i + 1))))
                    (Nat.mul_le_mul_left w_1
                      ((fun (x : X × Y) =>
                          Eq.mpr
                            (id
                              (congrArg (fun (_a : ℕ) => (fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1 ≤ _a)
                                (one_mul (size x + 1))))
                            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (send x.1).count + (send x.2).count ≤ size x → (fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1 ≤ size x + 1)
                              ((fun (x : X × Y) =>
                                  id
                                    (of_eq_true
                                      (Eq.trans (propext (le_add_iff_nonneg_right (size x.1 + size x.2))) (eq_true zero_le))))
                                x)))
                        i)))⟩)

theorem snd (hR : 1 ≤ R) : Easy R (Prod.snd : X × Y → Y) :=
  (
      combine
        (Exists.intro (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))
          ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))),
            Exists.intro 22 fun (x : X × Y) (env : Env) (r : Deck) =>
              Fits.mono
                (fits_pair
                  (fits_discard 0 ((fun (x : X × Y) => send x.1) x) env (pile 0 ((fun (x : X × Y) => send x.2) x) r)))
                (id
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 17 * ((fun (x : X × Y) => send x.1) x).count + 4 ≤ 22 * (((fun (x : X × Y) => send x.1) x).count + 1))))⟩)
        fun (w : Cmd) (within : CommonRegisters.Within R w)
          (hw :
            ∃ (C : ℕ),
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.2) x)
                  (C * ((fun (x : X × Y) => (send x.1).count) x + 1))) =>
        Exists.elim hw
          fun (w_1 : ℕ)
            (hw :
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.2) x)
                  (w_1 * ((fun (x : X × Y) => (send x.1).count) x + 1))) =>
          Exists.intro w
            ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w),
              Exists.intro (w_1 * 1) fun (i : X × Y) (env : Env) (r : Deck) =>
                Fits.mono (hw i env r)
                  (Eq.mpr
                    (id
                      (congrArg (LE.le (w_1 * ((fun (x : X × Y) => (send x.1).count) i + 1)))
                        (Nat.mul_assoc w_1 1 (size i + 1))))
                    (Nat.mul_le_mul_left w_1
                      ((fun (x : X × Y) =>
                          Eq.mpr
                            (id
                              (congrArg (fun (_a : ℕ) => (fun (x : X × Y) => (send x.1).count) x + 1 ≤ _a)
                                (one_mul (size x + 1))))
                            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (send x.1).count ≤ size x → (fun (x : X × Y) => (send x.1).count) x + 1 ≤ size x + 1)
                              ((fun (x : X × Y) => id (id ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : size x.1 ≤ size x.1 + size x.2 + 1)))) x)))
                        i)))⟩)

theorem cons : Easy R (fun i : X × List X => i.1 :: i.2) :=
  (
      Exists.intro Prog.pass
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R Prog.pass),
          Exists.intro 1 fun (x : X × List X) (env : Env) (r : Deck) =>
            Fits.mono (Fits.pass (pile 0 (send x) r))
              (Eq.mpr (id (congrArg (fun (_a : ℕ) => 1 ≤ _a) (one_mul (size x + 1)))) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≤ size x + 1)))⟩)

theorem const (hR : 1 ≤ R) (y : Y) : Easy R (fun _ : X => y) :=
  (
      Exists.intro (Prog.join (Code.discard 0) (Task.prepare 0 (send y)))
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join (Code.discard 0) (Task.prepare 0 (send y)))),
          Exists.intro (20 + 5 * (send y).count) fun (i : X) (env : Env) (r : Deck) =>
            Fits.mono (Fits.join (fits_discard 0 (send i) env r) (Task.fits_prepare 0 (send y) env r))
              (Eq.mpr
                (id
                  (congrArg (LE.le (17 * (send i).count + 5 * (send y).count + 2))
                    (Eq.trans (Nat.mul_add (20 + 5 * (send y).count) (send i).count 1)
                      (congr (congrArg HAdd.hAdd (Nat.add_mul 20 (5 * (send y).count) (send i).count))
                        (Nat.mul_one (20 + 5 * (send y).count))))))
                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 17 * (send i).count + 5 * (send y).count + 2 ≤ 20 * (send i).count + 5 * (send y).count * (send i).count + (20 + 5 * (send y).count))))⟩)

theorem left (hR : 1 ≤ R) (h : Easy R f) : Easy R (fun i : X × Z => (f i.1,i.2)) :=
  (
      combine
        (combine
          (combine h
            fun (w : Cmd) (within : CommonRegisters.Within R w)
              (hw :
                ∃ (C : ℕ),
                  ∀ (x : X) (env : Env), Fits.value env w 0 (send x) ((fun (x : X) => send (f x)) x) (C * (size x + 1))) =>
            Exists.elim hw
              fun (w_1 : ℕ)
                (hw :
                  ∀ (x : X) (env : Env), Fits.value env w 0 (send x) ((fun (x : X) => send (f x)) x) (w_1 * (size x + 1))) =>
              Exists.intro w ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w), Exists.intro w_1 fun (x : X × Z) => hw x.1⟩)
          fun (w : Cmd) (within : CommonRegisters.Within R w)
            (hw :
              ∃ (C : ℕ),
                ∀ (x : X × Z) (env : Env),
                  Fits.value env w 0 ((fun (x : X × Z) => send x.1) x) ((fun (x : X × Z) => send (f x.1)) x)
                    (C * ((fun (x : X × Z) => size x.1) x + 1))) =>
          Exists.elim hw
            fun (w_1 : ℕ)
              (hw :
                ∀ (x : X × Z) (env : Env),
                  Fits.value env w 0 ((fun (x : X × Z) => send x.1) x) ((fun (x : X × Z) => send (f x.1)) x)
                    (w_1 * ((fun (x : X × Z) => size x.1) x + 1))) =>
            Exists.intro (splitRoot 0 (fun (x : Bool) => Prog.pass) (Prog.join w (pack 0)))
              ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (splitRoot 0 (fun (x : Bool) => Prog.pass) (Prog.join w (pack 0)))),
                Exists.intro (w_1 + 7) fun (x : X × Z) (env : Env) (r : Deck) =>
                  Fits.mono
                    (fits_pair
                      (Fits.join (hw x env (pile 0 ((fun (x : X × Z) => send x.2) x) r))
                        (fits_pack ((fun (x : X × Z) => send (f x.1)) x) ((fun (x : X × Z) => send x.2) x) r 0 env)))
                    (Eq.mpr
                      (id
                        (congrArg (fun (_a : ℕ) => w_1 * ((fun (x : X × Z) => size x.1) x + 1) + 1 + 2 + 4 ≤ _a)
                          (Nat.add_mul w_1 7 ((fun (x : X × Z) => size x.1) x + 1))))
                      ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : w_1 * ((fun (x : X × Z) => size x.1) x + 1) + 1 + 2 + 4 ≤ w_1 * ((fun (x : X × Z) => size x.1) x + 1) + 7 * ((fun (x : X × Z) => size x.1) x + 1))))⟩)
        fun (w : Cmd) (within : CommonRegisters.Within R w)
          (hw :
            ∃ (C : ℕ),
              ∀ (x : X × Z) (env : Env),
                Fits.value env w 0 ((fun (x : X × Z) => (send x.1).fork (send x.2)) x)
                  ((fun (x : X × Z) => (send (f x.1)).fork (send x.2)) x) (C * ((fun (x : X × Z) => size x.1) x + 1))) =>
        Exists.elim hw
          fun (w_1 : ℕ)
            (hw :
              ∀ (x : X × Z) (env : Env),
                Fits.value env w 0 ((fun (x : X × Z) => (send x.1).fork (send x.2)) x)
                  ((fun (x : X × Z) => (send (f x.1)).fork (send x.2)) x) (w_1 * ((fun (x : X × Z) => size x.1) x + 1))) =>
          Exists.intro w
            ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w),
              Exists.intro (w_1 * 1) fun (i : X × Z) (env : Env) (r : Deck) =>
                Fits.mono (hw i env r)
                  (Eq.mpr
                    (id (congrArg (LE.le (w_1 * ((fun (x : X × Z) => size x.1) i + 1))) (Nat.mul_assoc w_1 1 (size i + 1))))
                    (Nat.mul_le_mul_left w_1
                      ((fun (x : X × Z) =>
                          Eq.mpr
                            (id (congrArg (fun (_a : ℕ) => (fun (x : X × Z) => size x.1) x + 1 ≤ _a) (one_mul (size x + 1))))
                            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : size x.1 ≤ size x → (fun (x : X × Z) => size x.1) x + 1 ≤ size x + 1)
                              ((fun (x : X × Z) => id ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : size x.1 ≤ size x.1 + size x.2 + 1))) x)))
                        i)))⟩)

theorem right (hR : 3 ≤ R) (h : Easy R f) : Easy R (fun i : Z × X => (i.1,f i.2)) :=
  (
      combine
        (combine
          (combine h
            fun (w : Cmd) (within : CommonRegisters.Within R w)
              (hw :
                ∃ (C : ℕ),
                  ∀ (x : X) (env : Env), Fits.value env w 0 (send x) ((fun (x : X) => send (f x)) x) (C * (size x + 1))) =>
            Exists.elim hw
              fun (w_1 : ℕ)
                (hw :
                  ∀ (x : X) (env : Env), Fits.value env w 0 (send x) ((fun (x : X) => send (f x)) x) (w_1 * (size x + 1))) =>
              Exists.intro w ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w), Exists.intro w_1 fun (x : Z × X) => hw x.2⟩)
          fun (w : Cmd) (within : CommonRegisters.Within R w)
            (hw :
              ∃ (C : ℕ),
                ∀ (x : Z × X) (env : Env),
                  Fits.value env w 0 ((fun (x : Z × X) => send x.2) x) ((fun (x : Z × X) => send (f x.2)) x)
                    (C * ((fun (x : Z × X) => size x.2) x + 1))) =>
          Exists.elim hw
            fun (w_1 : ℕ)
              (hw :
                ∀ (x : Z × X) (env : Env),
                  Fits.value env w 0 ((fun (x : Z × X) => send x.2) x) ((fun (x : Z × X) => send (f x.2)) x)
                    (w_1 * ((fun (x : Z × X) => size x.2) x + 1))) =>
            Exists.intro
              (splitRoot 0 (fun (x : Bool) => Prog.pass)
                (Prog.join (move 0 1 2) (Prog.join w (Prog.join (move 1 0 2) (pack 0)))))
              ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (splitRoot 0 (fun (x : Bool) => Prog.pass) (Prog.join (move 0 1 2) (Prog.join w (Prog.join (move 1 0 2) (pack 0)))))),
                Exists.intro (91 + w_1) fun (x : Z × X) (env : Env) (r : Deck) =>
                  have h₁ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) ((fun (x : Z × X) => send x.1) x) env
                      (pile 0 ((fun (x : Z × X) => send x.2) x) r);
                  have h₂ := hw x env (pile 1 ((fun (x : Z × X) => send x.1) x) r);
                  have h₃ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) ((fun (x : Z × X) => send x.1) x) env
                      (pile 0 ((fun (x : Z × X) => send (f x.2)) x) r);
                  have h₄ := fits_pack ((fun (x : Z × X) => send x.1) x) ((fun (x : Z × X) => send (f x.2)) x) r 0 env;
                  Fits.mono
                    (fits_pair
                      (Fits.join
                        (Eq.mp
                          (congrArg
                            (fun (_a : Deck) =>
                              Fits env (move 0 1 2)
                                (pile 0 ((fun (x : Z × X) => send x.1) x) (pile 0 ((fun (x : Z × X) => send x.2) x) r)) _a
                                (42 * ((fun (x : Z × X) => send x.1) x).count))
                            (pile_comm 1 ((fun (x : Z × X) => send x.1) x) r 0 ((fun (x : Z × X) => send x.2) x)
                              ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                          h₁)
                        (Fits.join h₂
                          (Fits.join
                            (Eq.mp
                              (congrArg
                                (fun (_a : Deck) =>
                                  Fits env (move 1 0 2) _a
                                    (pile 0 ((fun (x : Z × X) => send x.1) x)
                                      (pile 0 ((fun (x : Z × X) => send (f x.2)) x) r))
                                    (42 * ((fun (x : Z × X) => send x.1) x).count))
                                (pile_comm 1 ((fun (x : Z × X) => send x.1) x) r 0 ((fun (x : Z × X) => send (f x.2)) x)
                                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                              h₃)
                            h₄))))
                    (have H := (by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 11 ≤ 91);
                    Eq.mpr
                      (id
                        (congr
                          (congrArg LE.le
                            (congrFun'
                              (congrArg HAdd.hAdd
                                (congrFun'
                                  (congrArg HAdd.hAdd
                                    (congrArg (HAdd.hAdd (42 * ((fun (x : Z × X) => send x.1) x).count))
                                      (congrFun'
                                        (congrArg HAdd.hAdd
                                          (congrFun'
                                            (congrArg HAdd.hAdd
                                              (Eq.trans (Nat.mul_add w_1 ((fun (x : Z × X) => size x.2) x) 1)
                                                (congrArg (HAdd.hAdd (w_1 * (fun (x : Z × X) => size x.2) x))
                                                  (Nat.mul_one w_1))))
                                            (42 * ((fun (x : Z × X) => send x.1) x).count + 1 + 2)))
                                        2)))
                                  2))
                              4))
                          (Eq.trans
                            (Nat.mul_add (91 + w_1)
                              (((fun (x : Z × X) => send x.1) x).count + (fun (x : Z × X) => size x.2) x) 1)
                            (congr
                              (congrArg HAdd.hAdd
                                (Eq.trans
                                  (Nat.mul_add (91 + w_1) ((fun (x : Z × X) => send x.1) x).count
                                    ((fun (x : Z × X) => size x.2) x))
                                  (congr (congrArg HAdd.hAdd (Nat.add_mul 91 w_1 ((fun (x : Z × X) => send x.1) x).count))
                                    (Nat.add_mul 91 w_1 ((fun (x : Z × X) => size x.2) x)))))
                              (Nat.mul_one (91 + w_1))))))
                      ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * ((fun (x : Z × X) => send x.1) x).count + (w_1 * (fun (x : Z × X) => size x.2) x + w_1 + (42 * ((fun (x : Z × X) => send x.1) x).count + 1 + 2) + 2) + 2 + 4 ≤ 91 * ((fun (x : Z × X) => send x.1) x).count + w_1 * ((fun (x : Z × X) => send x.1) x).count + (91 * (fun (x : Z × X) => size x.2) x + w_1 * (fun (x : Z × X) => size x.2) x) + (91 + w_1))))⟩)
        fun (w : Cmd) (within : CommonRegisters.Within R w)
          (hw :
            ∃ (C : ℕ),
              ∀ (x : Z × X) (env : Env),
                Fits.value env w 0 ((fun (x : Z × X) => (send x.1).fork (send x.2)) x)
                  ((fun (x : Z × X) => (send x.1).fork (send (f x.2))) x)
                  (C * ((fun (x : Z × X) => (send x.1).count + size x.2) x + 1))) =>
        Exists.elim hw
          fun (w_1 : ℕ)
            (hw :
              ∀ (x : Z × X) (env : Env),
                Fits.value env w 0 ((fun (x : Z × X) => (send x.1).fork (send x.2)) x)
                  ((fun (x : Z × X) => (send x.1).fork (send (f x.2))) x)
                  (w_1 * ((fun (x : Z × X) => (send x.1).count + size x.2) x + 1))) =>
          Exists.intro w
            ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w),
              Exists.intro (w_1 * 1) fun (i : Z × X) (env : Env) (r : Deck) =>
                Fits.mono (hw i env r)
                  (Eq.mpr
                    (id
                      (congrArg (LE.le (w_1 * ((fun (x : Z × X) => (send x.1).count + size x.2) i + 1)))
                        (Nat.mul_assoc w_1 1 (size i + 1))))
                    (Nat.mul_le_mul_left w_1
                      ((fun (x : Z × X) =>
                          Eq.mpr
                            (id
                              (congrArg (fun (_a : ℕ) => (fun (x : Z × X) => (send x.1).count + size x.2) x + 1 ≤ _a)
                                (one_mul (size x + 1))))
                            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (send x.1).count + size x.2 ≤ size x → (fun (x : Z × X) => (send x.1).count + size x.2) x + 1 ≤ size x + 1)
                              ((fun (x : Z × X) =>
                                  id
                                    (of_eq_true
                                      (Eq.trans (propext (le_add_iff_nonneg_right (size x.1 + size x.2))) (eq_true zero_le))))
                                x)))
                        i)))⟩)

theorem clone (hR : 3 ≤ R) : Easy R (fun x : X => (x,x)) :=
  (
      Exists.intro (Prog.join (Code.clone 0 1 2) (Prog.join (move 1 0 2) (pack 0)))
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join (Code.clone 0 1 2) (Prog.join (move 1 0 2) (pack 0)))),
          Exists.intro 100 fun (x : X) (env : Env) (r : Deck) =>
            have ha := fits_clone ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1)) (send x) env r;
            have hb := fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) (send x) env (pile 0 (send x) r);
            Fits.mono
              (Fits.join
                (Eq.mp
                  (congrArg (fun (_a : Deck) => Fits env (Code.clone 0 1 2) (pile 0 (send x) r) _a (45 * (send x).count))
                    (pile_comm 0 (send x) r 1 (send x) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                  ha)
                (Fits.join hb (fits_pack (send x) (send x) r 0 env)))
              (id ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 45 * (send x).count + (42 * (send x).count + 1 + 2) + 2 ≤ 100 * ((send x).count + 1))))⟩)

theorem pair (hR : 3 ≤ R) {j : X → Z} (h : Easy R f) (g : Easy R j) :
    Easy R (fun x => (f x,j x)) :=
  (clone hR |>.compose (left (by omega) h) |>.compose (right hR g))

end Easy

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelect
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-state selection on an absolute register bank

A parser may branch on an arbitrarily large finite state or fixed tree-depth
bound. Its only data operation uses the designated input register. A clock
majorant for its continuations can depend on the finite table.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterSelect
open IntegerMultiplication Code CommonRegisters RegisterWitness Filter

theorem checked_eventually {P : Cmd → Prop} (h : ∃ c, P c) : ∀ᶠ R in atTop, Checked R P := by
  obtain ⟨c,hc⟩ := h
  filter_upwards [within_eventually c] with R hR
  exact ⟨c,hR,hc⟩

theorem easy_eventually {X Y : Type*} [Codec X] [Codec Y] {f : X → Y}
    (h : Code.Easy f) : ∀ᶠ R in atTop, RegisterWitness.Easy R f :=
  checked_eventually h

end RegisterSelect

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

variable {X : Type} [Primcodable X]

theorem effective_push {i : X → ℕ} {a : X → A} (hi : Computable i)
    (ha : Computable fun x => letter (a x)) : Effective letter (fun x => .push (i x) (a x)) := by
  simp only [Effective, file_push]
  exact primrec_root.to_comp.comp (Computable.list_cons.comp (Computable.const 1)
    (Computable.list_cons.comp hi (Computable.list_cons.comp ha (Computable.const []))))
    (Computable.const [])

end GeneratorSyntax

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

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable families of register-bounded linear tree commands

The command file depends effectively on its parameter. The running-time
constant may depend on that same parameter, and the occupied register
indices have a common bound across the entire family.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P Q X Y Z : Type} [Primcodable P] [Primcodable Q] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem Runs.comp {c d : Cmd} {f : X → Y} {g : Y → Z} (hs : Runs c f) (ht : Runs d g) :
    Runs (c.join d) (fun x => g (f x)) := by
  have fe : Code.Easy f := ⟨c,hs⟩
  obtain ⟨k,hk⟩ := fe.length
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ht
  refine ⟨u+v*(k+1)+2,fun x env r => ((hu x env r).join (hv (f x) env r)).mono ?_⟩
  have he : size (f x)+1 ≤ (k+1)*(size x+1) := by
    have h := hk x
    simp only [Nat.succ_mul, Nat.mul_succ] at *
    omega
  have hv' := Nat.mul_le_mul_left v he
  simpa only [Nat.add_mul, Nat.mul_assoc] using
    (show u*(size x+1) + v*(size (f x)+1)+2 ≤
      (u+v*(k+1)+2)*(size x+1) by
        rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
        omega)

namespace Family

theorem fixed {f : X → Y} (h : RegisterWitness.Easy R f) :
    Family R (fun _ : P => f) := by
  obtain ⟨c,hR,hc⟩ := h
  exact ⟨fun _ => c,effective_const ltr c,fun _ => ⟨hR,hc⟩⟩

theorem identity : Family R (fun _ : P => id (α := X)) := fixed RegisterWitness.Easy.identity

theorem const (hR : 1 ≤ R) (y : Y) : Family R (fun _ : P => fun _ : X => y) :=
  fixed (RegisterWitness.Easy.const hR y)

theorem reindex {f : P → X → Y} (h : Family R f) (g : Q → P) (hg : Computable g) :
    Family R (fun q => f (g q)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨fun q => c (g q),he.comp hg,fun q => hc (g q)⟩

theorem congr {f g : P → X → Y} (hf : Family R f) (e : ∀ p x, f p x = g p x) : Family R g :=
  (funext fun p => funext (e p)) ▸ hf

theorem ite {f g : P → X → Y} (test : P → Bool) (ht : Computable test)
    (hf : Family R f) (hg : Family R g) : Family R (fun p => if test p then f p else g p) := by
  obtain ⟨c,ce,cs⟩ := hf
  obtain ⟨d,de,ds⟩ := hg
  refine ⟨fun p => if test p then c p else d p, ?_, ?_⟩
  · change Computable fun p => file ltr (if test p then c p else d p)
    apply (Computable.cond ht ce de).of_eq
    intro p
    cases test p <;> rfl
  · intro p
    cases e : test p <;> simp [e,cs p,ds p]

theorem comp {f : P → X → Y} {g : P → Y → Z} (hf : Family R f) (hg : Family R g) :
    Family R (fun p x => g p (f p x)) := by
  obtain ⟨c,ce,cs⟩ := hf
  obtain ⟨d,de,ds⟩ := hg
  refine ⟨fun p => .join (c p) (d p),ce.join de,fun p => ⟨⟨(cs p).1,(ds p).1⟩,?_⟩⟩
  exact Runs.comp (cs p).2 (ds p).2

end Family
end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product constructors for effective linear commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P X Y Z : Type} [Primcodable P] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem Runs.left {c : Cmd} {f : X → Y} (h : Runs c f) :
    Runs (leftCmd c) (fun x : X × Z => (f x.1,x.2)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C+7, fun x env r => ?_⟩
  apply (fits_pair ((hc x.1 env (pile 0 (send x.2) r)).join (fits_pack _ _ _ _ _))).mono
  rw [size_prod, Nat.add_mul]
  have hc' := Nat.mul_le_mul_left C (show size x.1+1 ≤ size x.1+size x.2+1+1 by omega)
  omega

theorem Runs.right {c : Cmd} {f : X → Y} (h : Runs c f) :
    Runs (rightCmd c) (fun x : Z × X => (x.1,f x.2)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨91+C,fun x env r => ?_⟩
  have h₁ := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide) (send x.1) env (pile 0 (send x.2) r)
  have h₂ := hc x.2 env (pile 1 (send x.1) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₁
  have h₃ := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide) (send x.1) env (pile 0 (send (f x.2)) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₃
  refine (fits_pair (h₁.join (h₂.join (h₃.join (fits_pack _ _ _ _ _))))).mono ?_
  rw [size_prod, Nat.add_mul]
  have hc' := Nat.mul_le_mul_left C (show size x.2+1 ≤ size x.1+size x.2+1+1 by omega)
  have hsize : (send x.1).count = size x.1 := rfl
  rw [hsize]
  omega

namespace Family

theorem left {f : P → X → Y} (hR : 1 ≤ R) (h : Family R f) :
    Family R (fun p (x : X × Z) => (f p x.1,x.2)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨_,effective_left he,fun p => ⟨within_left hR (hc p).1, (hc p).2.left⟩⟩

theorem right {f : P → X → Y} (hR : 3 ≤ R) (h : Family R f) :
    Family R (fun p (x : Z × X) => (x.1,f p x.2)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨_,effective_right he,fun p => ⟨within_right hR (hc p).1, (hc p).2.right⟩⟩

theorem pair {f : P → X → Y} {g : P → X → Z} (hR : 3 ≤ R) (h : Family R f) (h' : Family R g) :
    Family R (fun p x => (f p x,g p x)) :=
  ((fixed (RegisterWitness.Easy.clone hR)).comp (left (by omega) h)).comp (right hR h')

end Family
end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compile-time folds of an effectively indexed sequence of commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P X Y Z : Type} [Primcodable P] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem effective_unroll {s : P × ℕ → Cmd} (hs : Effective ltr s) (n : P → ℕ)
    (hn : Computable n) : Effective ltr (fun p => unroll s p (n p)) := by
  have step : Computable₂ (fun (p : P) (t : ℕ × File) => joinFile (file ltr (s (p,t.1))) t.2) :=
    (primrec_joinFile.to_comp.comp (hs.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec hn (Computable.const (file ltr (.pass : Cmd))) step).of_eq
  intro p
  change Nat.rec (file ltr (.pass : Cmd)) (fun k acc => joinFile (file ltr (s (p,k))) acc)
    (n p) = file ltr (unroll s p (n p))
  generalize n p = k
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (congrArg (joinFile (file ltr (s (p,k)))) ih).trans (joinFile_file ..)

theorem Family.unroll {step : P × ℕ → X → X} (hs : Family R step) (n : P → ℕ)
    (hn : Computable n) :
    Family R (fun p x => (List.range (n p)).foldr (fun k a => step (p,k) a) x) := by
  obtain ⟨s,se,sc⟩ := hs
  refine ⟨_,effective_unroll se n hn,fun p => ?_⟩
  dsimp only
  generalize n p = k
  induction k with
  | zero => exact ⟨trivial,1,fun x env r => (Fits.pass _).mono (by simp)⟩
  | succ i ih =>
    refine ⟨⟨(sc (p,i)).1,ih.1⟩,?_⟩
    rw [NearSquareRoot.KernelEffectiveFamily.unroll]
    simpa only [List.range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil] using
      Runs.comp (sc (p,i)).2 ih.2

omit [Codec Z] in
private theorem range_map {n : ℕ} (g : ℕ → Z) :
    (List.range n).map g = List.ofFn (fun j : Fin n => g j.val) := by
  apply List.ext_getElem <;> simp

theorem Family.foldList (hR : 4 ≤ R) (n : P → ℕ) (hn : Computable n)
    {v : P × ℕ → X → Z} (hv : Family R v) (op : Z × Y → Y)
    (hop : RegisterWitness.Easy R op) (y : Y) :
    Family R (fun p x => (List.ofFn (fun j : Fin (n p) => v (p,j.val) x)).foldr
      (fun a b => op (a,b)) y) := by
  have fst : Family R (fun _ : P × ℕ => Prod.fst : P × ℕ → X × Y → X) :=
    Family.fixed (RegisterWitness.Easy.fst hR)
  have act := (Family.left (by omega : 1 ≤ R) hv (Z := Y)).comp (Family.fixed hop)
  have step := Family.pair (by omega : 3 ≤ R) fst act
  have all := step.unroll n hn
  have init := Family.pair (by omega : 3 ≤ R) (Family.identity (X := X) (P := P))
    (Family.const (by omega : 1 ≤ R) y)
  apply ((init.comp all).comp (Family.fixed (RegisterWitness.Easy.snd (by omega)))).congr
  intro p x
  rw [← range_map (fun j => v (p,j) x),List.foldr_map]
  let s := fun j (z : X × Y) => (z.1,op (v (p,j) z.1,z.2))
  have h (l : List ℕ) (w : Y) : l.foldr s (x,w) = (x,l.foldr (fun j a => op (v (p,j) x,a)) w) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [s,List.foldr_cons,ih]
  exact congrArg Prod.snd (h _ y)

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyIterate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compile-time iteration of a fixed linear command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {X : Type} [Codec X] {R : ℕ}

theorem effective_copies (c : Cmd) : Effective ltr (copies c) := by
  have h := Computable.nat_rec (σ := File) Computable.id (Computable.const (file ltr (.pass : Cmd)))
    (primrec_joinFile.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.const (file ltr c))).to₂
  apply h.of_eq
  intro n
  change Nat.rec (file ltr (.pass : Cmd)) (fun _ acc => joinFile acc (file ltr c)) n = file ltr (copies c n)
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun s => joinFile s (file ltr c)) ih).trans (joinFile_file ..)

theorem Family.iterate_fixed {f : X → X} (h : RegisterWitness.Easy R f) :
    Family R (fun n : ℕ => f^[n]) := by
  obtain ⟨c,hR,hc⟩ := h
  refine ⟨copies c,effective_copies c,fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨trivial,1,fun x env r => (Fits.pass _).mono ?_⟩
    simp
  | succ n ih =>
    exact ⟨⟨ih.1,hR⟩, by dsimp only; rw [show f^[n+1] = (fun x => f (f^[n] x)) from funext (Function.iterate_succ_apply' f n)]; exact
      (Runs.comp ih.2 (show Runs c f from hc))⟩

end KernelEffectiveFamily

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

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyMapping
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective mapping over a runtime list

One call to a compiled action processes each element. The element is parked on
register one while its tail is processed and returns to register zero before
the action runs. The total shuttle distance is linear in the input size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily
open IntegerMultiplication Code CommonRegisters GeneratorSyntax RegisterWitness

private theorem map_runs {X Y : Type} [Codec X] [Codec Y] {c : Cmd} {f : X → Y}
    (h : Runs c f) : Runs (.tie (mapBody c)) (List.map f) := by
  obtain ⟨C,hc⟩ := h
  let K := C+100
  have body (l : List X) (env : Env) (r : Deck) :
      Fits (mapBody c :: env) (mapBody c) (pile 0 (send l) r) (pile 0 (send (l.map f)) r) (K*size l) := by
    let G := mapBody c :: env
    induction l generalizing r with
    | nil =>
      apply (fits_bit (b := false) (c := fun _ => give 0 false) (fits_give false r 0 G)).mono
      simp [K]
    | cons x xs ih =>
      let xt := send x
      let tl := send xs
      let ans := send (xs.map f)
      have save := fits_move (i:=0) (u:=2) (j:=1) (by decide) (by decide) xt G (pile 0 tl r)
      rw [pile_comm 1 _ r 0 tl (by decide)] at save
      have sub := Fits.again0 (ih (pile 1 xt r))
      have back := fits_move (i:=1) (u:=2) (j:=0) (by decide) (by decide) xt G (pile 0 ans r)
      rw [pile_comm 1 _ r 0 ans (by decide)] at back
      have act := hc x G (pile 0 ans r)
      have pair := fits_pack (send (f x)) ans r 0 G
      apply (fits_pair (save.join (sub.join (back.join (act.join pair))))).mono
      change 42*size x + (_ + (42*size x + (C*(size x+1)+1+2)+2)+2)+2+4 ≤ _
      simp only [K,size_cons,Nat.add_mul,Nat.mul_add,Nat.mul_one]
      omega
  refine ⟨K+1,fun l env r => ((body l env r).tie).mono ?_⟩
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

/-- Mapping a uniformly generated family preserves its register cutoff, the
linear contract, and computability of its entire P192 source file. -/
theorem Family.mapping {P X Y : Type} [Primcodable P] [Codec X] [Codec Y] {R : ℕ}
    {f : P → X → Y} (hR : 4 ≤ R) (h : Family R f) :
    Family R (fun p => List.map (f p)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨fun p => .tie (mapBody (c p)),(mapBody_effective c he).tie,
    fun p => ⟨mapBody_within (by omega) (hc p).1,map_runs (hc p).2⟩⟩

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPlan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A space-aware compiler for the normalized stream grammar

The row type may carry width invariants. On the tape a bank is a shared header
followed by a list of complete serialized rows in order. Parallel composition
splits at a fixed row boundary, parks the sibling while executing each branch,
and joins both results. All of these operations are implemented P192 commands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space KernelPass

variable {U H R : Type} {A i j o : ℕ}

variable [Codec H] [Codec R] {l : Layout U H R} {m : Meter U}

theorem FitsLayout.packet (h : FitsLayout m l) {n : ℕ} (u : U) (x : Rows l u n) :
    size (packet l u x) ≤ (n+3)*(m.arena u+1) := by
  have hr := PhysicalWalshBank.size_rows_le (fun i => l.store u (x i)) (m.arena u) fun i => h.row u _
  have hh := h.header u
  simp only [PhysicalWalsh.packet, size_prod, Nat.add_mul]
  omega

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyTally
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting a parameter-dependent unary literal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily.Family

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

theorem tally {P X : Type} [Primcodable P] [Codec X] {R : ℕ} (hR : 1 ≤ R)
    (n : P → ℕ) (hn : Computable n) :
    Family R (fun p => fun _ : X => Code.tally (n p)) := by
  let ruler (p : P) := send (Code.tally (n p))
  refine ⟨fun p => (discard 0).join (Task.prepare 0 (ruler p)),
    (effective_const ltr _).join (PhysicalWalshCompile.effective_tally_prepare.comp hn),?_⟩
  intro p
  refine ⟨⟨LoomRegisters.discard_within hR, (RegisterWitness.prepare_within _).mpr hR⟩,
    20+5*(ruler p).count,fun x env r => ?_⟩
  change Fits env _ (pile 0 (send x) r) (pile 0 (ruler p) r) (_*((send x).count+1))
  apply ((fits_discard _ _ _ _).join (Task.fits_prepare 0 (ruler p) env r)).mono
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

end KernelEffectiveFamily.Family

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixError
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounding a common-denominator complex accumulator

A fixed dyadic row can first be accumulated exactly on Gaussian integers. Dropping the
common denominator bits truncates each signed component toward zero, so only one rounding
error per output record occurs, independently of the number of summands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication

/-- Re-encoding the two truncated signed components produces precisely the marked output
record read by the next tape pass. -/
theorem spell_rounded (d w : ℕ) (x : Grid.Coef)
    (h : Grid.focus w (Grid.divA d (Grid.content x))) :
    Grid.spell (Grid.fit (Code.tally (w+1), Grid.rest (Code.tally d, x))) =
      Dusk.mark (Grid.wrapMap w (Grid.divA d (Grid.content x))) := by
  rw [Grid.spellG _ (Grid.fit_r _ _), Grid.fit_small, Grid.rest_r]
  rw [Grid.rest_r]
  unfold Grid.focus Grid.tiny at h ⊢
  have hp : (2 : ℤ)^w ≤ 2^(w+1) := pow_le_pow_right₀ (by decide) (Nat.le_succ _)
  exact ⟨lt_of_lt_of_le h.1 hp, lt_of_lt_of_le h.2 hp⟩

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-coefficient mixing on encoded complex records

Each coefficient row has a fixed common binary denominator. Multiply the decoded signed
magnitudes by fixed integers, add with arbitrary-length signed accumulators, truncate once
by a binary shift, and then re-encode the width requested on the ruler. Cost is linear
in the combined lengths of the records, for the whole fixed coefficient matrix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication IntegerMultiplication.Code KernelPass

theorem mixMarked_exact {i o w : ℕ} (c : Fin o → Fin i → Coefficient) (v : Fin i → Dusk.Grain w)
    (headroom : ∀ b, Grid.focus w (Grid.divA (denom (c b)) (accum (c b) (Grid.aspect ∘ v)))) :
    mixMarked c (tally (w+1), List.ofFn (fun j => Dusk.mark (v j))) =
      List.ofFn (fun b => Dusk.mark (rounded (c b) v)) := by
  apply congrArg List.ofFn
  funext b
  dsimp only [mixMarked, rounded]
  rw [spell_rounded, content_accumulateRow]
  rw [content_accumulateRow]
  exact headroom b

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixParameters
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source parameters for a compiled row of dyadic coefficients

The row ruler and the magnitudes of its integer weights are primitive
recursive functions of the literal opcode and the row and column numbers.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveMix

open IntegerMultiplication KernelPass KernelPass.ComputableSyntax KernelPassMix
open KernelComputableDyadic

set_option maxHeartbeats 900000

theorem primrec_raw : Primrec raw := by
  have op : Primrec (fun t : Entry => t.1.1) := Primrec.fst.comp Primrec.fst
  exact (Primrec.list_getD KernelComputableDyadic.zero).comp ((Primrec.snd.comp Primrec.snd).comp op)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
      (primrec_arg.comp op (.const 0))) Primrec.snd)

theorem primrec_prefixDenom : Primrec₂ prefixDenom := by
  have hs : Primrec₂ (fun r : Row => fun v : ℕ × ℕ => max (raw (r,v.1)).2 v.2) :=
    Primrec.nat_max.comp (Primrec.snd.comp (primrec_raw.comp
      (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec (Primrec.const 0) hs).of_eq ?_
  intro r n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (max (raw (r,n)).2) ih

theorem primrec_rowDenom : Primrec rowDenom :=
  primrec_prefixDenom.comp Primrec.id (primrec_arg.comp Primrec.fst (.const 0))

private theorem prefixDenom_eq (r : Row) (n : ℕ) :
    prefixDenom r n = (Finset.range n).sup fun j => (raw (r,j)).2 := by
  induction n with
  | zero => simp [prefixDenom]
  | succ n ih => rw [prefixDenom, ih, Finset.range_add_one, Finset.sup_insert]

theorem rowDenom_eq_raw (r : Row) :
    rowDenom r = _root_.OAI.Computability.NearSquareRoot.KernelPassMix.denom (rowCoeff r) := by
  rw [rowDenom, prefixDenom_eq, _root_.OAI.Computability.NearSquareRoot.KernelPassMix.denom]
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    exact Finset.le_sup (f := fun k => (rowCoeff r k).2)
      (Finset.mem_univ (⟨j,Finset.mem_range.mp hj⟩ : Fin (arg r.1 0)))
  · apply Finset.sup_le
    intro j _
    exact Finset.le_sup (f := fun j => (raw (r,j)).2)
      (Finset.mem_range.mpr j.isLt)

theorem rowDenom_eq (op : Op) (b : Fin (arg op 1)) :
    rowDenom (op,b.val) = _root_.OAI.Computability.NearSquareRoot.KernelPassMix.denom (coeff op b) := rowDenom_eq_raw _

theorem primrec_negative : PrimrecPred negative :=
  Primrec.nat_lt.comp ((Primrec.fst.comp Primrec.fst).comp primrec_raw)
    ((Primrec.snd.comp Primrec.fst).comp primrec_raw)

theorem primrec_weightMagnitude : Primrec weightMagnitude := by
  have hp := (Primrec.fst.comp Primrec.fst).comp primrec_raw
  have hn := (Primrec.snd.comp Primrec.fst).comp primrec_raw
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_sub.comp hp hn)
    (Primrec.nat_sub.comp hn hp)) (Generator.primrecNatPow.comp (.const 2)
    (Primrec.nat_sub.comp (primrec_rowDenom.comp Primrec.fst) (Primrec.snd.comp primrec_raw)))

theorem numerator_eq_weight (t : Entry) :
    numerator (rowDenom t.1) (KernelComputableDyadic.coefficient (raw t)) =
      if negative t then -(weightMagnitude t : ℤ) else (weightMagnitude t : ℤ) := by
  let a := (raw t).1.1
  let b := (raw t).1.2
  let d := rowDenom t.1 - (raw t).2
  split_ifs with h
  · change a < b at h
    change ((a : ℤ)-b) * 2^d = -(((a-b + (b-a)) * 2^d : ℕ) : ℤ)
    push_cast
    rw [show (a : ℤ)-b = -((a-b : ℕ) + (b-a : ℕ) : ℤ) by omega]
    ring
  · change ¬a < b at h
    change ((a : ℤ)-b) * 2^d = (((a-b + (b-a)) * 2^d : ℕ) : ℤ)
    push_cast
    rw [show (a : ℤ)-b = ((a-b : ℕ) + (b-a : ℕ) : ℤ) by omega]

theorem signedScale_weight (t : Entry) (s : Grid.S) :
    signedScale (numerator (rowDenom t.1) (KernelComputableDyadic.coefficient (raw t))) s =
      if negative t then Grid.neg (natScale (weightMagnitude t) s)
      else natScale (weightMagnitude t) s := by
  rw [numerator_eq_weight]
  by_cases h : negative t
  · simp only [h, ↓reduceIte]
    have pos : 0 < weightMagnitude t := by
      have h' := h
      change (raw t).1.1 < (raw t).1.2 at h'
      unfold weightMagnitude
      exact Nat.mul_pos (by omega) (pow_pos (by decide) _)
    cases n : weightMagnitude t with
    | zero => omega
    | succ n => rfl
  · simp only [h, ↓reduceIte]
    rfl

end EffectiveMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleRecord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One selected dyadic multiplication on a marked complex record -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleRecord
open IntegerMultiplication Code KernelPass KernelPassMix

theorem applyCoeff_mark {w : ℕ} (c : Coefficient) (x : Dusk.Grain w) (h : fits c x) :
    applyCoeff c (Dusk.mark x) = Dusk.mark (rounded c x) := by
  have one := mixMarked_exact (fun _ : Fin 1 => row c) (fun _ : Fin 1 => x) (fun _ => h)
  simp only [List.ofFn_succ, List.ofFn_zero] at one
  have hwidth : ruler (Dusk.mark x).1 = tally (w+1) := by
    simpa [Dusk.mark] using (recover_tally (ruler (Dusk.mark x).1)).symm
  simp only [applyCoeff, hwidth, one, List.headD_cons, rounded]

end KernelScaleRecord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Brief.timeV _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.readRaw_encode _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the physical row arithmetic from a literal instruction

The same fixed suite of sign, addition, shift, and packing commands serves
every instruction. The numerical weights determine how many additions to
emit, and the matrix dimensions determine how many columns and rows to emit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveMix

open IntegerMultiplication Code KernelPass KernelPass.ComputableSyntax KernelPassMix
open KernelEffectiveFamily RegisterSelect Filter

private theorem fold_scale (n : ℕ) (w : Bits.Word) :
    (List.ofFn (fun _ : Fin n => w)).foldr (fun a b => Bits.add (a,b)) [] = Bits.scale n w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ,List.foldr_cons,ih]; rfl

private theorem magnitudeFamily {R : ℕ} (hR : 4 ≤ R) (hAdd : Fixed R Bits.add) :
    Family R (fun t : Entry => natScale (weightMagnitude t)) := by
  have words := Family.foldList (P := Entry) (X := Bits.Word) hR
    weightMagnitude primrec_weightMagnitude.to_comp (v := fun _ => id)
    Family.identity Bits.add hAdd []
  have scale := words.congr fun t w => fold_scale (weightMagnitude t) w
  exact Family.pair (by omega) (Family.fixed (RegisterWitness.Easy.fst hR))
    ((Family.fixed (RegisterWitness.Easy.snd (by omega))).comp scale)

private theorem signedFamily {R : ℕ} (hR : 4 ≤ R) (hAdd : Fixed R Bits.add)
    (hNeg : Fixed R Grid.neg) :
    Family R (fun t : Entry => signedScale
      (numerator (rowDenom t.1) (KernelComputableDyadic.coefficient (raw t)))) := by
  have mag := magnitudeFamily hR hAdd
  have sgn := Family.ite (fun t => decide (negative t))
    primrec_negative.decide.to_comp (mag.comp (Family.fixed hNeg)) mag
  apply sgn.congr
  intro t s
  rw [signedScale_weight]
  by_cases h : negative t <;> simp [h]

private theorem sumFamily {R : ℕ} (hR : 4 ≤ R) (hAdd : Fixed R Bits.add)
    (hNeg : Fixed R Grid.neg) (hPlus : Fixed R Grid.plusG)
    (hPick : Fixed R (Iter.pick (([],[]) : Dusk.Pair))) (hDisp : Fixed R Grid.disp) :
    Family R (fun r : Row => accumulateRow (rowCoeff r)) := by
  let z (t : Entry) := numerator (rowDenom t.1) (KernelComputableDyadic.coefficient (raw t))
  have hs : Family R (fun t => signedScale (z t)) := signedFamily hR hAdd hNeg
  have sp : Family R (fun t => scaleRecord (z t)) :=
    Family.pair (by omega) ((Family.fixed (RegisterWitness.Easy.fst hR)).comp hs)
      ((Family.fixed (RegisterWitness.Easy.snd (by omega))).comp hs)
  have term := (((Family.pair (by omega : 3 ≤ R) Family.identity
    (Family.tally (by omega) (fun t : Entry => t.2) Computable.snd)).comp
    (Family.fixed hPick)).comp (Family.fixed hDisp)).comp sp
  have sums := Family.foldList hR (fun r : Row => arg r.1 0)
    (primrec_arg.comp Primrec.fst (.const 0)).to_comp term Grid.plusG hPlus ((false,[]),(false,[]))
  apply sums.congr
  intro r x
  unfold accumulateRow sumRecords
  rw [← rowDenom_eq_raw]
  rfl

/-- A complete row opcode emits a finite physical arithmetic command with
uniform register support and an index-dependent linear time constant. -/
theorem markedFamily : ∀ᶠ R in atTop, Family R (fun op : Op => mixMarked (coeff op)) := by
  have add : Code.Easy Bits.add := Bits.easy_add Code.Easy.identity
  filter_upwards [eventually_ge_atTop 4, easy_eventually add, easy_eventually Grid.easy_neg,
    easy_eventually Grid.facile_G, easy_eventually (Iter.facile (([],[]) : Dusk.Pair)),
    easy_eventually Grid.disp_easy, easy_eventually Grid.rest_easy,
    easy_eventually Grid.fit_easy, easy_eventually Grid.spell_easy] with
    R hR hAdd hNeg hPlus hPick hDisp hRest hFit hSpell
  have accum := sumFamily hR hAdd hNeg hPlus hPick hDisp
  have shift := (Family.pair (by omega : 3 ≤ R)
    (Family.tally (X := Tally × List Dusk.Pair) (by omega) rowDenom primrec_rowDenom.to_comp)
    ((Family.fixed (RegisterWitness.Easy.snd (by omega))).comp accum)).comp (Family.fixed hRest)
  have row := ((Family.pair (by omega : 3 ≤ R) (Family.fixed (RegisterWitness.Easy.fst hR)) shift).comp
    (Family.fixed hFit)).comp (Family.fixed hSpell)
  have rows := Family.foldList hR (fun op : Op => arg op 1)
    (primrec_arg.comp Primrec.id (.const 1)).to_comp row
    (fun v : Dusk.Pair × List Dusk.Pair => v.1 :: v.2) RegisterWitness.Easy.cons []
  apply rows.congr
  intro op x
  simp only [List.foldr_cons_nil]
  apply congrArg List.ofFn
  funext b
  simp only [rowDenom_eq]
  rfl

end EffectiveMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveMixScalar
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.readRaw_encode _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the one-by-one marked dyadic product -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveMix

open IntegerMultiplication Code KernelPass KernelPass.ComputableSyntax KernelPassMix
open KernelEffectiveFamily RegisterSelect Filter

theorem primrec_singleton : Primrec singleton :=
  (Primrec.const 0).pair ((Primrec.const [1,1]).pair (Primrec.list_cons.comp Primrec.id (.const [])))

private theorem singleton_table (c : KernelComputableDyadic.Code) :
    coeff (singleton c) = fun _ _ => KernelComputableDyadic.coefficient c := by
  funext b a
  change Fin 1 at a b
  simp [coeff,raw,singleton,arg,List.getD]

/-- Using a one-by-one emitted row gives the physical dyadic leaf used by the
address-dependent based-on-signature scaling program. -/
theorem scalarFamily :
    ∀ᶠ R in atTop, Family R (fun c => KernelScaleRecord.applyCoeff (KernelComputableDyadic.coefficient c)) := by
  have prep : Code.Easy (fun x : Dusk.Pair => (ruler x.1,[x])) := by fun_prop
  filter_upwards [markedFamily, easy_eventually prep, easy_eventually (Iter.leader (([],[]) : Dusk.Pair))] with
    R mx hp hi
  have core := ((Family.fixed hp).comp (mx.reindex singleton primrec_singleton.to_comp)).comp (Family.fixed hi)
  apply core.congr
  intro c x
  rw [singleton_table]
  rfl

end EffectiveMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.KernelScaleLayout.address_rank _root_.OAI.Computability.NearSquareRoot.KernelScaleLayout.joinColumns_single _root_.OAI.Computability.NearSquareRoot.RegisterTagCoded.columnUnrank_rank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tape execution of the address-dependent coefficient lookup in a scale pass

A normalized template reads two adjacent bits of each slot per mathematical
column. The scanner remembers the first bit of each pair while traversing
the aligned slots. It then adds the column test to a finite vector over ℤ/2.
All physical address words and the coefficient stream are generated in tape
order from their common width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleStream
open IntegerMultiplication IntegerMultiplication.Code
open KernelSelectorAlign (Column slots flatBits get ofFn)

private theorem fold_pairs {a q : ℕ} (test : KernelPass.Column (a+1) → Fin q → ZMod 2)
    (l : List (KernelPass.Column (a+1))) (s : Fin q → ZMod 2) :
    (singleColumns l).foldl (tick test) (none,s) = (none, s + (l.map test).sum) := by
  induction l generalizing s with
  | nil => simp [singleColumns]
  | cons c l ih =>
    simp only [singleColumns, List.flatMap_cons, List.cons_append, List.nil_append,
      List.foldl_cons, tick, paired_split]
    simpa [singleColumns, List.map_cons, add_assoc] using ih (s + test c)

theorem tag_singleColumns {a q h : ℕ} (test : KernelPass.Column (a+1) → Fin q → ZMod 2)
    (x : KernelPass.Addr (a+1) h) :
    finFunctionFinEquiv.symm (tag test (singleColumns (List.ofFn x))) =
      ∑ j, test (x j) := by
  simp [tag, fold_pairs, List.map_ofFn, Fin.sum_ofFn]
  exact Equiv.symm_apply_apply finFunctionFinEquiv _

end KernelScaleStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCartesian
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cartesian products of encoded streams

To build a row, replicate the prefix record using a unary ruler read from the
local table, then zip it with the table. To build the entire stream, use the
same procedure to attach a private copy of the table to every prefix. All
replications, zips and list traversals use the P192 stack commands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Cartesian

open IntegerMultiplication.Code

variable {X Y : Type*} [Codec X] [Codec Y]

omit [Codec X] [Codec Y] in
private theorem zipConstantLeft (x : X) (l : List Y) :
    (List.replicate l.length x).zip l = l.map fun y => (x,y) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [List.replicate_succ, ih]

/-- Form one row of pairs with a common left-hand record. -/
theorem broadcastLeft :
    Computes (fun s : X × List Y => (s.2.length + 1) * size s.1 + size s.2)
      (fun s => s.2.map fun y => (s.1,y)) := by
  let copies (s : X × List Y) := List.replicate s.2.length s.1
  have prep : Easy (fun s : X × List Y => ((ruler s.2,s.1),s.2)) := by fun_prop
  have dup := (generate.on (fun s : X × List Y => (ruler s.2,s.1))).left
    (fun s => send s.2)
  simp only [ruler_length] at dup
  have alg := (Task.compose prep dup).compose <| zip_spec.on
    (fun s : X × List Y => ⟨(copies s,s.2), by simp [copies]⟩)
  simpa only [copies, zipConstantLeft] using (alg.bound 6 (b' := fun s =>
    (s.2.length + 1) * size s.1 + size s.2) (fun s => by
      change size s + (s.2.length+1)*size s.1 + size (copies s,s.2) + 1 ≤ _
      simp only [copies, size_prod, sizeReplicate, Nat.add_mul, Nat.mul_add,
        Nat.mul_one, Nat.one_mul]
      have hlen := Nat.le_mul_of_pos_right s.2.length (size_pos s.1)
      omega))

/-- The command also accepts empty streams and charges their initial scan. -/
theorem cartesianAll :
    Computes (fun s : List X × List Y =>
      size s.1 * (s.2.length+1) + size s.2 * (s.1.length+1))
      (fun s => s.1.flatMap fun x => s.2.map fun y => (x,y)) := by
  let rows (s : List X × List Y) := s.1.map fun x => (x,s.2)
  let outputs (s : List X × List Y) := s.1.map fun x => s.2.map fun y => (x,y)
  have run := broadcastRight.compose ((broadcastLeft (X := X) (Y := Y)).mapping.on rows)
  have flat := (Easy.flatten (X := X × Y)).on outputs
  simp only [rows, List.map_map, Function.comp_def] at run
  apply (run.compose flat).bound 5
  intro s
  have h := cartesian_row_budget s.1 s.2
  change size s.1 + (s.1.length + 1) * size s.2 +
    (size (rows s) + costSum _ (rows s)) + size (outputs s) + 1 ≤ _
  have hinput : size s.1 ≤ size s.1 * (s.2.length+1) := Nat.le_mul_of_pos_right _ (by omega)
  change size (rows s) + costSum _ (rows s) + size (outputs s) ≤ _ at h
  rw [Nat.mul_comm (s.1.length+1) (size s.2)]
  omega

end Cartesian

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleSpectator
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repeating selector tags across spectator addresses

A prefix spectator traverses the entire active table once per prefix. A suffix
spectator reuses each tag for a consecutive run of suffix addresses. The cost
includes construction and traversal of both streams of copies.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleSpectator

open IntegerMultiplication.Code

variable {X I : Type*}

variable [Codec X]

private theorem append_count (xs ys : List X) :
    size (xs ++ ys) + 1 = size xs + size ys := by
  induction xs with
  | nil => simp; omega
  | cons a xs ih => simp only [List.cons_append, size_cons]; omega

private theorem replicate_count (n : ℕ) (x : X) :
    size (List.replicate n x) = n*(size x + 1)+1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, size_cons, ih, Nat.succ_mul]; omega

theorem size_suffix (b : ℕ) (xs : List X) :
    size (suffix b xs) + b = b*size xs+1 := by
  induction xs with
  | nil => simp [suffix, Nat.add_comm]
  | cons a xs ih =>
    have app := append_count (List.replicate b a) (suffix b xs)
    rw [replicate_count] at app
    change size (List.replicate b a ++ suffix b xs) + b = _
    rw [size_cons]
    nlinarith

/-- The list delimiters and all tag symbols have the same replication factor. -/
theorem size_expand (p b : ℕ) (xs : List X) :
    size (expand p b xs) + p*b = p*b*size xs+1 := by
  induction p with
  | zero => simp [expand]
  | succ p ih =>
    have app := append_count (suffix b xs) (expand p b xs)
    have sz := size_suffix b xs
    simp only [expand, List.replicate_succ, List.flatten_cons] at ih ⊢ app
    rw [Nat.succ_mul]
    nlinarith

private theorem buildSuffix (b : I → ℕ) (xs : I → List X) :
    Task (fun i => (b i + 1)*size (xs i))
      (fun i => send (xs i, tally (b i))) (fun i => send (suffix (b i) (xs i))) := by
  let pairs (i : I) := (xs i).flatMap fun x => (tally (b i)).map fun u => (x,u)
  have cart := (Cartesian.cartesianAll (X := X) (Y := Unit)).on fun i => (xs i,tally (b i))
  have cleanup := (Easy.fst (X := X) (Y := Unit)).mapping.on pairs
  obtain ⟨C, hsize⟩ := cart.sizeBound
  have out (i : I) : (pairs i).map Prod.fst = suffix (b i) (xs i) := by
    simp [pairs, suffix, List.map_flatMap, tally]
  simp only [out] at cleanup
  apply (cart.compose cleanup).bound (10*(C+1))
  intro i
  let n := size (xs i)
  let b' := b i
  have s := size_pos (xs i)
  have l : (xs i).length + 1 ≤ n := by dsimp [n]; rw [← costSum_le_length_size]; omega
  have hn : 1 ≤ n := s
  have bp : b' + 1 ≤ (b'+1)*n := Nat.le_mul_of_pos_right _ hn
  have w : (2*b'+1)*((xs i).length+1) ≤ (2*b'+1)*n := Nat.mul_le_mul_left _ l
  have h := hsize i
  change size (pairs i) ≤ size (xs i,tally (b i)) + C*_ at h
  simp only [size_prod, size_tally, tally_length] at h ⊢
  change n*(b'+1) + (2*b'+1)*((xs i).length+1) + size (pairs i) + 1 ≤ _
  have cartBound : n*(b'+1) + (2*b'+1)*((xs i).length+1) ≤ 3*((b'+1)*n) := by
    nlinarith
  have inputBound : size (xs i) + (2*b i + 1) + 1 ≤ 3*((b'+1)*n) := by
    change n+(2*b'+1)+1 ≤ _
    nlinarith
  have ch := Nat.mul_le_mul_left C (Nat.succ_le_succ cartBound)
  change size (pairs i) ≤ _ + C*(n*(b'+1)+(2*b'+1)*((xs i).length+1)+1) at h
  change _ ≤ 10*(C+1)*((b'+1)*n+1)
  nlinarith

/-- Replicate every encoded tag on both sides of the active address field.
The command works also for zero spectator counts and empty active lists. -/
theorem expandTask (p b : I → ℕ) (xs : I → List X) :
    Task (fun i => (p i+1)*(b i+1)*size (xs i))
      (fun i => send ((tally (p i), tally (b i)), xs i))
      (fun i => send (expand (p i) (b i) (xs i))) := by
  have rearrange : Easy (fun u : (Tally × Tally) × List X => (u.1.1, u.2, u.1.2)) := by fun_prop
  have prep := rearrange.on (fun i => ((tally (p i), tally (b i)), xs i))
  have inner := (buildSuffix b xs).right (fun i => send (tally (p i)))
  have outer := (generate (X := List X)).on (fun i => (tally (p i), suffix (b i) (xs i)))
  have flat := (Easy.flatten (X := X)).on (fun i => List.replicate (p i) (suffix (b i) (xs i)))
  simp only [tally_length] at outer
  apply (((prep.compose inner).compose outer).compose flat).bound 20
  intro i
  let n := size (xs i)
  let P := p i
  let B := b i
  let m := size (suffix (b i) (xs i))
  have hn : 1 ≤ n := size_pos _
  have h₁ := size_suffix (b i) (xs i)
  change m + B = B*n + 1 at h₁
  have h₂ : m ≤ (B+1)*n := by nlinarith
  have h₃ := Nat.mul_le_mul_left (P+1) h₂
  rw [show (send (tally (p i))).count = size (tally (p i)) from rfl]
  simp only [size_prod, size_tally, tally_length, replicate_count]
  change ((2*P+1 + (2*B+1) + 1 + n + 1) + (2*P+1+(B+1)*n) +
    (P+1)*m + (P*(m+1)+1)) + 1 ≤ 20*((P+1)*(B+1)*n+1)
  have hp : P ≤ P*n := Nat.le_mul_of_pos_right _ hn
  have hb : B ≤ B*n := Nat.le_mul_of_pos_right _ hn
  nlinarith

/-- Positive prefix and suffix counts charge only the volume of the repeated active table. -/
theorem expandPositive (p b : I → ℕ) (xs : I → List X)
    (hp : ∀ i, 0 < p i) (hb : ∀ i, 0 < b i) :
    Task (fun i => p i*b i*size (xs i))
      (fun i => send ((tally (p i), tally (b i)), xs i))
      (fun i => send (expand (p i) (b i) (xs i))) := by
  apply (expandTask p b xs).bound 4
  intro i
  have h := Nat.mul_le_mul (show p i+1 ≤ 2*p i by have := hp i; omega)
    (show b i+1 ≤ 2*b i by have := hb i; omega)
  have H := Nat.mul_le_mul_right (size (xs i)) h
  nlinarith

end KernelScaleSpectator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.KernelScaleLayout.joinColumns_single _root_.OAI.Computability.NearSquareRoot.RegisterTagCoded.columnUnrank_rank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the normalized scale pass to one physical row bank

Leading spectator positions repeat the whole table, and trailing positions
repeat each table entry. The records for different spectator positions are
independent. At each address a finite tag selects a fixed dyadic operation on
one complex record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleBank
open IntegerMultiplication Code KernelPass
open KernelScaleStream (singleColumns tag tag_singleColumns)
open KernelScaleSpectator (expand)

variable {a q : ℕ} {I F : Type} (L : Layout a I F)

theorem count_eq (i : I) : (L.rows i).length = L.prefixCount i *
    (2^(width L i) * L.suffixCount i) := by
  simpa [width, KernelSelector.addressColumns] using congrArg List.length (L.address_order i)

private theorem tag_order (test : Column (a+1) → Fin q → ZMod 2) (i : I) :
    expand (L.prefixCount i) (L.suffixCount i) (tags L test i) =
      (L.rows i).map (fun z => finFunctionFinEquiv (signature L test i z)) := by
  rw [tags, ← KernelScaleSpectator.map_expand, ← L.address_order, List.map_map]
  apply List.map_congr_left
  intro z _
  exact (Equiv.symm_apply_eq ..).mp (tag_singleColumns test (L.coord i z))

private theorem list_vol {X Y : Type} [Codec Y] (l : List X) (f : X → Y) (B : ℕ)
    (h : ∀ z, size (f z)+1 ≤ B) : size (l.map f) ≤ B*l.length+1 := by
  induction l with
  | nil => simp
  | cons z l ih => specialize h z; simp only [List.map_cons, size_cons, List.length_cons, Nat.mul_succ]; omega

private theorem tag_size (q : ℕ) (j : Fin (2^q)) : size j+1 ≤ tagUnit q := by
  change size (tally j.val) + 1 ≤ _
  simp only [size_tally, tally_length, tagUnit]
  omega

private theorem bank_size {w : I → ℕ} (x : (i : I) → F → Dusk.Grain (w i)) (i : I) :
    size (bank L x i) ≤ (4*(w i+1)+4)*(L.rows i).length+3 := by
  have vol := list_vol (L.rows i) (fun z => Dusk.mark (x i z)) (4*(w i+1)+4)
    (fun _ => by rw [Dusk.volume])
  simp only [bank, size_cons, size_nil]
  omega

private theorem bounds (i : I) :
    let N := (L.rows i).length
    2^(width L i) ≤ N ∧ L.prefixCount i ≤ N ∧ L.suffixCount i ≤ N ∧
      L.prefixCount i * L.suffixCount i ≤ N := by
  rw [count_eq]
  dsimp only
  have hN : 0 < 2^(width L i) := pow_pos (by decide) _
  have p := L.prefix_pos i
  have s := L.suffix_pos i
  have h₁ := Nat.le_mul_of_pos_right (2^(width L i)) s
  have h₂ := Nat.le_mul_of_pos_left (2^(width L i) * L.suffixCount i) p
  have h₃ := Nat.le_mul_of_pos_left (L.suffixCount i) hN
  exact ⟨h₁.trans h₂, Nat.le_mul_of_pos_right _ (by positivity), h₃.trans h₂, Nat.mul_le_mul_left _ h₃⟩

end KernelScaleBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounded grid primitives on a shared row-bank header

The packet carries the address-count and record-width rulers for mixing and the
three shape rulers for producing the scale table. A fixed rearrangement places
the required header at the head of the work stack and restores the full header
with the result. Every primitive works on arbitrary admissible intermediate rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication Code Space PhysicalWalsh KernelPass

variable {a q i o : ℕ} {U X F : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

private theorem count_bounds (u : U) : L.prefixCount u ≤ (L.rows u).length ∧
    L.suffixCount u ≤ (L.rows u).length := by
  rw [KernelScaleBank.count_eq]
  have h := L.prefix_pos u
  have s := L.suffix_pos u
  have powpos : 0 < 2 ^ KernelScaleBank.width L u := pow_pos (by decide) _
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.mul_pos powpos s),
    (Nat.le_mul_of_pos_left _ powpos).trans (Nat.le_mul_of_pos_left _ h)⟩

theorem fitsLayout {m : Meter U} (hm : ∀ u, 20*(budget L w u+1) ≤ m.arena u) :
    FitsLayout m (layout L w) := by
  constructor
  · intro u
    apply le_trans _ (hm u)
    have hN : (L.rows u).length+1 ≤ budget L w u := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hw : KernelScaleBank.width L u+w u+1 ≤ budget L w u := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hp := (count_bounds L u).1
    have hs := (count_bounds L u).2
    simp only [layout, header, KernelScaleBank.header, size_prod, size_tally,tally_length]
    omega
  · intro u x
    apply le_trans _ (hm u)
    have bound (l : List F) : size (l.map fun z => Dusk.mark (x z)) ≤ l.length*(4*(w u+1)+4)+1 := by
      induction l with
      | nil => simp
      | cons z l ih =>
        simp only [List.map_cons, List.length_cons, size_cons, Dusk.volume]
        rw [Nat.succ_mul l.length]; omega
    have V : (L.rows u).length*(w u+1) ≤ budget L w u := by
      apply Nat.mul_le_mul (Nat.le_succ _) (by omega)
    have N : (L.rows u).length+1 ≤ budget L w u := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change size ((L.rows u).map _) ≤ _
    have h := bound (L.rows u)
    rw [Nat.mul_add, Nat.mul_left_comm _ 4] at h
    omega

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshContext
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the recursion descriptor across the fixed-grid plan

The header on the tape consists of the arithmetic shape rulers and the current
node's descriptor. An arithmetic instruction consumes the same rulers as before
and restores the descriptor. Address instructions receive the entire header so
that a child entry point can construct its new shape from physical data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshContext

open IntegerMultiplication Code KernelPass Space PhysicalWalsh
open PhysicalWalshGrid (Header Row mix scale)

variable {a i o : ℕ} {U F X D : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ) (desc : U → D)

variable (xor : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (child : Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (xorReady : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Prop)
  (childReady : Fin (a+1) → ∀ u, Row L w u → Prop)

variable [Codec D]

variable {m : Meter U} (hm : ∀ u, routeArena L w desc u ≤ m.arena u)
include hm

theorem fitsLayout : FitsLayout m (routeLayout L w desc) := by
  let base : Meter U := {
    scan := fun u => 20*(PhysicalWalshGrid.budget L w u+1)
    arena := fun u => 20*(PhysicalWalshGrid.budget L w u+1)
    arena_le := fun _ => le_rfl
    permit := m.permit }
  have sizes : FitsLayout base (PhysicalWalshGrid.layout L w) := PhysicalWalshGrid.fitsLayout L w (fun _ => le_rfl)
  constructor
  · intro u
    apply le_trans _ (hm u)
    have hh := sizes.header u
    change size (PhysicalWalshGrid.header L w u) ≤ 20*(PhysicalWalshGrid.budget L w u+1) at hh
    change size (PhysicalWalshGrid.header L w u, desc u) ≤ _
    rw [size_prod]
    exact Nat.add_le_add_right (Nat.add_le_add_right hh _) _
  · intro u x
    apply (sizes.row u x).trans
    apply le_trans _ (hm u)
    dsimp only [base,routeArena]; omega

end PhysicalWalshContext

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

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterDivide
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact division of a tally by a hardcoded arity -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterDivide
open IntegerMultiplication Code CommonRegisters RegisterWitness

theorem within {R : ℕ} (hr : 0 < R) (d : ℕ) : Within R (command d) := by
  suffices h : ∀ j, Within R (block j emit) from h (d+1)
  intro j
  induction j with
  | zero => simp [block, emit, Within, give, pack, hr]
  | succ j ih => simp [block, Within, give, hr, ih]

private theorem complete (j n : ℕ) {k : Cmd} {env : Env} {r s : Deck} {t : ℕ}
    (h : Fits env k (pile 0 (send (tally n)) r) s t) :
    Fits env (block j k) (pile 0 (send (tally (j+n))) r) s (t+8*j) := by
  induction j with
  | zero => simpa [block] using h
  | succ j ih =>
    rw [Nat.succ_add,tally_succ,send_cons]
    exact (fits_pair (fits_bit (b := false) (c := fun _ => block j k) ih)).mono (by omega)

end RegisterDivide

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterAlign
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.KernelScaleStream.split_paired_left _root_.OAI.Computability.NearSquareRoot.KernelScaleStream.split_paired_right _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.decode_flatBits _root_.OAI.Computability.NearSquareRoot.RegisterTagCoded.columnUnrank_rank _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2000000

/-! # Common-register access to an arity-dependent set of address slots -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterAlign
open IntegerMultiplication Code RegisterWitness KernelSelectorAlign Filter

private theorem slotRulers : ∀ (n : ℕ) (xs : List (Column n)),
    (bitStreams n xs).map (tally ∘ List.length) = List.replicate (n+1) (tally xs.length)
  | 0, _ => rfl
  | n+1, xs => by simp [bitStreams, slotRulers, List.replicate_succ]

end RegisterAlign

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterAlignEffectiveContext
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Iterated finite syntax contexts in the address-alignment compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterAlign
open IntegerMultiplication Code GeneratorSyntax

namespace Template

private theorem substituteFile_file (c : Cmd) (f : Template) :
    substituteFile (file ltr c) f = file ltr (subst c f) := by
  induction f with
  | hole | fixed => rfl
  | join f g ih jh => simp only [subst,substituteFile,ih,jh,joinFile_file]
  | inspect i f g h af ag ah =>
    unfold subst splitRoot
    rw [←lookFile_file]
    apply congrArg (lookFile i)
    apply List.map_congr_left
    rintro (_ | (b | _ | _)) _
    all_goals first | cases b <;> simp_all only [joinFile_file, Bool.false_eq_true, ite_false, if_false, ite_true, if_true] | simp_all only [joinFile_file]

private theorem computable_substituteFile (f : Template) : Computable fun s => substituteFile s f := by
  induction f with
  | hole => exact Computable.id
  | fixed => exact Computable.const _
  | join f g ih jh => exact primrec_joinFile.to_comp.comp ih jh
  | inspect i f g h af ag ah =>
    apply primrec_lookFile.to_comp.comp (Computable.const i)
    apply computable_options_map
    rintro (_ | (b | _ | _)) _
    all_goals apply primrec_joinFile.to_comp.comp (Computable.const _)
    all_goals first | cases b <;> assumption | assumption | exact Computable.const _

theorem effective_iterate (t : Template) (base : Cmd) : Effective ltr (iterate t base) := by
  have h := Computable.nat_rec (σ := File) Computable.id (Computable.const (file ltr base))
    ((computable_substituteFile t).comp (Computable.snd.comp Computable.snd)).to₂
  apply h.of_eq
  intro n
  change Nat.rec (file ltr base) (fun _ v => substituteFile v t) n = file ltr (iterate t base n)
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun s => substituteFile s t) ih).trans (substituteFile_file ..)

theorem subst_right (c : Cmd) : subst c right = KernelEffectiveFamily.rightCmd c := by
  simp [right,subst,KernelEffectiveFamily.rightCmd]

end Template

/-- The arity-dependent division program is emitted by iterating the
two inspections that consume one unary list cell. -/
theorem effective_divide : Effective ltr RegisterDivide.command := by
  let t : Template := .inspect 0 (.fixed (give 0 false)) (.fixed (give 0 false))
    (.inspect 0 .hole .hole (.fixed .pass))
  have e (n : ℕ) : t.iterate RegisterDivide.emit n = RegisterDivide.block n RegisterDivide.emit := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Template.iterate,ih]
      simp [t,Template.subst,RegisterDivide.block]
  have h : Effective ltr (fun n => t.iterate RegisterDivide.emit (n+1)) :=
    (t.effective_iterate RegisterDivide.emit).comp Computable.succ
  exact h.tie.of_eq (fun n => congrArg (file ltr ∘ Prog.tie) (e (n+1)))

end RegisterAlign

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterAlignEffectiveTask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective command families with an input-dependent clock

The type of inputs may vary with the generated command, for example with
the arity of a binary table. Its numeric command file is computed from the
outer parameter alone. Runtime promises may refer to mathematical input
data that are absent from the tape encoding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveTask
open IntegerMultiplication Code CommonRegisters GeneratorSyntax

namespace Family
variable {P D : Type} [Primcodable P] [Primcodable D] {R : ℕ} {X : P → Type}
variable {a b : ∀ p, X p → ℕ} {u v w : ∀ p, X p → Tree}

theorem reindex (h : Family R a u v) (g : D → P) (hg : Computable g) :
    Family R (fun d => a (g d)) (fun d => u (g d)) (fun d => v (g d)) := by
  obtain ⟨c,he,hr⟩ := h
  exact ⟨fun d => c (g d),he.comp hg,fun d => hr (g d)⟩

theorem comp (h : Family R a u v) (j : Family R b v w) :
    Family R (fun p x => a p x+b p x) u w := by
  obtain ⟨c,ec,hc⟩ := h
  obtain ⟨d,ed,hd⟩ := j
  exact ⟨fun p => (c p).join (d p),ec.join ed,
    fun p => ⟨⟨(hc p).1,(hd p).1⟩,(hc p).2.comp (hd p).2⟩⟩

theorem bound (h : Family R a u v) (K : P → ℕ) (hk : ∀ p x, a p x+1≤K p*(b p x+1)) :
    Family R b u v := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨c,he,fun p => ⟨(hc p).1,(hc p).2.bound (K p) (hk p)⟩⟩

end Family

end EffectiveTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterAlignEffectiveStreams
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective arity-dependent scans on the address streams -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterAlign
open IntegerMultiplication Code CommonRegisters GeneratorSyntax KernelSelectorAlign Filter
open EffectiveTask (Runs)
open KernelEffectiveFamily (leftCmd rightCmd)

theorem runLeft {X : Type*} {c : Cmd} {a : X → ℕ} {p q : X → Tree}
    (h : Runs c a p q) (z : X → Tree) :
    Runs (leftCmd c) a (fun x => .fork (p x) (z x)) (fun x => .fork (q x) (z x)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C+7,fun x env r => ?_⟩
  apply (fits_pair ((hc x env (pile 0 (z x) r)).join (fits_pack _ _ _ _ _))).mono
  rw [Nat.add_mul]
  omega

private theorem runRight {X : Type*} {c : Cmd} {a : X → ℕ} {p q : X → Tree}
    (h : Runs c a p q) (z : X → Tree) :
    Runs (rightCmd c) (fun x => (z x).count+a x)
      (fun x => .fork (z x) (p x)) (fun x => .fork (z x) (q x)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨91+C,fun x env r => ?_⟩
  have h₁ := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide) (z x) env (pile 0 (p x) r)
  have h₂ := hc x env (pile 1 (z x) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₁
  have h₃ := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide) (z x) env (pile 0 (q x) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₃
  refine (fits_pair (h₁.join (h₂.join (h₃.join (fits_pack _ _ _ _ _))))).mono ?_
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

open _root_.OAI.Computability.NearSquareRoot.RegisterDivide (complete)
open RegisterDivide in
theorem run_divide (d : ℕ) :
    Runs (command d) id (fun n => send (tally ((d+1)*n))) (fun n => send (tally n)) := by
  refine ⟨8*(d+1)+16,fun n env r => ?_⟩
  let b := block (d+1) emit
  have run (n : ℕ) : Fits (b::env) b (pile 0 (send (tally ((d+1)*n))) r)
      (pile 0 (send (tally n)) r) ((8*(d+1)+15)*n+5) := by
    induction n with
    | zero =>
      change Fits (b::env) (splitRoot 0 (fun _ => give 0 false) _)
        (pile 0 (.atom false) r) (pile 0 (.atom false) r) _
      exact fits_bit (c := fun _ => give 0 false) (fits_give false r 0 _)
    | succ n ih =>
      have step := ih.again0.join ((fits_give false (pile 0 (send (tally n)) r) 0 (b::env)).join
        (fits_pack (.atom false) (send (tally n)) r 0 (b::env)))
      have h := complete (d+1) ((d+1)*n) (k := emit) step
      rw [Nat.mul_succ,Nat.add_comm ((d+1)*n) (d+1),tally_succ,send_cons]
      exact h.mono (by simp only [Nat.mul_succ]; omega)
  exact (run n).tie.mono (by change _ ≤ (8*(d+1)+16)*(n+1); rw [Nat.mul_add,Nat.mul_one]; nlinarith)

/-- Growing a constant-length list of copies does not increase the register
bank. Each pass appends a copy of the original ruler. -/
theorem generate_repeat {R : ℕ} (hR : 4 ≤ R) :
    KernelEffectiveFamily.Family R (fun n : ℕ => fun t : Tally => List.replicate n t) := by
  let seed := fun t : Tally => (t,([] : List Tally))
  let step := fun t : Tally × List Tally => (t.1,t.1 :: t.2)
  have hseed : RegisterWitness.Easy R seed := RegisterWitness.Easy.identity.pair (by omega)
    (RegisterWitness.Easy.const (by omega) [])
  have hstep : RegisterWitness.Easy R step :=
    (RegisterWitness.Easy.fst hR).pair (by omega) RegisterWitness.Easy.cons
  have base := KernelEffectiveFamily.Family.fixed (P := ℕ) hseed
  have bulk := base.comp (KernelEffectiveFamily.Family.iterate_fixed hstep)
  apply (bulk.comp (KernelEffectiveFamily.Family.fixed (RegisterWitness.Easy.snd (by omega)))).congr
  intro n t
  have h : step^[n] (seed t) = (t,List.replicate n t) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
  exact congrArg Prod.snd h

private theorem bit_cost (xs : List Bool) : size xs=2*xs.length+1 :=
  columns_size 0 xs

/-- Compile the zipper from streams already separated at their slot boundaries.
The arity controls the number of nested right-component calls. -/
theorem generate_streams : ∀ᶠ R in atTop, EffectiveTask.Family R
    (fun n (xs : List (Column n)) => xs.length)
    (fun n xs => send (bitStreams n xs)) (fun _ xs => send xs) := by
  let drop := Task.dropRight (fun xs : List (Column 0) => send xs)
    (fun _ => send ([] : List (List Bool)))
  let zip := Task.zipTrees (Prod.fst : Tree × Tree → Tree) Prod.snd
  filter_upwards [eventually_ge_atTop 3,RegisterSelect.checked_eventually drop,RegisterSelect.checked_eventually zip]
    with R hR hd hz
  obtain ⟨d,wd,rd⟩ := hd
  obtain ⟨z,wz,rz⟩ := hz
  let t : Template := .join Template.right (.fixed z)
  refine ⟨t.iterate d,t.effective_iterate d,?_⟩
  intro n
  induction n with
  | zero =>
    refine ⟨wd,?_⟩
    apply (show Runs d _ _ _ from rd).bound 4
    intro xs
    change size xs+1+1 ≤ 4*(xs.length+1)
    rw [columns_size]
    omega
  | succ n ih =>
    change Within R ((Template.subst (t.iterate d n) Template.right).join z) ∧ _
    rw [Template.subst_right]
    refine ⟨⟨KernelEffectiveFamily.within_right hR ih.1,wz⟩,?_⟩
    let tail (xs : List (Column (n+1))) := xs.map Prod.snd
    let hd' (xs : List (Column (n+1))) := send (xs.map Prod.fst)
    let pair (v : Column (n+1)) : Tree × Tree := (send v.1,send v.2)
    have input (xs : List (Column (n+1))) :
        Tree.fork (Task.forest Prod.fst (xs.map pair)) (Task.forest Prod.snd (xs.map pair)) =
          Tree.fork (hd' xs) (send (tail xs)) := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons,Task.forest_cons,Tree.fork.injEq] at ih ⊢
        exact ⟨congrArg (Tree.fork (send x.1)) ih.1,congrArg (Tree.fork (send x.2)) ih.2⟩
    have output (xs : List (Column (n+1))) :
        Task.forest (fun w => Tree.fork w.1 w.2) (xs.map pair) = send xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => exact congrArg (Tree.fork (send x)) ih
    have merge := ((show Runs z _ _ _ from rz).on (List.map pair)).conform (fun _ => rfl) input output
    have full := (runRight (ih.2.on tail) hd').comp merge
    change Runs ((Template.subst (t.iterate d n) Template.right).join z) _ _ _
    rw [Template.subst_right]
    apply full.bound (2*n+10)
    intro xs
    have c := (Tree.fork.inj (input xs))
    change size (xs.map Prod.fst)+(tail xs).length+
      ((Task.forest Prod.fst (xs.map pair)).count+(Task.forest Prod.snd (xs.map pair)).count)+1 ≤ _
    rw [c.1,c.2]
    change size (xs.map Prod.fst)+(tail xs).length+
      (size (xs.map Prod.fst)+size (tail xs))+1 ≤ _
    rw [bit_cost,columns_size n]
    simp only [tail,List.length_map]
    ring_nf
    omega

end RegisterAlign

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterAlignEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.KernelScaleStream.split_paired_left _root_.OAI.Computability.NearSquareRoot.KernelScaleStream.split_paired_right _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.decode_flatBits _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterTagCoded.columnUnrank_rank _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective alignment of flat binary table addresses

A finite unary divisor is compiled from the slot count. A fixed segmentation
program splits the resulting equal-width streams before their bits are zipped
into columns. All arities share a single register bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterAlign
open IntegerMultiplication Code CommonRegisters GeneratorSyntax KernelSelectorAlign Filter
open EffectiveTask (Runs)

open _root_.OAI.Computability.NearSquareRoot.RegisterAlign (slotRulers)

theorem generate_flat_streams : ∀ᶠ R in atTop, EffectiveTask.Family R
    (fun n (xs : List (Column n)) => xs.length)
    (fun n xs => send (flatBits n xs)) (fun n xs => send (bitStreams n xs)) := by
  let rulerTask := RegisterSelect.easy_eventually (Code.Easy.ruler (Code.Easy.identity (X := List Bool)))
  let segTask := RegisterSelect.easy_eventually (Piecework.easy (X := Bool)).fstCompose
  let dupTask := RegisterSelect.checked_eventually (Task.copy (send (X := List Bool)))
  filter_upwards [eventually_ge_atTop 4,rulerTask,segTask,dupTask] with R hR hr hs hd
  obtain ⟨u,wu,ru⟩ := hr
  obtain ⟨s,ws,rs⟩ := hs
  obtain ⟨d,wd,rd⟩ := hd
  obtain ⟨rep,er,spec⟩ := generate_repeat hR
  have e : Effective ltr (fun n : ℕ => rep (n+1)) := er.comp Computable.succ
  let count (n : ℕ) := (u.join (RegisterDivide.command n)).join (rep (n+1))
  have ec : Effective ltr count := ((effective_const ltr u).join effective_divide).join e
  refine ⟨fun n => (d.join (KernelEffectiveFamily.leftCmd (count n))).join s,
    ((effective_const _ _).join (KernelEffectiveFamily.effective_left ec)).join (effective_const _ _),?_⟩
  intro n
  refine ⟨⟨⟨wd,KernelEffectiveFamily.within_left (by omega) ⟨⟨wu,RegisterDivide.within (by omega) n⟩,
    (spec (n+1)).1⟩⟩,ws⟩,?_⟩
  let src := flatBits n
  let W (xs : List (Column n)) := tally xs.length
  have extract := (show Runs u size send (fun x : List Bool => send (ruler x)) from ru).on src
  have width := (run_divide n).on (fun xs : List (Column n) => xs.length)
  have fit (xs : List (Column n)) : send (ruler (src xs)) = send (tally ((n+1)*xs.length)) := by
    rw [← recover_tally (ruler (src xs))]
    simp [src]
  have width' := (extract.conform (fun _ => rfl) (fun _ => rfl) fit).comp width
  have repeats := (show Runs (rep (n+1)) size send (fun t : Tally => send (List.replicate (n+1) t))
    from (spec (n+1)).2).on W
  have rulers := width'.comp repeats
  have dup := (show Runs d _ _ _ from rd).on src
  have joint := dup.comp (runLeft rulers (fun xs => send (src xs)))
  let packet (xs : List (Column n)) := (List.replicate (n+1) (W xs),src xs)
  have cut := (show Runs s _ _ _ from rs).on packet
  have same (xs : List (Column n)) : (Piecework.segment (packet xs).1 (packet xs).2).1 = bitStreams n xs := by
    dsimp only [packet,W,src,flatBits]
    rw [← slotRulers,Piecework.prescribed]
  have full := joint.comp (cut.conform (fun _ => rfl) (fun _ => rfl) (fun xs => congrArg send (same xs)))
  apply full.bound (20*(n+1)+20)
  intro xs
  have sizeRep (k : ℕ) : size (List.replicate k (W xs)) = k*(2*xs.length+2)+1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp [List.replicate_succ,size_cons,size_tally,W,ih,Nat.succ_mul] at *
      omega
  change size (src xs) + (size (src xs)+xs.length+size (W xs)) + size (packet xs) + 1 ≤
    (20*(n+1)+20)*(xs.length+1)
  rw [show size (packet xs) = size (List.replicate (n+1) (W xs))+size (src xs)+1 from rfl,
    sizeRep,columns_size 0,flat_length,size_tally]
  simp only [W,tally_length]
  ring_nf
  omega

/-- The arity is the sole generator parameter. For each arity the emitted
program aligns every width in time linear in its column count. -/
theorem generate : ∀ᶠ R in atTop, EffectiveTask.Family R
    (fun n (xs : List (Column n)) => xs.length)
    (fun n xs => send (flatBits n xs)) (fun _ xs => send xs) := by
  filter_upwards [generate_flat_streams,generate_streams] with R hf ha
  obtain ⟨f,ef,sf⟩ := hf
  obtain ⟨a,ea,sa⟩ := ha
  refine ⟨fun n => (f n).join (a n),ef.join ea,fun n => ⟨⟨(sf n).1,(sa n).1⟩,?_⟩⟩
  exact ((sf n).2.comp (sa n).2).bound 2 fun x => by change x.length+x.length+1 ≤ 2*(x.length+1); omega

end RegisterAlign

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterAlignEffectiveMap
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective map on a forest with an elementwise promise

The command parks the unprocessed head in register one and maps the tail.
It then restores the head and calls the callback with the completed tail
still parked beneath it. Both transports therefore cost time proportional
to the input head.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveMap
open IntegerMultiplication Code GeneratorSyntax CommonRegisters

theorem effective {P : Type} [Primcodable P] {c : P → Cmd} (h : Effective ltr c) :
    Effective ltr (fun p => program (c p)) := by
  unfold program
  apply Effective.tie
  unfold body
  apply KernelEffectiveFamily.effective_splitRoot
  · intro; exact effective_const _ _
  · exact (effective_const _ (move 0 1 2)).join ((effective_const _ (Prog.again 0)).join
      ((effective_const _ (move 1 0 2)).join (h.join (effective_const _ (pack 0)))))

theorem within {R : ℕ} (hR : 3 ≤ R) {c : Cmd} (h : Within R c) : Within R (program c) := by
  simp [program,body,RegisterWitness.splitRoot_within,Within,move,forward,forwardBody,flood,give,pack,h]
  omega

theorem run (c : Cmd) {F X : Type*} (p q : F → X → Tree) (cost : F → X → ℕ)
    (B : F → X → Prop)
    (h : EffectiveTask.Runs c (fun x : {x : F × X // B x.1 x.2} => cost x.val.1 x.val.2)
      (fun x => p x.val.1 x.val.2) (fun x => q x.val.1 x.val.2)) :
    EffectiveTask.Runs (program c) (fun x : {x : F × List X // ∀ i ∈ x.2, B x.1 i} =>
      costSum (cost x.val.1) x.val.2 + (Task.forest (p x.val.1) x.val.2).count)
      (fun x => Task.forest (p x.val.1) x.val.2) (fun x => Task.forest (q x.val.1) x.val.2) := by
  obtain ⟨C,hc⟩ := h
  let D := C+100
  refine ⟨D,fun ⟨⟨f,xs⟩,valid⟩ env r => ?_⟩
  let G := body c::env
  have fits (ys : List X) (ok : ∀ x∈ys, B f x) (deck : Deck) :
      Fits G (body c) (pile 0 (Task.forest (p f) ys) deck) (pile 0 (Task.forest (q f) ys) deck)
        (D*(costSum (cost f) ys + (Task.forest (p f) ys).count)) := by
    induction ys generalizing deck with
    | nil =>
      apply (fits_bit (b:=false) (c:=fun _ => give 0 false) (fits_give false deck 0 G)).mono
      simp [D,Tree.count]
    | cons y ys ih =>
      have park := fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide) (p f y) G
        (pile 0 (Task.forest (p f) ys) deck)
      rw [pile_comm 1 _ _ 0 _ (by decide)] at park
      have tail := Fits.again0 (ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) (pile 1 (p f y) deck))
      have restore := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) (p f y) G
        (pile 0 (Task.forest (q f) ys) deck)
      rw [pile_comm 1 _ _ 0 _ (by decide)] at restore
      have call := hc ⟨(f,y),ok y List.mem_cons_self⟩ G (pile 0 (Task.forest (q f) ys) deck)
      apply (fits_pair (park.join (tail.join (restore.join (call.join (fits_pack _ _ deck 0 G)))))).mono
      simp only [costSum_cons,Task.forest_cons,Tree.count,D,Nat.add_mul,Nat.mul_add,Nat.mul_one]
      omega
  apply (Fits.tie (fits xs valid r)).mono
  simp only [Nat.mul_add,Nat.mul_one]
  omega

end EffectiveMap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterAlignEffectiveTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.empty_len _root_.OAI.Computability.IntegerMultiplication.Packed.empty_rev _root_.OAI.Computability.IntegerMultiplication.Packed.empty_val _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.KernelScaleStream.split_paired_left _root_.OAI.Computability.NearSquareRoot.KernelScaleStream.split_paired_right _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterTagCoded.columnUnrank_rank _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective generation of binary column tables

One fixed command enumerates full-width addresses, preserving leading zeroes.
Another fixed command reads the binary digits of an address. Compiling a
parameterised lookup into this traversal requires only command composition
and a list map; the resulting command file is computed from the same parameter.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveColumns
open IntegerMultiplication Code CommonRegisters GeneratorSyntax EffectiveTask Filter
open KernelSelectorAlign
open Adic

private theorem digit_size (i : Fin 2) : size i+1 ≤ 4 := by
  change size (tally i.val)+1 ≤ 4
  rw [size_tally,tally_length]
  omega

private theorem width_of_mem {t : Tally} {w : Raw 2} (h : w ∈ shoots 2 t) : w.length=t.length := by
  obtain ⟨x,rfl⟩ := (Strip.Series.elements ..).mp h
  exact Adic.length x

private theorem tabulate {F Y : Type} [Codec Y] (k : F → ℕ) (v : F → Raw 2 → Y)
    (gen one : Cmd) (generate : Runs gen (fun t : Tally => (t.length+1)*2^t.length)
      send (fun t => send (shoots 2 t)))
    (lookup : Runs one (fun u : {s : F × Raw 2 // s.2.length=k s.1} => k u.val.1)
      (fun u => send u.val.2) (fun u => send (v u.val.1 u.val.2))) :
    Runs (gen.join (EffectiveMap.program one)) (fun f => (k f+1)*2^k f)
      (fun f => send (tally (k f))) (fun f => send ((shoots 2 (tally (k f))).map (v f))) := by
  let words (f : F) := shoots 2 (tally (k f))
  let dom (f : F) : {s : F × List (Raw 2) // ∀ w∈s.2, w.length=k s.1} :=
    ⟨(f,words f),fun w hw => (width_of_mem hw).trans (tally_length _)⟩
  have many := (EffectiveMap.run one (fun _ : F => send (X:=Raw 2)) (fun f w => send (v f w))
    (fun f _ => k f) (fun f w => w.length=k f) lookup).on dom
  have output (f : F) :
      Task.forest (fun w => send (v f w)) (words f) = send ((words f).map (v f)) :=
    (Task.forest_map send (v f) _).symm.trans (Task.forest_send _)
  have scan : Runs (EffectiveMap.program one)
      (fun f => costSum (fun _ : Raw 2 => k f) (words f) + size (words f))
      (fun f => send (words f)) (fun f => send ((words f).map (v f))) :=
    many.conform (fun f => by simp [dom,size]) (fun f => by simp [dom]) (fun f => output f)
  have enumeration := generate.on (fun f : F => tally (k f))
  apply (enumeration.comp scan).bound 10
  intro f
  have sz := Adic.tally_bound 2 4 digit_size (tally (k f))
  have cc : costSum (fun _ : Raw 2 => k f) (words f) = 2^k f*k f := by
    simp [costSum,words,List.map_const']
  change ((tally (k f)).length+1)*2^(tally (k f)).length+
    (costSum (fun _ : Raw 2 => k f) (words f)+size (words f))+1 ≤ _
  rw [cc,tally_length]
  dsimp only [words]
  simp only [tally_length] at sz
  nlinarith [Nat.zero_le (2^k f)]

private theorem address_lookup (a : ℕ) {Y : Type} [Codec Y] (v : List (Column a) → Y)
    (readBits lookup : Cmd) (read : Runs readBits size (send (X:=Raw 2))
      (fun w => send (w.map KernelSelector.digitBit)))
    (one : Runs lookup List.length (fun xs => send (flatBits a xs)) (fun xs => send (v xs))) :
    Runs (readBits.join lookup) (fun u : {s : ℕ × Raw 2 // s.2.length=(a+1)*s.1} => (a+1)*u.val.1)
      (fun u => send u.val.2) (fun u => send (v (decode a u.val.1 (u.val.2.map KernelSelector.digitBit)))) := by
  let U := {s : ℕ × Raw 2 // s.2.length=(a+1)*s.1}
  let cs (u : U) := decode a u.val.1 (u.val.2.map KernelSelector.digitBit)
  have good (u : U) : (u.val.2.map KernelSelector.digitBit).length=(a+1)*u.val.1 := by simpa using u.property
  have cells := (one.on cs).conform
    (fun u : U => decode_length a u.val.1 _ (good u))
    (fun u : U => congrArg send (flatBits_decode a u.val.1 _ (good u))) (fun _ => rfl)
  have bits := read.on (fun u : U => u.val.2)
  apply (bits.comp cells).bound 6
  intro u
  have sz := Adic.raw_size 2 4 digit_size u.val.2
  rw [u.property] at sz
  have hs : u.val.1≤(a+1)*u.val.1 := Nat.le_mul_of_pos_left _ (by omega)
  change size u.val.2 + u.val.1+1 ≤ _
  omega

theorem tableCommand_effective {P : Type} [Primcodable P] (generator reader : Cmd)
    {lookup : P → Cmd} (h : Effective ltr lookup) :
    Effective ltr (fun p => tableCommand generator reader (lookup p)) :=
  (effective_const ltr generator).join (EffectiveMap.effective ((effective_const ltr reader).join h))

theorem tableCommand_within {R : ℕ} (hR : 3 ≤ R) {generator reader lookup : Cmd}
    (hg : Within R generator) (hr : Within R reader) (hl : Within R lookup) :
    Within R (tableCommand generator reader lookup) := ⟨hg,EffectiveMap.within hR ⟨hr,hl⟩⟩

theorem tableCommand_runs {Y : Type} [Codec Y] (a : ℕ) (v : List (Column a) → Y)
    {generator reader lookup : Cmd}
    (gen : Runs generator (fun t : Tally => (t.length+1)*2^t.length) send (fun t => send (shoots 2 t)))
    (read : Runs reader size (send (X:=Raw 2)) (fun w => send (w.map KernelSelector.digitBit)))
    (one : Runs lookup List.length (fun xs => send (flatBits a xs)) (fun xs => send (v xs))) :
    Runs (tableCommand generator reader lookup) (fun f => ((a+1)*f+1)*2^((a+1)*f))
      (fun f => send (tally ((a+1)*f))) (fun f => send ((KernelSelector.addressColumns a f).map v)) := by
  have h := tabulate (fun f => (a+1)*f) (fun f w => v (decode a f (w.map KernelSelector.digitBit)))
    generator (reader.join lookup) gen (address_lookup a v reader lookup read one)
  simpa only [tableCommand,KernelSelector.addressColumns,List.map_map,Function.comp_def] using h

/-- The register cutoff is independent of the parameter type, arity, tag
alphabet, and lookup program. The encoded lookup and its compiled table may
have parameter-dependent running-time constants. -/
theorem generateColumnTable : ∀ᶠ R : ℕ in atTop, ∀ {P : Type} [Primcodable P]
    (arity : P → ℕ) {Y : P → Type} [∀ p,Codec (Y p)] (v : ∀ p, List (Column (arity p)) → Y p),
    Family R (fun _ => List.length) (fun p xs => send (flatBits (arity p) xs)) (fun p xs => send (v p xs)) →
    Family R (fun p f => ((arity p+1)*f+1)*2^((arity p+1)*f))
      (fun p f => send (tally ((arity p+1)*f))) (fun p f => send ((KernelSelector.addressColumns (arity p) f).map (v p))) := by
  have bits := RegisterSelect.easy_eventually ((Code.Easy.finite KernelSelector.digitBit).mapping)
  have gen := RegisterSelect.checked_eventually (Adic.generate 2 (by decide))
  filter_upwards [bits,gen,eventually_ge_atTop 3] with R hbits hgen hR
  intro P _ arity Y _ v fam
  obtain ⟨reader,wr,hr⟩ := hbits
  obtain ⟨generator,wg,hg⟩ := hgen
  obtain ⟨lookup,effective,hlookup⟩ := fam
  refine ⟨fun p => tableCommand generator reader (lookup p),tableCommand_effective _ _ effective,?_⟩
  intro p
  obtain ⟨wl,hl⟩ := hlookup p
  exact ⟨tableCommand_within hR wg wr wl,tableCommand_runs _ _ hg hr hl⟩

/-- Compile directly from a lookup on aligned columns. Arity computation,
address enumeration, parsing, and repeated lookup are all included. -/
theorem tabulateColumnLookup : ∀ᶠ R : ℕ in atTop, ∀ {P : Type} [Primcodable P]
    (arity : P → ℕ) (_ : Computable arity) {Y : P → Type} [∀ p,Codec (Y p)]
    (v : ∀ p, List (Column (arity p)) → Y p),
    Family R (fun p => List.length (α := Column (arity p))) (fun _ => send) (fun p xs => send (v p xs)) →
    Family R (fun p f => ((arity p+1)*f+1)*2^((arity p+1)*f))
      (fun p f => send (tally ((arity p+1)*f))) (fun p f => send ((KernelSelector.addressColumns (arity p) f).map (v p))) := by
  filter_upwards [generateColumnTable,RegisterAlign.generate] with R table alignment
  intro P _ arity arityFile Y _ v lookup
  apply table arity v
  apply ((alignment.reindex arity arityFile).comp lookup).bound (fun _ => 2)
  intro p xs
  omega

end EffectiveColumns

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective compilation of tagged scalar actions

The dispatch consumes the unary tag on register zero. Each table entry
contributes a pair of inspections to the finite control, and an out-of-range
tag selects the supplied default action.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveSelect
open IntegerMultiplication Code CommonRegisters GeneratorSyntax KernelEffectiveFamily
open RegisterWitness (splitRoot_within)

private theorem split_file (atom node : Cmd) :
    splitFile (file ltr atom) (file ltr node) = file ltr (split atom node) := by
  unfold split splitRoot splitFile
  rw [← lookFile_file]
  apply congrArg (lookFile 0)
  apply List.map_congr_left
  rintro (_|(_|_|_)) _ <;> exact joinFile_file ..

private theorem split_computable : Computable₂ splitFile := by
  apply primrec_lookFile.to_comp.comp (Computable.const 0)
  apply computable_options_map
  intro top _
  rcases top with _|(_|_|_)
  all_goals apply primrec_joinFile.to_comp.comp (Computable.const _)
  all_goals first | exact Computable.fst | exact Computable.snd | exact Computable.const _

private theorem choose_effective {P : Type} [Primcodable P] (action : P → Cmd) (default : P)
    (h : Effective ltr action) : Effective ltr (chooseCmd action default) := by
  let z := file ltr ((discard 0).join (action default))
  let step (p : P) (r : File) := splitFile (file ltr (action p)) (splitFile r (file ltr .pass))
  have hc : Computable (fun ps : List P => ps.foldr step z) := by
    apply computable_foldr (l := id) (f := fun _ v => step v.1 v.2) Computable.id (Computable.const _)
    exact split_computable.comp (h.comp (Computable.fst.comp Computable.snd))
      (split_computable.comp (Computable.snd.comp Computable.snd) (Computable.const _))
  apply hc.of_eq
  intro ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.foldr_cons,step,chooseCmd,ih,split_file]

private theorem choose_within {P : Type} {R : ℕ} (hR : 0 < R) (action : P → Cmd) (default : P)
    (h : ∀ p, Within R (action p)) (ps : List P) : Within R (chooseCmd action default ps) := by
  induction ps with
  | nil =>
    exact ⟨by simp [Code.discard,Code.forward,Code.forwardBody,Code.flood,Within,hR],h default⟩
  | cons p ps ih =>
    exact splitRoot_within.mpr ⟨hR,h _,h _,splitRoot_within.mpr ⟨hR,ih,ih,trivial⟩⟩

private theorem choose_fits {P X Y : Type} [Codec X] [Codec Y] (action : P → Cmd)
    (f : P → X → Y) (default : P) (h : ∀ p, Runs (action p) (f p)) (ps : List P) :
    ∃ C : ℕ, ∀ (tag : Tally) (x : X) env r,
      Fits env (chooseCmd action default ps) (pile 0 (send tag) (pile 0 (send x) r))
        (pile 0 (send (f (ps.getD tag.length default) x)) r) (C*(size tag+size x+1)) := by
  induction ps with
  | nil =>
    obtain ⟨C,hc⟩ := h default
    refine ⟨C+20,fun tag x env r => ?_⟩
    have drop := fits_discard 0 (send tag) env (pile 0 (send x) r)
    have b := (drop.join (hc x env r))
    have m := Nat.mul_le_mul_left C (by omega : size x+1 ≤ size tag+size x+1)
    change Fits _ _ _ (pile 0 (send (f default x)) r) _
    apply b.mono
    change 17*size tag+C*(size x+1)+2 ≤ _
    rw [Nat.add_mul]
    omega
  | cons p ps ih =>
    obtain ⟨C,hp⟩ := h p
    obtain ⟨D,hd⟩ := ih
    refine ⟨C+D+8,fun tag x env r => ?_⟩
    cases tag with
    | nil =>
      apply (fits_bit (c := fun _ => action p) (b := false) (hp x env r)).mono
      simp only [size_nil,Nat.add_mul]
      have := Nat.mul_le_mul_left C (by omega : size x+1 ≤ 1+size x+1)
      omega
    | cons u tag =>
      cases u
      apply (fits_pair (fits_bit (b := false) (c := fun _ => chooseCmd action default ps)
        (hd tag x env r))).mono
      simp only [size_tally,List.length_cons,Nat.add_mul]
      have := Nat.mul_le_mul_left D (by omega : 2*tag.length+1+size x+1 ≤ 2*(tag.length+1)+1+size x+1)
      omega

/-- Turn one effective scalar action into a whole finite table indexed by a
unary tag. Table length and contents affect only the generated code and clock. -/
theorem table {P X Y : Type} [Primcodable P] [Codec X] [Codec Y] {R : ℕ} (hR : 0 < R)
    {f : P → X → Y} (default : P) (h : Family R f) :
    Family R (fun ps : List P => fun s : Tally × X => f (ps.getD s.1.length default) s.2) := by
  obtain ⟨action,eff,sound⟩ := h
  let c := chooseCmd action default
  refine ⟨fun ps => split .pass (c ps),?_,fun ps => ⟨?_,?_⟩⟩
  · apply (split_computable.comp (Computable.const (file ltr .pass)) (choose_effective action default eff)).of_eq
    exact fun _ => split_file ..
  · exact splitRoot_within.mpr ⟨hR,trivial,trivial,choose_within hR action default (fun p => (sound p).1) ps⟩
  · obtain ⟨C,hc⟩ := choose_fits action f default (fun p => (sound p).2) ps
    refine ⟨C+4,fun ⟨tag,x⟩ env r => (fits_pair (hc tag x env r)).mono ?_⟩
    simp only [size_prod,Nat.add_mul]
    have := Nat.mul_le_mul_left C (by omega : size tag+size x+1 ≤ size tag+size x+1+1)
    omega

end EffectiveSelect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectSpectator
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tag-independent transport commands for the scale bank

Expanding spectator positions and zipping scalar tags with records operate on
whole encoded trees. Their register bound is independent of the number of tags.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterSelect
open IntegerMultiplication Code Filter RegisterWitness KernelScaleSpectator

/-- Replacing payloads by their literal tree encodings changes no input symbol. -/
theorem send_erase {X : Type*} [Codec X] (xs : List X) : send (xs.map send) = send xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,send_cons,ih]
    rfl

/-- The very same instruction tree expands every record encoding and both
counts. The clock is a single absolute multiple of the repeated input volume. -/
theorem spectator_command : ∀ᶠ R in atTop, ∃ (cmd : Cmd) (C : ℕ), CommonRegisters.Within R cmd ∧
    ∀ {X : Type} [Codec X] (p b : ℕ) (xs : List X), 0 < p → 0 < b → ∀ env,
    Fits.value env cmd 0 (send ((tally p,tally b),xs)) (send (expand p b xs)) (C*(p*b*size xs+1)) := by
  let run := expandPositive (fun k : SpectatorInput => k.1.val) (fun k => k.2.1.val) (fun k => k.2.2)
    (fun k => k.1.property) (fun k => k.2.1.property)
  filter_upwards [checked_eventually run] with R h
  obtain ⟨cmd,hr,C,hc⟩ := h
  refine ⟨cmd,C,hr,?_⟩
  intro X inst p b xs hp hb env
  let j : SpectatorInput := (⟨p,hp⟩,⟨b,hb⟩,xs.map send)
  have e := hc j env
  change Fits.value env cmd 0 (send ((tally p,tally b),xs.map send)) (send (expand p b (xs.map send)))
    (C*(p*b*size (xs.map send)+1)) at e
  have output : send (expand p b (xs.map send)) = send (expand p b xs) :=
    (congrArg send (map_expand send p b xs)).symm.trans (send_erase (expand p b xs))
  rw [output] at e
  simpa only [size,send_prod,send_erase] using e

end RegisterSelect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectFinish
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiled scalar coefficient tables on address-tagged row banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveScale
open IntegerMultiplication Code CommonRegisters GeneratorSyntax KernelEffectiveFamily RegisterSelect Filter
open KernelComputableDyadic (coefficient)

/-- Every table is compiled into real branches. The generated action on a
scalar row is run once for every address in the dynamically sized bank. -/
theorem finish_family : ∀ᶠ R in atTop, Family R finish := by
  have gather : Code.Easy (fun p : Packet =>
      zipFair (tally 0) (([],[]) : Dusk.Pair) (p.1,p.2.headD [])) :=
    (Code.Easy.fst.pair (Code.Easy.snd.compose (Iter.leader []))).compose (easy_zip _ _)
  have box : Code.Easy (fun xs : List Dusk.Pair => [xs]) := by fun_prop
  filter_upwards [eventually_ge_atTop 4,easy_eventually gather,easy_eventually box,EffectiveMix.scalarFamily]
    with R hR g b s
  exact ((Family.fixed g).comp ((EffectiveSelect.table (by omega) KernelComputableDyadic.zero s).mapping hR)).comp
    (Family.fixed b)

theorem tag_erase {n : ℕ} (l : List (Fin n)) : send (l.map unaryTag) = send l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,send_cons,ih]; rfl

/-- On the input used by the scale grammar, the compiled nonlinear branch
selection returns exactly the address-dependent mathematical output. -/
theorem finish_rows {q : ℕ} {F : Type} (values : List Coeff) (rows : List F)
    (sig : F → Fin q → ZMod 2) (x y : F → Dusk.Pair)
    (he : ∀ z ∈ rows, KernelScaleRecord.applyCoeff (KernelComputableSelector.table values (sig z)) (x z) = y z) :
    finish values ((rows.map fun z => unaryTag (KernelComputableAddress.packSig q (sig z))),[rows.map x]) = [rows.map y] := by
  unfold finish
  simp only [List.headD_cons,fair,List.map_map,Function.comp_def]
  apply congrArg (fun l => [l])
  apply List.map_congr_left
  intro z hz
  change KernelScaleRecord.applyCoeff (coefficient (values.getD (tally _).length _)) _ = _
  rw [tally_length]
  exact he z hz

end EffectiveScale

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectLink
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-command contracts for linking generated scale operations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveScale
open IntegerMultiplication Code CommonRegisters GeneratorSyntax KernelEffectiveFamily

namespace TimedAt
variable {I J : Type} {c d : Cmd} {a b : I → ℕ} {p q s : I → Tree}

theorem right (hc : TimedAt c a p q) (sib : I → Tree) :
    TimedAt (rightCmd c) (fun i => (sib i).count+a i)
      (fun i => .fork (sib i) (p i)) (fun i => .fork (sib i) (q i)) := by
  obtain ⟨C,h⟩ := hc
  refine ⟨91+C,fun i env r => ?_⟩
  have save := fits_move (i:=0) (u:=2) (j:=1) (by decide) (by decide) (sib i) env (pile 0 (p i) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at save
  have back := fits_move (i:=1) (u:=2) (j:=0) (by decide) (by decide) (sib i) env (pile 0 (q i) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at back
  apply (fits_pair (save.join ((h i env (pile 1 (sib i) r)).join
    (back.join (fits_pack (sib i) (q i) r 0 env))))).mono
  rw [Nat.add_mul]
  have hmul := Nat.mul_le_mul_left C (by omega : a i+1 ≤ (sib i).count+a i+1)
  dsimp only
  omega

end TimedAt
end EffectiveScale

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectCore
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linking a generated tag table to its physical scalar actions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveScale
open IntegerMultiplication Code CommonRegisters GeneratorSyntax KernelEffectiveFamily KernelPass Filter
open KernelPass.ComputableSyntax KernelScaleBank
open KernelScaleSpectator (expand)
open _root_.OAI.Computability.NearSquareRoot.KernelScaleBank (tags)
open _root_.OAI.Computability.NearSquareRoot.KernelScaleBank (tag_order)
open _root_.OAI.Computability.NearSquareRoot.KernelScaleBank (bounds)
open _root_.OAI.Computability.NearSquareRoot.KernelScaleBank (tagUnit)
open _root_.OAI.Computability.NearSquareRoot.KernelScaleBank (tag_size)
open _root_.OAI.Computability.NearSquareRoot.KernelScaleBank (list_vol)
open _root_.OAI.Computability.NearSquareRoot.KernelScaleBank (bank_size)

theorem computable_tagParams : Computable tagParams :=
  Computable.fst.pair ((primrec_arg.to_comp.comp Computable.snd (Computable.const 0)).pair
    (Primrec.list_tail.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))))

private theorem clock {a q : ℕ} {I F : Type} (L : Layout a I F)
    (test : Column (a+1) → Fin q → ZMod 2) (w : I → ℕ)
    (x : ∀ i, F → Dusk.Grain (w i)) (i : I) :
    let ns (i : I) := (tally (L.prefixCount i),tally (L.suffixCount i))
    let big (i : I) := expand (L.prefixCount i) (L.suffixCount i) (tags L test i)
    size (ns i) + (width L i+1)*2^(width L i) + L.prefixCount i*L.suffixCount i*size (tags L test i) +
      size (big i,bank L x i)+1 ≤ (2*tagUnit q+32)*(_root_.OAI.Computability.NearSquareRoot.KernelScaleBank.volume L w i+1) := by
  let ns (i : I) := (tally (L.prefixCount i),tally (L.suffixCount i))
  let big (i : I) := expand (L.prefixCount i) (L.suffixCount i) (tags L test i)
  obtain ⟨hN,hP,hS,hPS⟩ := bounds L i
  have hW := Nat.mul_le_mul_right (width L i+1) hN
  have sz := KernelScaleSpectator.size_expand (L.prefixCount i) (L.suffixCount i) (tags L test i)
  have tt : size (big i) ≤ tagUnit q * (L.rows i).length + 1 := by
    dsimp only [big]
    rw [tag_order L _ i]
    exact list_vol _ _ _ (fun _ => tag_size q _)
  have bb := bank_size L x i
  change size (ns i) + (width L i+1)*2^(width L i) +
    L.prefixCount i * L.suffixCount i * size (tags L test i) +
    size (big i,bank L x i) + 1 ≤ _
  change size (big i) + _ = _ at sz
  simp only [ns,size_prod,size_tally,tally_length]
  let V := (L.rows i).length * (width L i+w i+1)
  have rowV : (L.rows i).length ≤ V := Nat.le_mul_of_pos_right _ (by omega)
  have wV : (L.rows i).length * (w i+1) ≤ V := Nat.mul_le_mul_left _ (by omega)
  have gV : (width L i+1)*2^(width L i) ≤ V := by
    rw [Nat.mul_comm]
    exact hW.trans (Nat.mul_le_mul_left _ (by omega))
  have tV := Nat.mul_le_mul_left (tagUnit q) rowV
  have bV : size (bank L x i) ≤ 4*V + 4*V + 3 := by nlinarith only [bb,wV,rowV]
  change _ ≤ (2*tagUnit q+32)*(V+1)
  nlinarith only [tV,tt,sz,bV,gV,rowV,hP,hS,hPS]

/-- The emitter is a straight-line composition of an address scan, the
fixed spectator expansion, and the generated coefficient actions. -/
theorem core_family (tagsRun : ∀ᶠ R in atTop, ∃ c : Tags → Cmd, Effective ltr c ∧
    ∀ p, Within R (c p) ∧ TagRuns p (c p)) :
    ∀ᶠ R in atTop, ∃ c : Params → Cmd, Effective ltr c ∧ ∀ p, Within R (c p) ∧ CoreRuns p (c p) := by
  filter_upwards [eventually_ge_atTop 4,tagsRun,RegisterSelect.spectator_command,finish_family]
    with R hR ht he hf
  obtain ⟨tag,hTag,tRuns⟩ := ht
  obtain ⟨spect,C,sWithin,sRun⟩ := he
  obtain ⟨apply,hApply,aRuns⟩ := hf
  let choose (p : Params) := tag (tagParams p)
  let coef (p : Params) := apply p.2.2.2
  let source (p : Params) := (leftCmd ((rightCmd (choose p)).join spect)).join (coef p)
  have tg : Effective ltr choose := hTag.comp computable_tagParams
  have cf : Effective ltr coef := hApply.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  refine ⟨source,(effective_left ((effective_right tg).join (effective_const ltr spect))).join cf,?_⟩
  intro p
  obtain ⟨wTag,runTag⟩ := tRuns (tagParams p)
  obtain ⟨wApply,runApply⟩ := aRuns p.2.2.2
  refine ⟨⟨within_left (by omega) ⟨within_right (by omega) wTag,sWithin⟩,wApply⟩,?_⟩
  intro I F L w x y ok
  let t : Column (p.1+1) → Fin (arg p.2 0) → ZMod 2 := test (tagParams p)
  let s (i : I) := tags L t i
  let ns (i : I) := (tally (L.prefixCount i),tally (L.suffixCount i))
  let big (i : I) := expand (L.prefixCount i) (L.suffixCount i) (s i)
  have gen := TimedAt.on runTag (fun i => 2*L.h i)
  have exp : TimedAt spect (fun i => L.prefixCount i*L.suffixCount i*size (s i))
      (fun i => send (ns i,s i)) (fun i => send (big i)) :=
    ⟨C,fun i => sRun _ _ _ (L.prefix_pos i) (L.suffix_pos i)⟩
  have A := ((gen.right (fun i => send (ns i))).join exp).left (fun i => send (bank L x i))
  let raw (i : I) := ((big i).map unaryTag,bank L x i)
  have same (i : I) : finish p.2.2.2 (raw i) = bank L y i := by
    dsimp only [raw,big,s]
    rw [tag_order L _ i]
    simp only [List.map_map]
    apply finish_rows _ (L.rows i) _ (fun z => Dusk.mark (x i z)) (fun z => Dusk.mark (y i z)) (ok i)
  have B : TimedAt (coef p) (fun i => size (big i,bank L x i))
      (fun i => send (big i,bank L x i)) (fun i => send (bank L y i)) := by
    obtain ⟨D,hd⟩ := runApply
    refine ⟨D,fun i env => ?_⟩
    have v := hd (raw i) env
    rw [same] at v
    simpa only [raw,size,send_prod,tag_erase] using v
  exact (A.join B).bound _ fun i => clock L t w x i

end EffectiveScale

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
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

private theorem test_run (env : Env) (w : Word) (r : Reg Ltr) :
    ∃ t ≤ 8*w.length+1, Prog.Run env (testWord w) r t
      (mark r ((w.map symbol).isPrefixOf (r 0))) := by
  induction w generalizing r with
  | nil => exact ⟨1,by simp,.push⟩
  | cons a w ih =>
    let z := symbol a
    change ∃ t ≤ _, Prog.Run env (testStep z (testWord w)) _ t _
    by_cases e : (r 0).head? = some z
    · obtain ⟨tail,tail_eq⟩ := List.head?_eq_some_iff.mp e
      let rr := setTape r 0 tail
      obtain ⟨t,ht,h⟩ := ih rr
      let b := (w.map symbol).isPrefixOf tail
      change Prog.Run env (testWord w) rr t (mark rr b) at h
      have pop : Prog.Run env (.pop 0) r 1 rr := by
        simpa only [rr, tail_eq, List.tail_cons] using (Prog.Run.pop (Γ := env) (i := 0) (r := r))
      have push : Prog.Run env (.push 0 z) (mark rr b) 1 (mark r b) := by
        convert (Prog.Run.push (Γ := env) (i := 0) (x := z) (r := mark rr b)) using 1
        all_goals try with_reducible_and_instances rfl
        funext j
        by_cases h₀ : j = 0 <;> by_cases h₁ : j = 1 <;> simp_all [mark,rr,setTape,b]
      have done := pop.join (h.join push)
      refine ⟨1+(1+1+1+(1+t+1+1)),by simp at ht ⊢; omega,?_⟩
      unfold testStep
      apply Prog.Run.look
      simpa [e,tail_eq,b,z, List.isPrefixOf] using done
    · have bad : ((a::w).map symbol).isPrefixOf (r 0) = false := by
        cases he : r 0 with
        | nil => rfl
        | cons v vs =>
          have hv : v ≠ symbol a := by simpa [he,z] using e
          simp [List.isPrefixOf,hv.symm]
      refine ⟨2,by simp; omega,?_⟩
      rw [bad]
      unfold testStep
      apply Prog.Run.look (n := 1)
      simpa [e,give,mark,setTape] using (Prog.Run.push (Γ := env) (i := 1) (x := Ltr.bit false) (r := r))

private theorem literal_run (env : Env) (w : Word) (r : Reg Ltr) :
    Prog.Run env (literal w) r (3*w.length+1) (setTape r 0 (w.map symbol ++ r 0)) := by
  induction w with
  | nil => simpa [literal,setTape] using (Prog.Run.pass (Γ := env) (r := r) (A := Ltr))
  | cons a w ih =>
    let rr := setTape r 0 (w.map symbol ++ r 0)
    have h := ih.join (Prog.Run.push (Γ := env) (i := 0) (x := symbol a) (r := rr))
    convert h using 1
    · rfl
    · rw [List.length_cons]; omega
    · simp [rr,setTape]

private theorem spell_unique (x y : Tree) (r s : List Ltr) (e : x.spell++r = y.spell++s) :
    x=y ∧ r=s := by
  induction x generalizing y r s with
  | atom b =>
    cases y <;> simp_all [Tree.spell]
  | fork x₁ x₂ h₁ h₂ =>
    cases y with
    | atom b => simp [Tree.spell] at e
    | fork y₁ y₂ =>
      simp only [Tree.spell,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at e
      obtain ⟨rfl,he⟩ := h₁ _ _ _ e
      obtain ⟨rfl,rfl⟩ := h₂ _ _ _ he
      exact ⟨rfl,rfl⟩

private theorem match_tree (u x : Tree) (rest : List Ltr) :
    u.spell.isPrefixOf (x.spell++rest) = decide (u=x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.isPrefixOf_iff_prefix,decide_eq_true_eq]
  exact ⟨fun ⟨t,ht⟩ => (spell_unique u x t rest ht).1,fun h => h ▸ ⟨rest,rfl⟩⟩

private theorem compare (env : Env) (u x : Tree) (r : Deck) :
    Fits env (testWord (u.spell.map ltr)) (pile 0 x r)
      (pile 1 (.atom (decide (u=x))) (pile 0 x r)) (8*u.count+1) := by
  obtain ⟨t,ht,h⟩ := test_run env (u.spell.map ltr) (letters (pile 0 x r))
  refine ⟨t,by simpa using ht,?_⟩
  simpa [letters_pile,mark,setTape,List.map_map,Function.comp_def,match_tree,Tree.spell] using h

private theorem write (env : Env) (v : Tree) (r : Deck) :
    Fits env (literal (v.spell.map ltr)) r (pile 0 v r) (3*v.count+1) := by
  refine ⟨3*v.count+1,le_rfl,?_⟩
  simpa [letters_pile,setTape,List.map_map,Function.comp_def] using
    literal_run env (v.spell.map ltr) (letters r)

/-- Every input, including one outside the finite table, preserves all parked data. -/
theorem run (t : List (Tree × Tree)) (x : Tree) (env : Env) (r : Deck) :
    Fits env (command t) (pile 0 x r) (pile 0 (result t x) r) (cost t) := by
  induction t with
  | nil => exact Fits.pass _
  | cons v t ih =>
    rcases v with ⟨u,v⟩
    let choose (b : Bool) : Cmd := bif b then (Code.discard 0).join (literal (v.spell.map ltr))
      else command t
    change Fits env ((testWord (u.spell.map ltr)).join (splitRoot 1 choose .pass))
      (pile 0 x r) (pile 0 (if u=x then v else result t x) r)
      (50*(u.count+v.count+1)+cost t)
    have cmp := compare env u x r
    by_cases e : u=x
    · subst u
      have ok := (fits_discard 0 x env r).join (write env v r)
      have branch := fits_bit (i := 1) (c := choose) (d := .pass) (b := true)
        (show Fits env (choose true) _ _ _ from ok)
      simp only [decide_true] at cmp
      simp only [ite_true, if_true,eq_self] at *
      exact (cmp.join branch).mono (by omega)
    · have branch := fits_bit (i := 1) (c := choose) (d := .pass) (b := false)
        (show Fits env (choose false) _ _ _ from ih)
      simp only [decide_eq_false e] at cmp
      rw [ite_eq_right e]
      exact (cmp.join branch).mono (by omega)

/-- The contract for any key occurring in the table, using the same selection
convention as the single-register lookup. -/
theorem run_lookup (t : List (Tree × Tree)) (x y : Tree) (hmem : (x,y) ∈ t)
    (hread : RegisterLookup.read t x = y) (env : Env) (r : Deck) :
    Fits env (command t) (pile 0 x r) (pile 0 y r) (cost t) := by
  have agrees : ∀ t : List (Tree × Tree), (x,y) ∈ t → result t x = RegisterLookup.read t x := by
    intro t
    induction t with
    | nil => simp
    | cons uv t ih =>
      rcases uv with ⟨u,v⟩
      intro h
      by_cases e : u=x
      · simp [e,result,RegisterLookup.read]
      · have tail : (x,y) ∈ t := (List.mem_cons.mp h).resolve_left (fun he => e (congrArg Prod.fst he).symm)
        simp [e,result,RegisterLookup.read,ih tail]
  simpa only [agrees t hmem,hread] using run t x env r

end RegisterTable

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
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagCodedArithmetic
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arithmetic on the column and parity registers of a scale pass

A physical column holds one bit per slot. Two consecutive columns select a
base-four address in the mask table. Each bit in the selected mask toggles
the corresponding parity register. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagCoded

open KernelSelectorAlign (Column get ofFn)
open KernelComputableAddress

theorem digit_columnRank (a : ℕ) (c : Column a) (i : Fin (a+1)) :
    digit 2 (columnRank a c) i.val = (get a c i).toNat := by
  let bits (j : Fin (a+1)) : ZMod 2 := finTwoEquiv.symm (get a c j)
  change digit 2 (packSig (a+1) bits).val i.val = _
  rw [digit_packSig]
  change (finTwoEquiv.symm (get a c i)).val = _
  cases get a c i <;> rfl

theorem pairedRank_rank {a : ℕ} (u x : Column a) :
    pairedRank a (columnRank a u) (columnRank a x) =
      (packColumn (a+1) (KernelScaleStream.paired u x)).val := by
  apply assemble_eq (fun i => packSig 2 (KernelScaleStream.paired u x i))
  intro i
  rw [digit_columnRank, digit_columnRank]
  let lo := get a u i
  let hi := get a x i
  change lo.toNat + 2 * hi.toNat = (packSig 2
    (fun j => if j = 0 then (lo.toNat : ZMod 2) else (hi.toNat : ZMod 2))).val
  cases lo <;> cases hi <;> decide

theorem updateParity_pack {a q : ℕ} (masks : List ℕ) (u x : Column a)
    (s : Fin q → ZMod 2) :
    updateParity q (masks.getD (pairedRank a (columnRank a u) (columnRank a x)) 0)
        (packSig q s).val =
      (packSig q (s + KernelComputableSelector.test (a+1) q masks (KernelScaleStream.paired u x))).val := by
  rw [pairedRank_rank]
  apply assemble_eq (s + KernelComputableSelector.test (a+1) q masks (KernelScaleStream.paired u x))
  intro j
  rw [digit_packSig, Pi.add_apply]
  change _ = ZMod.val (s j + KernelComputableSelector.test (a+1) q masks (KernelScaleStream.paired u x) j)
  rw [ZMod.val_add]
  simp only [KernelComputableSelector.test, ZMod.val_natCast, digit, Nat.mod_mod]

variable {X : Type*} [Primcodable X]

theorem primrec_pairedRank {a u x : X → ℕ} (ha : Primrec a) (hu : Primrec u) (hx : Primrec x) :
    Primrec fun t => pairedRank (a t) (u t) (x t) :=
  primrec_assemble (Primrec.const 4) (Primrec.succ.comp ha)
    (Primrec.nat_add.comp (primrec_digit (Primrec.const 2) (hu.comp Primrec.fst) Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.const 2)
        (primrec_digit (Primrec.const 2) (hx.comp Primrec.fst) Primrec.snd))).to₂

theorem primrec_updateParity {q m acc : X → ℕ} (hq : Primrec q) (hm : Primrec m)
    (ha : Primrec acc) : Primrec fun t => updateParity (q t) (m t) (acc t) :=
  primrec_assemble (Primrec.const 2) hq
    (Primrec.nat_mod.comp (Primrec.nat_add.comp
      (primrec_digit (Primrec.const 2) (ha.comp Primrec.fst) Primrec.snd)
      (primrec_digit (Primrec.const 2) (hm.comp Primrec.fst) Primrec.snd)) (Primrec.const 2)).to₂

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagCoded
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The numeric finite transition table for the scale selector -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open _root_.OAI.Computability.NearSquareRoot.KernelScaleStream (tick)

namespace RegisterTagCoded
open IntegerMultiplication Code KernelComputableAddress
open KernelSelectorAlign (Column)

theorem stateRank_lt (p : P) (s : state p) : stateRank p s < stateCount p := by
  have acc : result p s < modulus p := (packSig p.2.1 s.2).isLt
  have ph : phase p s < 2^(p.1+1)+1 := by
    rcases s with ⟨_ | u,v⟩
    · simp [phase]
    · simpa [phase] using columnRank_lt p.1 u
  calc
    stateRank p s < modulus p + phase p s * modulus p := Nat.add_lt_add_right acc _
    _ = (phase p s+1)*modulus p := by ring
    _ ≤ stateCount p := Nat.mul_le_mul_right _ ph

theorem stateRank_mod (p : P) (s : state p) : stateRank p s % modulus p = result p s := by
  simp [stateRank,Nat.mod_eq_of_lt (show result p s < modulus p from (packSig _ s.2).isLt)]

theorem stateRank_div (p : P) (s : state p) : stateRank p s / modulus p = phase p s := by
  have positive : 0 < modulus p := by unfold modulus; positivity
  simp [stateRank,Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt
    (show result p s < modulus p from (packSig _ s.2).isLt)]

theorem tickRank_step (p : P) (s : state p) (x : Column p.1) :
    tickRank p (columnRank p.1 x) (stateRank p s) = stateRank p (step p s x) := by
  rw [tickRank,stateRank_mod,stateRank_div]
  rcases s with ⟨_ | u,v⟩
  · rfl
  · simp only [phase,Option.elim_some,Nat.add_one_ne_zero,ite_false, if_false,Nat.add_sub_cancel]
    unfold result
    rw [updateParity_pack p.2.2 u x v]
    change _ = _ + 0*modulus p
    simp
    rfl

theorem seed_rank (p : P) : stateRank p (seed p) = 0 := by
  change (finFunctionFinEquiv (fun _ : Fin p.2.1 => (0 : Fin 2))).val + 0*modulus p = 0
  simp

theorem seed_tree (p : P) : stateTree p (seed p) = send (tally 0) := by simp [stateTree,seed_rank]

private theorem tally_injective : Function.Injective (fun n => send (tally n)) := by
  intro x y hi
  have eq := congrArg Tree.count hi
  change size (tally x) = size (tally y) at eq
  simpa [size_tally] using eq

private theorem key_injective (p : P) : Function.Injective (keyTree p) := by
  rintro ⟨v,n⟩ ⟨w,m⟩ h
  obtain ⟨one,two⟩ := Tree.fork.inj h
  exact Prod.ext (FiniteState.identify one) (tally_injective two)

private theorem lookup_key {X : Type} (key : X → Tree) (hkey : Function.Injective key)
    (out : X → Tree) (l : List X) (u : X) (hu : u ∈ l) :
    RegisterLookup.read (l.map fun v => (key v,out v)) (key u) = out u := by
  induction l with
  | nil => cases hu
  | cons v l ih =>
    by_cases e : v=u
    · simp [RegisterLookup.read,e]
    · simp [RegisterLookup.read,hkey.ne e,ih ((List.mem_cons.mp hu).resolve_left (Ne.symm e))]

theorem run_step (p : P) (s : state p) (x : Column p.1) (env : Env) (r : Deck) :
    Fits env (RegisterTable.command (table p)) (pile 0 ((send x).fork (stateTree p s)) r)
      (pile 0 (stateTree p (step p s x)) r) (RegisterTable.cost (table p)) := by
  let u := (x,stateRank p s)
  have hu : u ∈ keys p := List.mem_flatMap.mpr ⟨⟨_,columnRank_lt p.1 x⟩,List.mem_finRange _,
    List.mem_map.mpr ⟨_,List.mem_range.mpr (stateRank_lt p s),by simp [u]⟩⟩
  have tr := RegisterTable.run_lookup (table p) (keyTree p u) (nextTree p u)
    (List.mem_map.mpr ⟨u,hu,rfl⟩) (lookup_key (keyTree p) (key_injective p) (nextTree p) (keys p) u hu)
    env r
  simpa only [keyTree,nextTree,u,stateTree,tickRank_step] using tr

theorem run_finish (p : P) (s : state p) (env : Env) (r : Deck) :
    Fits env (RegisterTable.command (finishTable p)) (pile 0 (stateTree p s) r)
      (pile 0 (send (tally (result p s))) r) (RegisterTable.cost (finishTable p)) := by
  let n := stateRank p s
  have hn : n ∈ List.range (stateCount p) := List.mem_range.mpr (stateRank_lt p s)
  have h := RegisterTable.run_lookup (finishTable p) (send (tally n)) (send (tally (n%modulus p)))
    (List.mem_map.mpr ⟨n,hn,rfl⟩)
    (lookup_key _ tally_injective (fun k => send (tally (k%modulus p))) _ n hn) env r
  simpa only [n,stateTree,stateRank_mod] using h

theorem within_step {R : ℕ} (hR : 2 ≤ R) (p : P) :
    CommonRegisters.Within R (RegisterTable.command (table p)) := RegisterTable.within hR _
theorem within_finish {R : ℕ} (hR : 2 ≤ R) (p : P) :
    CommonRegisters.Within R (RegisterTable.command (finishTable p)) := RegisterTable.within hR _

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagCodedSpell
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal spellings of the scale-pass registers

A nested column places a fork marker before each bit except its final bit.
The parity register and the saved column rank use unary rulers. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagCoded

open IntegerMultiplication.Code
open GeneratorSyntax (ltr)
open KernelSelectorAlign (Column get)
open KernelComputableAddress

private theorem fromDigits_succ (a : ℕ) (d : ℕ → ℕ) :
    fromDigits (a+1) d = 2 :: d 0 :: fromDigits a (fun i => d (i+1)) := by
  simp [fromDigits,List.range_succ_eq_map,List.flatMap_map]

private theorem fromDigits_spell (a : ℕ) (x : Column a) (d : ℕ → ℕ)
    (h : ∀ i : Fin (a+1), d i.val = (get a x i).toNat) :
    fromDigits a d = (send x).spell.map ltr := by
  induction a generalizing d with
  | zero =>
    change [d 0] = _
    rw [show d 0 = x.toNat from h 0]
    cases x <;> rfl
  | succ a ih =>
    obtain ⟨b,x⟩ := x
    rw [fromDigits_succ, show d 0 = b.toNat from h 0, ih x (fun i => d (i+1)) (fun i => h i.succ)]
    cases b <;> rfl

theorem columnWord_rank (a : ℕ) (x : Column a) :
    columnWord a (columnRank a x) = (send x).spell.map ltr :=
  fromDigits_spell a x _ (digit_columnRank a x)

theorem tallyWord_eq (n : ℕ) : tallyWord n = (send (tally n)).spell.map ltr := rfl

theorem primrec_tallyWord : Primrec tallyWord := InterchangeROMTable.primrec_spelling_numeral

variable {X : Type*} [Primcodable X]

theorem primrec_columnWord {a k : X → ℕ} (ha : Primrec a) (hk : Primrec k) :
    Primrec fun x => columnWord (a x) (k x) := by
  apply Primrec.list_append.comp
  · apply Primrec.list_flatMap (Primrec.list_range.comp ha)
    exact (Primrec.list_cons.comp (Primrec.const 2) <| Primrec.list_cons.comp
      (primrec_digit (Primrec.const 2) (hk.comp Primrec.fst) Primrec.snd) (Primrec.const [])).to₂
  · exact Primrec.list_cons.comp (primrec_digit (Primrec.const 2) hk ha) (Primrec.const [])

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagCodedEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting literal parity-register transition and finalization tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagCoded
open IntegerMultiplication Code KernelComputableAddress
open GeneratorSyntax (ltr Effective)

variable {X : Type*} [Primcodable X]

private theorem primrec_modulus {p : X → P} (hp : Primrec p) : Primrec fun x => modulus (p x) :=
  primrec_pow (Primrec.const 2) (Primrec.fst.comp (Primrec.snd.comp hp))

private theorem primrec_columns {p : X → P} (hp : Primrec p) : Primrec fun x => 2^((p x).1+1) :=
  primrec_pow (Primrec.const 2) (Primrec.succ.comp (Primrec.fst.comp hp))

private theorem primrec_count {p : X → P} (hp : Primrec p) : Primrec fun x => stateCount (p x) :=
  Primrec.nat_mul.comp (Primrec.succ.comp (primrec_columns hp)) (primrec_modulus hp)

theorem primrec_tickRank {p : X → P} {c n : X → ℕ} (hp : Primrec p) (hc : Primrec c) (hn : Primrec n) :
    Primrec fun x => tickRank (p x) (c x) (n x) := by
  have m := primrec_modulus hp
  have ph := Primrec.nat_div.comp hn m
  have acc := Primrec.nat_mod.comp hn m
  exact Primrec.ite (Primrec.eq.comp ph (Primrec.const 0))
    (Primrec.nat_add.comp acc (Primrec.nat_mul.comp (Primrec.succ.comp hc) m))
    (primrec_updateParity (Primrec.fst.comp (Primrec.snd.comp hp))
      ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp hp))
        (primrec_pairedRank (Primrec.fst.comp hp) (Primrec.nat_sub.comp ph (Primrec.const 1)) hc)) acc)

theorem primrec_entryWords {p : X → P} {c n : X → ℕ} (hp : Primrec p) (hc : Primrec c) (hn : Primrec n) :
    Primrec fun x => entryWords (p x) (c x) (n x) :=
  (Primrec.list_cons.comp (Primrec.const 2)
    (Primrec.list_append.comp (primrec_columnWord (Primrec.fst.comp hp) hc) (primrec_tallyWord.comp hn))).pair
    (primrec_tallyWord.comp (primrec_tickRank hp hc hn))

theorem primrec_words : Primrec words := by
  apply Primrec.list_flatMap (Primrec.list_range.comp (primrec_columns Primrec.id))
  change Primrec fun v : P × ℕ => (List.range (stateCount v.1)).map (entryWords v.1 v.2)
  apply Primrec.list_map (Primrec.list_range.comp (primrec_count Primrec.fst))
  exact (primrec_entryWords (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

theorem words_eq (p : P) : words p = RegisterTable.encode (table p) := by
  have idx : (List.finRange (2^(p.1+1))).map Fin.val = List.range (2^(p.1+1)) := by
    apply List.ext_getElem <;> simp
  unfold words
  rw [← idx,List.flatMap_map]
  simp only [RegisterTable.encode,table,keys,List.map_map,List.map_flatMap]
  apply List.flatMap_congr
  intro k _
  apply List.map_congr_left
  intro n _
  have col := columnWord_rank p.1 (columnUnrank p.1 k)
  rw [columnRank_unrank] at col
  change (2 :: (columnWord p.1 k.val ++ tallyWord n),tallyWord (tickRank p k.val n)) =
    (((send (columnUnrank p.1 k)).fork (send (tally n))).spell.map ltr,
      (send (tally (tickRank p (columnRank p.1 (columnUnrank p.1 k)) n))).spell.map ltr)
  rw [columnRank_unrank,col,tallyWord_eq,tallyWord_eq]
  simp only [Tree.spell,List.map_cons,List.map_append]
  rfl

theorem effective_step : Effective ltr (fun p => RegisterTable.command (table p)) :=
  RegisterTable.effective (primrec_words.to_comp.of_eq words_eq)

theorem primrec_finalWords : Primrec finalWords := by
  apply Primrec.list_map (Primrec.list_range.comp (primrec_count Primrec.id))
  exact ((primrec_tallyWord.comp Primrec.snd).pair
    (primrec_tallyWord.comp (Primrec.nat_mod.comp Primrec.snd (primrec_modulus Primrec.fst)))).to₂

theorem finalWords_eq (p : P) : finalWords p = RegisterTable.encode (finishTable p) := by
  simp [finalWords,RegisterTable.encode,finishTable,List.map_map,Function.comp_def,tallyWord_eq]

theorem effective_finish : Effective ltr (fun p => RegisterTable.command (finishTable p)) :=
  RegisterTable.effective (primrec_finalWords.to_comp.of_eq finalWords_eq)

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the fold over an arity-dependent alphabet and state set -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagFold
open IntegerMultiplication Code CommonRegisters GeneratorSyntax RegisterWitness EffectiveTask

/-- Compile an input-dependent finite-state scan on aligned address columns. The
machine receives only the encoded column list. The table seed is the empty tally. -/
theorem aligned {P : Type} [Primcodable P] (a : P → ℕ) (S : P → Type)
    (state : ∀ p, S p → Tree) (init : ∀ p, S p) (next : ∀ p, S p → KernelSelectorAlign.Column (a p) → S p)
    (out : ∀ p, S p → Tree) (zero : ∀ p, state p (init p) = .atom false) :
    ∀ᶠ R : ℕ in Filter.atTop,
      Family R (fun p (_ : KernelSelectorAlign.Column (a p) × S p) => 0)
        (fun p u => (send u.1).fork (state p u.2)) (fun p u => state p (next p u.2 u.1)) →
      Family R (fun p (_ : S p) => 0) state out →
      Family R (fun p (l : List (KernelSelectorAlign.Column (a p))) => l.length)
        (fun _ l => send l) (fun p l => out p (l.foldl (next p) (init p))) := by
  filter_upwards [Filter.eventually_ge_atTop 3,RegisterSelect.within_eventually seed] with R hR hs
  rintro ⟨tick,eff,ht⟩ ⟨fin,effFin,hf⟩
  refine ⟨fun p => (seed.join (command (tick p))).join (fin p),
    ((effective_const ltr seed).join (effective eff)).join effFin,fun p => ?_⟩
  obtain ⟨w,step⟩ := ht p
  obtain ⟨wf,finish⟩ := hf p
  refine ⟨⟨⟨hs,within hR _ w⟩,wf⟩,?_⟩
  let A := KernelSelectorAlign.Column (a p)
  let prep (l : List A) : List A × S p := (l,init p)
  have start := (seed_run.on (send (X := List A))).conform (fun _ => rfl) (fun _ => rfl)
    (fun l => by change (send l).fork (.atom false) = (Task.forest send l).fork (state p (init p))
                 rw [Task.forest_send,zero])
  have scan := (run send (state p) (next p) (tick p) step).on prep
  have tail := finish.on (fun l : List A => l.foldl (next p) (init p))
  apply ((start.comp scan).comp tail).bound (4*a p+8)
  intro l
  change (send l).count+(Task.forest send l).count+0+1 ≤ _
  rw [Task.forest_send]
  change size l + size l + 0 + 1 ≤ _
  rw [KernelSelectorAlign.columns_size]
  ring_nf
  omega

end RegisterTagFold

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling the generated parity-table command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagProgram
open IntegerMultiplication Code GeneratorSyntax EffectiveTask Filter RegisterTagCoded

theorem fromTables (tick : Effective ltr (fun p => RegisterTable.command (table p)))
    (finish : Effective ltr (fun p => RegisterTable.command (finishTable p))) :
    ∀ᶠ R : ℕ in atTop, TableFamily R := by
  have scan := RegisterTagFold.aligned Prod.fst state stateTree seed step
    (fun p s => send (tally (result p s))) seed_tree
  filter_upwards [eventually_ge_atTop 2,scan,EffectiveColumns.tabulateColumnLookup] with R hR hs ht
  apply ht Prod.fst Computable.fst value
  apply hs
  · refine ⟨_,tick,fun p => ⟨within_step hR p,RegisterTable.cost (table p),fun u env r => ?_⟩⟩
    simpa only [Nat.zero_add,Nat.mul_one] using run_step p u.2 u.1 env r
  · refine ⟨_,finish,fun p => ⟨within_finish hR p,RegisterTable.cost (finishTable p),fun s env r => ?_⟩⟩
    simpa only [Nat.zero_add,Nat.mul_one] using run_finish p s env r

/-- One computable family emits the whole parity-tag table procedure, with one
absolute register cutoff across every mask vector, test count and arity. -/
theorem generate : ∀ᶠ R : ℕ in atTop, TableFamily R :=
  fromTables effective_step effective_finish

end RegisterTagProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.readRaw_encode _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.KernelScaleLayout.joinColumns_single _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.leaf_zeroOpcode _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generated scale commands in recursive routed packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveScale
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshContext
open CommonRegisters GeneratorSyntax KernelEffectiveFamily Filter KernelPass KernelPass.ComputableSyntax

private theorem prepare_easy : Code.Easy prepare := by unfold prepare; fun_prop

private theorem TimedAt.runs {X U : Type} {m : Meter U} {u : X → U}
    {p q : X → Tree} {cmd : Cmd} (h : TimedAt cmd (m.arena ∘ u) p q)
    (start : ∀ x, (p x).count ≤ 4*(m.arena (u x)+1)) :
    PhysicalWalsh.Runs cmd m 0 u p q := by
  obtain ⟨C,run⟩ := h
  refine ⟨C+4,fun x env t s _ parked base cap => ?_⟩
  have size := start x
  have time : C*(m.arena (u x)+1) ≤ (C+4)*(m.scan (u x)+1) :=
    Nat.mul_le_mul (by omega) (Nat.succ_le_succ (m.arena_le _))
  apply (BoundedFits.of_fits (run x env parked)
    (cap := base+((C+4)*(m.arena (u x)+1)+s)) (depth := (C+4)*(m.arena (u x)+1)+s)
     ?_ (by dsimp only [Function.comp_apply]; rw [Nat.add_mul]; omega)).mono (by dsimp only [Function.comp_apply]; omega) le_rfl le_rfl
  intro j
  have hj := cap.pile 0 (p x) j
  dsimp only [Function.comp_apply]
  rw [Nat.add_mul]
  omega

private theorem wrap {p : Params} {cmd before : Cmd}
    (h : CoreRuns p cmd) (pre : KernelEffectiveFamily.Runs before prepare) :
    RouteRuns p (before.join (rightCmd cmd)) := by
  intro U F X D inst L w desc m fit xor child xr cr u htag
  rw [Packed.leaf,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left htag]
  intro x room
  let li := PhysicalWalshGrid.reindex L u
  let wi := w ∘ u
  let inp (t : X) := x t 0
  let pred := test (tagParams p)
  let tbl := @KernelComputableSelector.table (arg p.2 0) p.2.2.2
  let out (t : X) := PhysicalWalshGrid.scale L w pred tbl (u t) (inp t)
  let hdr (t : X) := (PhysicalWalshGrid.header L w (u t),desc (u t))
  let raw (t : X) : Routed := (((send (hdr t).1.1,send (hdr t).1.2), send (hdr t).2),send (KernelScaleBank.bank li inp t))
  have body := h li wi inp out (fun t z hz => KernelScaleRecord.applyCoeff_mark _ _ (room t z hz))
  let query (t : X) := send (packet (routeLayout L w desc) (u t) (x t))
  let reply (t : X) := send (packet (routeLayout L w desc) (u t) (fun _ : Fin 1 => out t))
  have hx (t : X) : (packet (routeLayout L w desc) (u t) (x t)).2 = KernelScaleBank.bank li inp t := by
    simp [packet,KernelScaleBank.bank,li,inp,PhysicalWalshContext.routeLayout,PhysicalWalshGrid.layout,
      PhysicalWalshGrid.reindex,List.ofFn_succ]
  have hy (t : X) : (packet (routeLayout L w desc) (u t) (fun _ : Fin 1 => out t)).2 =
      KernelScaleBank.bank li out t := by
    simp [packet,KernelScaleBank.bank,li,PhysicalWalshContext.routeLayout,PhysicalWalshGrid.layout,
      PhysicalWalshGrid.reindex,List.ofFn_succ]
  have hq (t : X) : send (raw t) = query t := by
    change (send (hdr t)).fork (send (KernelScaleBank.bank li inp t)) =
      (send (hdr t)).fork (send (packet (routeLayout L w desc) (u t) (x t)).2)
    rw [hx]
  have ha (t : X) : (send (hdr t)).fork (send (KernelScaleBank.bank li out t)) = reply t := by
    change _ = (send (hdr t)).fork (send (packet (routeLayout L w desc) (u t) (fun _ : Fin 1 => out t)).2)
    rw [hy]
  have A : TimedAt before (fun t => (query t).count) query (fun t => send (prepare (raw t))) := by
    obtain ⟨C,e⟩ := pre
    refine ⟨C,fun t env => ?_⟩
    simpa only [size,hq] using e (raw t) env
  have B := body.right (fun t => send (hdr t))
  have full : TimedAt (before.join (rightCmd cmd)) (m.arena ∘ u) query reply := by
    have ab := A.join B
    have fitH := fitsLayout L w desc fit
    have ab' : TimedAt (before.join (rightCmd cmd))
        (fun i => (query i).count + ((send (hdr i)).count + KernelScaleBank.volume li wi i)) query reply := by
      obtain ⟨C,e⟩ := ab
      exact ⟨C,fun t env => by simpa only [ha] using e t env⟩
    apply ab'.bound 6
    intro t
    have v := fitH.packet (u t) (x t)
    have hh := fitH.header (u t)
    have hb : KernelScaleBank.volume li wi t ≤ m.arena (u t) := by
      apply le_trans _ (fit _)
      apply le_trans (b := PhysicalWalshGrid.budget L w (u t))
      · exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      · unfold routeArena
        omega
    change (query t).count ≤ 4*(m.arena (u t)+1) at v
    change (send (hdr t)).count ≤ m.arena (u t) at hh
    dsimp only [Function.comp_apply]
    omega
  exact full.runs (fun t => (fitsLayout L w desc fit).packet (u t) (x t))

/-- Uniform source for every decoded scale leaf. -/
theorem route_family (tagsRun : ∀ᶠ R in atTop, ∃ c : Tags → Cmd, Effective ltr c ∧
    ∀ p, Within R (c p) ∧ TagRuns p (c p)) :
    ∀ᶠ R in atTop, ∃ c : Params → Cmd, Effective ltr c ∧ ∀ p, Within R (c p) ∧ RouteRuns p (c p) := by
  filter_upwards [eventually_ge_atTop 3, RegisterSelect.easy_eventually prepare_easy, core_family tagsRun]
    with R hR hp hc
  obtain ⟨cmd,hGen,run⟩ := hc
  obtain ⟨pre,hPre,C,e⟩ := hp
  exact ⟨fun p => pre.join (rightCmd (cmd p)),(effective_const ltr pre).join (effective_right hGen),
    fun p => ⟨⟨hPre,within_right hR (run p).1⟩,wrap (run p).2 ⟨C,e⟩⟩⟩

/-- The complete scale emitter is computable jointly in the arity and opcode,
uses an absolute register cutoff, and implements the reached physical leaf. -/
theorem compile_q684_oai : ∀ᶠ R in atTop, ∃ c : Params → Cmd, Effective ltr c ∧
    ∀ p, Within R (c p) ∧ RouteRuns p (c p) :=
  route_family RegisterTagProgram.generate

end EffectiveScale

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.EffectiveScale.compile_q684_oai := @OAI.Computability.NearSquareRoot.EffectiveScale.compile_q684_oai
