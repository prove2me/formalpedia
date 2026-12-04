-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.PhysicalWalshCompileSwapUpper.compileSquare_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:03:27.184851+00:00
-- url     : https://prove2.me/submissions/c532b059-2caf-466e-b279-1ee9bb885881

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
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
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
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
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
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
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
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
import Mathlib.Order.Interval.Finset.Fin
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
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_b6.hex_78.Def_OAIQ684N028

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBoundedBeadCore
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charging the joint radix command to a bead regime

The time allowance includes the width-dependent price. The peak space
allowance contains just the row count and the padded record length.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangePayload
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
variable {I : Type} {r : Regime I}

theorem ceil_charge {a m : ℝ} {C : ℕ} (h : a ≤ C*m) :
    ⌈a⌉₊+1 ≤ (C+1)*(⌈m⌉₊+1) := by
  have z : ⌈a⌉₊ ≤ C*⌈m⌉₊ := Nat.ceil_le.mpr (by
    rw [Nat.cast_mul]
    exact h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil m) (Nat.cast_nonneg C)))
  rw [Nat.add_mul,Nat.mul_add]
  omega

end InterchangePayload

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterConstructors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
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

end Easy

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOpen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling stream operations in the scope of a recursive Walsh call

The local scan constant can depend on the fixed instruction template. Each
execution of the recursive command is charged its supplied time exactly once.
The child arena has coefficient one even when several children are executed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space

variable {U X Y : Type*} {m : Meter U} {n n' : ℕ} {u : X → U} {q r v : X → Tree}

namespace ClosedRuns

variable {c : Cmd} {time space : X → ℕ}

theorem mono {time' space' : X → ℕ} (h : ClosedRuns c time space q r)
    (ht : ∀ x, time x ≤ time' x) (hs : ∀ x, space x ≤ space' x) : ClosedRuns c time' space' q r := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun x env p b hb => ?_⟩
  have t := Nat.mul_le_mul_left C (Nat.succ_le_succ (ht x))
  have s := Nat.mul_le_mul_left C (Nat.succ_le_succ (hs x))
  exact (h x env p b hb).mono t (Nat.add_le_add_left s b) s

end ClosedRuns

namespace Runs

theorem closed {c : Cmd} (h : ClosedRuns c (m.scan ∘ u) (m.arena ∘ u) q r) : Runs c m 0 u q r := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun x env t s _ p b hp => ?_⟩
  exact (h x env p b hp).mono (by simp) (by dsimp only [Function.comp_apply]; omega)
    (by dsimp only [Function.comp_apply]; omega)

end Runs

namespace Runs

theorem seq {c d : Cmd} (h : Runs c m n u q r) (g : Runs d m n' u r v) :
    Runs (c.join d) m (n+n') u q v := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,g⟩ := g
  refine ⟨C+D+2,fun x env t s ok p b hp => ?_⟩
  have h₁ := h x env t s ok p b hp
  have h₂ := g x env t s ok p b hp
  let peak := (C+D+2)*(m.arena (u x)+1)+s
  have ec : C*(m.arena (u x)+1)+s+1 ≤ peak := by dsimp only [peak]; simp only [Nat.add_mul]; omega
  have ed : D*(m.arena (u x)+1)+s ≤ peak := by dsimp only [peak]; simp only [Nat.add_mul]; omega
  exact ((h₁.mono le_rfl (Nat.add_le_add_left (by omega : _ ≤ peak) b) le_rfl).join
    (h₂.mono le_rfl (Nat.add_le_add_left ed b) ed) ec).mono
    (by simp only [Nat.add_mul]; omega) le_rfl le_rfl

/-- The left input field is at the stack head. A sibling bank remains parked
beneath it throughout a child invocation, costing only its resident volume. -/
theorem left {c : Cmd} (h : Runs c m n u q r) (spect : X → Tree) (D : ℕ)
    (hs : ∀ x, (spect x).count ≤ D*(m.arena (u x)+1)) :
    Runs (splitRoot 0 (fun _ => .pass) (c.join (pack 0))) m n u
      (fun x => .fork (q x) (spect x)) (fun x => .fork (r x) (spect x)) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C+D+8, fun x env t s ok p b hp => ?_⟩
  let cap := b + ((C+D+8)*(m.arena (u x)+1)+s)
  let dep := (C+D+8)*(m.arena (u x)+1)+s
  have sub := h x env t s ok (pile 0 (spect x) p) _ (hp.pile 0 _)
  have room : b+(spect x).count+(C*(m.arena (u x)+1)+s)+1 ≤ cap := by
    dsimp [cap]; simp only [Nat.add_mul]; have := hs x; omega
  have ret : C*(m.arena (u x)+1)+s+1 ≤ dep := by dsimp [dep]; simp only [Nat.add_mul]; omega
  have first := sub.mono le_rfl (by omega : _ ≤ cap) le_rfl
  obtain ⟨_,_,run⟩ := sub
  have fin := (show DeckCap _ (pile 0 (r x) (pile 0 (spect x) p)) from run.finish).coverFork.mono room
  have ini := (show DeckCap _ (pile 0 (q x) (pile 0 (spect x) p)) from run.start).coverFork.mono room
  have full := BoundedFits.pair (c := fun _ => .pass)
    (first.join (BoundedFits.pack _ _ _ _ env (depth := dep) fin) ret) ini (by omega)
  exact full.mono (by simp only [Nat.add_mul]; omega) le_rfl le_rfl

end Runs

end PhysicalWalsh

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
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshAgendaOps
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framing specified commands for a Walsh agenda -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.AgendaOps

open IntegerMultiplication Code Space EffectiveBoundedTask

variable {I : Type} {c d : Cmd} {t s t' s' : I → ℕ} {u v w : I → Tree}

theorem easy {X Y : Type} [Codec X] [Codec Y] {f : X→Y} (h : Easy f) (x : I → X) :
    EffectiveBoundedTask.Runs h.choose (fun i => size (x i)) (fun i => size (x i)+size (x i))
      (fun i => send (x i)) (fun i => send (f (x i))) := by
  apply EffectiveBoundedTask.Runs.of_time
  obtain ⟨C,hc⟩ := h.choose_spec
  exact ⟨C,fun i => hc (x i)⟩

end PhysicalWalsh.AgendaOps

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective geometry of a recursive Walsh piece

A compact descriptor stores the level, active bit count, and word width in
unary, and both spectator lengths in binary. From this descriptor one fixed
tape program computes the new descriptor for a given child slot. Unary layout
rulers used by a bank pass can be expanded separately at their encoded size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Header

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh

theorem scale_exact (A : ℕ) (s : Shape) :
    scale A s = 2*(s.level + grow A s.level + (s.w+1) + Nat.clog 2 (s.pref+1) + Nat.clog 2 (s.suff+1))+9 := by
  simp only [scale, wire, size_prod, size_tally, binary, Bits.size_word,tally_length, Bits.phrase_length] <;> ring

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapOrdinal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinals of the two wings in a rectangular interchange

The physical stock places its two active words on opposite sides of a fixed
gap. Each other coordinate may itself have an arbitrary mixed-radix layout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SwapOrdinal

open IntegerMultiplication Strip Strip.Dims Loom Adic Controlled Code InterchangePayload

private theorem div_digit {m x y : ℕ} (h : y < m) : (x*m+y)/m = x := by
  rw [Nat.mul_comm x m,Nat.mul_add_div (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h,Nat.add_zero]

private theorem mod_digit {m x y : ℕ} (h : y < m) : (x*m+y)%m = y := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h]

theorem source_rank {H G B p u g v b : ℕ} (hu : u<H) (hg : g<G) (hv : v<H) (hb : b<B) :
    source H G B (rank H G B p u g v b) = rank H G B p v g u b := by
  simp only [source,rank,div_digit hb, mod_digit hb, div_digit hv, mod_digit hv,
    div_digit hg, mod_digit hg, div_digit hu, mod_digit hu]

/-- A rectangular swap preserves each prefix, hence every initial segment
consisting of complete prefix groups. -/
theorem source_lt_iff (H G B p n : ℕ) (hH : 0 < H) (hG : 0 < G) (hB : 0 < B) :
    source H G B n < p*H*G*H*B ↔ n < p*H*G*H*B := by
  have head_eq : source H G B n / B / H / G / H = n/B/H/G/H := by
    simp only [source,rank,div_digit (Nat.mod_lt _ hB),div_digit (Nat.mod_lt _ hH),
      div_digit (Nat.mod_lt _ hG)]
  rw [← Nat.div_lt_iff_lt_mul hB,← Nat.div_lt_iff_lt_mul hH,
      ← Nat.div_lt_iff_lt_mul hG,← Nat.div_lt_iff_lt_mul hH,head_eq,
      Nat.div_lt_iff_lt_mul hH,Nat.div_lt_iff_lt_mul hG,
      Nat.div_lt_iff_lt_mul hH,Nat.div_lt_iff_lt_mul hB]

/-- A zero-extended stream may be cropped at the original prefix boundary,
even if the original number of groups has no dyadic representation. -/
theorem binary_source_lt_iff (lo hi w stride p n : ℕ) (hs : 0 < stride) (apart : lo+w ≤ hi) :
    source (2^w) (2^(hi-(lo+w))) (2^lo*stride) n < p*2^(hi+w)*stride ↔
      n < p*2^(hi+w)*stride := by
  have eq : p*2^w*2^(hi-(lo+w))*2^w*(2^lo*stride) = p*2^(hi+w)*stride := by
    rw [Nat.mul_assoc p, ← pow_add, Nat.mul_assoc p, ← pow_add, ← Nat.mul_assoc,
      Nat.mul_assoc p, ← pow_add, show w+(hi-(lo+w))+w+lo=hi+w by omega]
  simpa only [eq] using source_lt_iff (2^w) (2^(hi-(lo+w))) (2^lo*stride) p n
    (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) hs)

/-- Additional high address bits within each prefix group may also be left
in place. This form uses the total active width of a Walsh node directly. -/
theorem binary_source_lt_full (lo hi w K stride groups n : ℕ) (hs : 0 < stride)
    (apart : lo+w ≤ hi) (inside : hi+w ≤ K) :
    source (2^w) (2^(hi-(lo+w))) (2^lo*stride) n < groups*2^K*stride ↔
      n < groups*2^K*stride := by
  have e : groups*2^(K-(hi+w))*2^(hi+w)*stride = groups*2^K*stride := by
    rw [Nat.mul_assoc groups, ← pow_add, Nat.sub_add_cancel inside]
  simpa only [e] using binary_source_lt_iff lo hi w stride (groups*2^(K-(hi+w))) n hs apart

/-- Exact number of rows including all spectator fields. -/
theorem stock_count (P G B : Tape) (h : ℕ) :
    (stock 2 P G B h).count = room P * 2^h * room G * 2^h * room B := by
  simp only [stock,Loom.Path,Board,Series.count_cart,space,show room (field 2 h) = 2^h from (space _).symm.trans (lineSize _ _)]
  ring

/-- The series index of a boxed coordinate is its row-major ordinal. -/
theorem index_rank {P G B : Tape} {h : ℕ} (x : SpanKey P G B (Block 2 h)) :
    ((stock 2 P G B h).index x).val =
      rank (2^h) (room G) (room B) ((layout P).index x.1).val (number x.2.1)
        ((layout G).index x.2.2.1).val (number x.2.2.2.1) ((layout B).index x.2.2.2.2).val := by
  obtain ⟨p,u,g,v,b⟩ := x
  simp only [stock,Loom.Path,Board,Wave.cart_rank,Series.count_cart,space,show room (field 2 h) = 2^h from (space _).symm.trans (lineSize _ _),
    lineIndex_number,rank]
  ring

theorem index_swapper {P G B : Tape} {h : ℕ} (x : SpanKey P G B (Block 2 h)) :
    ((stock 2 P G B h).index (swapper _ _ _ x)).val =
      source (2^h) (room G) (room B) ((stock 2 P G B h).index x).val := by
  obtain ⟨p,u,g,v,b⟩ := x
  rw [index_rank,index_rank]
  exact (source_rank (number_lt u) (by simpa only [space] using ((layout G).index g).isLt)
    (number_lt v) (by simpa only [space] using ((layout B).index b).isLt)).symm

/-- A series tabulated by physical index spells the ordinary stream of increasing ordinals. -/
theorem tab_range {A R : Type} (s : Series A) (f : ℕ → R) :
    s.tab (fun a => f (s.index a).val) = (List.range s.count).map f := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < s.count := by simpa using hi
    rw [s.get _ ⟨i,h⟩ hi]
    simp

/-- The raw interchange output is the gridded stream with the two active
coordinates exchanged at every ordinary array address. -/
theorem tab_swapped {R : Type} (P G B : Tape) (h : ℕ) (f : ℕ → R) :
    let s := stock 2 P G B h
    s.tab (fun a => f (s.index (swapper _ _ _ a)).val) =
      (List.range s.count).map (f ∘ source (2^h) (room G) (room B)) := by
  dsimp only
  simp_rw [index_swapper]
  exact tab_range (stock 2 P G B h) (f ∘ source (2^h) (room G) (room B))

end PhysicalWalshNode.SwapOrdinal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two high windows in the dyadically extended Walsh lane -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap

open IntegerMultiplication Code Strip Strip.Dims Adic Carry Staff
open ElementarySchedule (slotWidth)

variable {A W : ℕ}

private theorem pow_room (n : ℕ) : room (field 2 n) = 2^n := (space _).symm.trans (lineSize ..)

theorem geometry_count (z : Geometry) : z.grid.count = 2^(z.pre+z.wing+z.gap+z.wing) := by
  rw [Geometry.grid,SwapOrdinal.stock_count]
  simp only [pow_room,room_nil,mul_one,pow_add]

theorem width_sum (i j : Fin A) (ne : i ≠ j) (s : Shape) (c : ℕ) (hc : c ≤ slotWidth A s) :
    let z := geometry W i j s c
    z.pre+z.wing+z.gap+z.wing+trailBits i j s c =
      Nat.clog 2 (groups W s) + A*slotWidth A s := by
  have diff : i.val ≠ j.val := fun h => ne (Fin.ext h)
  have E : min i.val j.val + (max i.val j.val-min i.val j.val-1) + (A-1-max i.val j.val) + 2 = A := by
    have h1 := i.isLt
    have h2 := j.isLt
    omega
  have eq := congrArg (fun t => t*slotWidth A s) E
  simp only [Nat.add_mul, Nat.two_mul] at eq
  dsimp only [geometry,trailBits]
  omega

theorem volume_eq (i j : Fin A) (ne : i ≠ j) (s : Shape) (hs : 0 < s.level)
    (c : ℕ) (hc : c ≤ slotWidth A s) :
    (geometry W i j s c).grid.count * stride i j s c =
      2^(Nat.clog 2 (groups W s)) * inner A s := by
  have axes : A*slotWidth A s = grow A s.level := by
    unfold slotWidth grow
    rw [Nat.mul_left_comm A 2,← pow_succ',Nat.sub_add_cancel hs]
  rw [geometry_count,stride,← Nat.mul_assoc,← pow_add,width_sum i j ne s c hc,axes,pow_add,inner,Nat.mul_assoc]

theorem header_le (i j : Fin A) (ne : i ≠ j) (s : Shape) (hs : 0 < s.level) (c : ℕ) (hc : c ≤ slotWidth A s) :
    size (geometry W i j s c).header ≤ Header.scale A s := by
  have g_le : groups W s ≤ s.pref+1 := (max_le s.pref_pos (Nat.div_le_self _ _)).trans (Nat.le_succ _)
  have clog := Nat.clog_mono_right (b:=2) g_le
  have sum := width_sum (W:=W) i j ne s c hc
  have axes : A*slotWidth A s = grow A s.level := by
    unfold slotWidth grow
    rw [Nat.mul_left_comm A 2,← pow_succ',Nat.sub_add_cancel hs]
  rw [axes] at sum
  simp only [Geometry.header,size_prod,size_tally,tally_length,Header.scale_exact]
  omega

end PhysicalWalshNode.SlotSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSpec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A concrete recursive invocation on a flat stream of grid records

The semantic index carries divisibility and accumulator range proofs. The
machine sees only the compact descriptor and the list of marked complex grid
records. Its output is the recursively evaluated transform in the same order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code Space KernelPass PhysicalWalsh

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

theorem allowance_mono {A d e : ℕ} (h : d ≤ e) (s : Shape) : allowance A d s ≤ allowance A e s :=
  Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) h) _

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapRulers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the three headers of a wide Walsh slot swap

The small descriptor specifies the dimensions in binary and the bit-field
widths in unary. Only the record packing and unpacking commands require
numerically large tally rulers. Their lengths fit in the padded lane volume.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap.Rulers

open IntegerMultiplication Code Strip Carry Staff PhysicalWalsh Space

variable {A : ℕ} (D W : ℕ) (i j : Fin A)

private theorem payload_bound (ne : i ≠ j) (s : Shape) (pos : 0 < s.level) (d : ℕ) :
    (layout D W i j s).grid.count * tail D i j s*(2*(s.w+1)) ≤ 4*allowance A d s := by
  have total : (layout D W i j s).grid.count * tail D i j s = SwapPrefix.paddedSize A W s :=
    volume_eq i j ne s pos _ (min_le_left ..)
  have h := (SwapPrefix.paddedSize_le A W s).trans
    (Nat.mul_le_mul_left 2 (SwapPrefix.length_le_count A W s))
  have lower : count A s * (s.w+1) ≤ allowance A d s :=
    (Nat.mul_le_mul (Nat.le_succ _) (by omega : s.w+1 ≤ grow A s.level+s.w+1)).trans (Nat.le_add_right ..)
  rw [total]
  have expanded := Nat.mul_le_mul_right (2*(s.w+1)) h
  calc
    _ ≤ _ := expanded
    _ = 4*(count A s * (s.w+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 lower

private theorem header_sizes (ne : i ≠ j) (s : Shape) (pos : 0 < s.level) (d : ℕ) :
    size (packHeader D W i j s) ≤ 16*allowance A d s + 3 ∧
      size (unpackHeader D W i j s) ≤ 16*allowance A d s + 3 := by
  let n := (layout D W i j s).grid.count
  let b := tail D i j s
  let m := 2*(s.w+1)
  have hn : 0 < n := by dsimp only [n]; rw [geometry_count]; positivity
  have hb : 0 < b := Nat.mul_pos (Nat.two_pow_pos _) s.suff_pos
  have hm : 0 < m := by dsimp [m]; omega
  have cap : n*b*m ≤ 4*allowance A d s := payload_bound D W i j ne s pos d
  have n_cap := (Nat.le_mul_of_pos_right n hb).trans ((Nat.le_mul_of_pos_right (n*b) hm).trans cap)
  have packWidth : b*m ≤ (n*b)*m :=
    (Nat.le_mul_of_pos_left (b*m) hn).trans_eq (Nat.mul_assoc n b m).symm
  have cells := Nat.le_mul_of_pos_right (n*b) hm
  have word := Nat.le_mul_of_pos_left m (Nat.mul_pos hn hb)
  change size (tally n,tally (b*m)) ≤ _ ∧ size (tally (n*b),tally m) ≤ _
  simp only [size_prod,size_tally,tally_length]; omega

end PhysicalWalshNode.SlotSwap.Rulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapRulers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One Walsh ruler generator over explicit routing parameters

Arity, batch width, both slot ordinals and reserve degree arrive on the tape
beside the node descriptor. Binary magnitudes use short words. Tally expansion
is charged separately at the size of its output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapRulers

open IntegerMultiplication Code Strip Staff Carry PhysicalWalsh PhysicalWalshNode Space

private theorem key : regime.Has input := regime.self
private theorem literals : regime.Has (fun t => (input t).1) := key.ez Easy.fst

theorem wire : regime.Has descriptor := key.ez Easy.snd
theorem arity : Realizes regime (fun t => t.a+1) := literals.ez Easy.fst
theorem batch : Realizes regime World.W := literals.ez (Easy.snd.compose Easy.fst)
theorem src : Realizes regime (fun t => t.src.val) := literals.ez ((Easy.snd.compose Easy.snd).compose Easy.fst)
theorem dst : Realizes regime (fun t => t.dst.val) :=
  literals.ez (((Easy.snd.compose Easy.snd).compose Easy.snd).compose Easy.fst)
theorem depth : Realizes regime World.depth :=
  literals.ez (((Easy.snd.compose Easy.snd).compose Easy.snd).compose Easy.snd)
theorem level : Realizes regime (fun t => t.shape.level) := wire.ez (Easy.fst.compose Easy.fst)
theorem active : Realizes regime (fun t => grow (t.a+1) t.shape.level) :=
  wire.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
theorem width : Realizes regime (fun t => t.shape.w+1) :=
  wire.ez (Easy.fst.compose (Easy.snd.compose Easy.snd))
theorem pref : Figure regime (fun t => t.shape.pref) :=
  ⟨_,wire.ez (Easy.snd.compose Easy.fst),fun t => Header.binary_value t.shape.pref⟩
theorem suff : Figure regime (fun t => t.shape.suff) :=
  ⟨_,wire.ez (Easy.snd.compose Easy.snd),fun t => Header.binary_value t.shape.suff⟩
theorem group : Figure regime (fun t => groups t.W t.shape) :=
  (Figure.natural 1).maximum (pref.quotients (Figure.of_spoken batch))

theorem slot : Realizes regime (fun t => ElementarySchedule.slotWidth (t.a+1) t.shape) := by
  have formula := (Figure.natural 2).multiplied ((Figure.of_spoken arity).repeated (level.minused (Realizes.fix 1)))
  have d : Dom regime.scale (fun t => size (tally (grow (t.a+1) t.shape.level))) := Regime.Small.extent active
  apply formula.pay (d.mono ?_)
  intro t
  have hb := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (n := t.a+1) (by omega) (Nat.sub_le t.shape.level 1))
  simp only [size_tally,tally_length, grow]; omega

theorem scale : Realizes regime (fun t => Header.scale (t.a+1) t.shape) := by
  have p := (pref.added (Figure.natural 1)).short_log
  have b := (suff.added (Figure.natural 1)).short_log
  convert ((Realizes.fix 2).times ((((level.plus active).plus width).plus p).plus b)).plus (.fix 9) using 1
  all_goals try with_reducible_and_instances rfl
  funext t; exact Header.scale_exact _ _

theorem reserve : Realizes regime (fun t => SlotSwap.reserve t.depth (t.a+1) t.shape) := by
  have wanted := depth.times (Figure.of_spoken (scale.plus (Realizes.fix 1))).short_log
  convert slot.minused (slot.minused wanted) using 1
  all_goals try with_reducible_and_instances rfl
  funext t; dsimp only [SlotSwap.reserve,Controlled.payloadBits]; omega

theorem minRealizes {u v : World → ℕ} (hu : Realizes regime u) (hv : Realizes regime v) :
    Realizes regime (fun t => min (u t) (v t)) := by
  convert hu.minused (hu.minused hv) using 1
  all_goals try with_reducible_and_instances rfl
  funext t; omega

theorem maxRealizes {u v : World → ℕ} (hu : Realizes regime u) (hv : Realizes regime v) :
    Realizes regime (fun t => max (u t) (v t)) := by
  convert (hu.minused hv).plus hv using 1
  all_goals try with_reducible_and_instances rfl
  funext t; omega

theorem geometry_has : regime.Has (fun t => (geometry t).header) := by
  have lo := minRealizes src dst
  have hi := maxRealizes src dst
  have p := group.short_log.plus (lo.times slot)
  have g := (((hi.minused lo).minused (Realizes.fix 1)).times slot).plus reserve
  exact p.pair (g.pair (slot.minused reserve))

theorem countFigure : Figure regime (fun t => (geometry t).grid.count) := by
  have p : Realizes regime (fun t => (geometry t).pre) := geometry_has.ez Easy.fst
  have g : Realizes regime (fun t => (geometry t).gap) := geometry_has.ez (Easy.snd.compose Easy.fst)
  have w : Realizes regime (fun t => (geometry t).wing) := geometry_has.ez (Easy.snd.compose Easy.snd)
  simp_rw [SlotSwap.geometry_count]
  exact (Figure.natural 2).repeated (((p.plus w).plus g).plus w)

theorem strideFigure : Figure regime (fun t =>
    SlotSwap.stride t.src t.dst t.shape (SlotSwap.reserve t.depth (t.a+1) t.shape)) := by
  have n := (((arity.minused (Realizes.fix 1)).minused (maxRealizes src dst)).times slot).plus reserve
  exact ((Figure.natural 2).repeated n).multiplied suff

theorem recordFigure : Figure regime (fun t => 2*(t.shape.w+1)) :=
  (Figure.natural 2).multiplied (Figure.of_spoken width)

theorem packMint : Mint regime packHeader :=
  (Mint.tally countFigure).pair (Mint.tally (strideFigure.multiplied recordFigure))
theorem rectMint : Mint regime rectHeader := Mint.of_has geometry_has
theorem unpackMint : Mint regime unpackHeader :=
  (Mint.tally (countFigure.multiplied strideFigure)).pair (Mint.tally recordFigure)

end PhysicalWalshCompileSwapRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapLiteral
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal specialization of a joint Walsh ruler program

The source prelude_ writes five tally constants and preserves the input node
descriptor. A single body reads this pair, so its register cutoff and the
degree of its compact setup time are independent of all five constants.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapRulers

open IntegerMultiplication Code Strip PhysicalWalsh PhysicalWalshNode CommonRegisters GeneratorSyntax
open KernelEffectiveFamily Filter

variable {Z : Type} [Codec Z]

private theorem supply {R : ℕ} (hr : 3 ≤ R) :
    Family R (fun k : Control => fun w : Header.Wire =>
      (params k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2,w)) :=
  Family.pair hr (Family.pair hr (Family.tally (by omega) _ Computable.fst)
    (Family.pair hr (Family.tally (by omega) _ (Computable.fst.comp Computable.snd))
      (Family.pair hr (Family.tally (by omega) _ (Computable.fst.comp (Computable.snd.comp Computable.snd)))
        (Family.pair hr (Family.tally (by omega) _ (Computable.fst.comp
          (Computable.snd.comp (Computable.snd.comp Computable.snd))))
          (Family.tally (by omega) _ (Computable.snd.comp
            (Computable.snd.comp (Computable.snd.comp Computable.snd)))))))) Family.identity

private theorem specialize {f : World → Z} (t extra : World → ℕ) (small : Dom regime.scale t)
    (body : Task (fun u => t u+extra u) regime.header (send ∘ f)) :
    ∃ (R d : ℕ) (c : Control → Cmd), 1 ≤ d ∧ Effective ltr c ∧ (∀ k, Within R (c k)) ∧
      Configured f extra d c := by
  obtain ⟨clock,C,small⟩ := small
  obtain ⟨cmd,K,ok⟩ := body
  obtain ⟨R,hr,hreg⟩ := ((eventually_ge_atTop 3).and (RegisterSelect.within_eventually cmd)).exists
  obtain ⟨pre,eff,correct⟩ := supply hr
  refine ⟨R,clock+1,fun k => (pre k).join cmd,by omega,eff.join (effective_const ltr cmd),
    fun k => ⟨(correct k).1,hreg⟩,?_⟩
  intro a W i j D
  let k : Control := (a+1,W,i.val,j.val,D)
  let P := size (params (a+1) W i.val j.val D)+2
  let coeff := C*P^clock
  obtain ⟨B,hB⟩ := (correct k).2
  refine ⟨B+K*(coeff+1)+K+2,fun s env r => ?_⟩
  let u : World := ⟨a,W,i,j,D,s⟩
  let H := Header.scale (a+1) s+1
  let M := H^(clock+1)
  have hm : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hH : H ≤ M := by simpa only [pow_one] using
    Nat.pow_le_pow_right (n:=H) (by dsimp [H]; omega) (by omega : 1 ≤ clock+1)
  have inputSize : regime.scale u+1 ≤ P*H := by
    change size (params (a+1) W i.val j.val D)+Header.scale (a+1) s+1+1 ≤
      (size (params (a+1) W i.val j.val D)+2)*(Header.scale (a+1) s+1)
    rw [Nat.mul_succ,Nat.add_mul]; omega
  have baseCost : t u ≤ coeff*M := by
    have hb := (small u).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left inputSize clock))
    rw [mul_pow,← Nat.mul_assoc] at hb
    exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
  have bodyCost : K*(t u+extra u+1) ≤ K*(coeff+1)*M+K*extra u := by
    rw [Nat.mul_assoc K, Nat.add_mul coeff, Nat.one_mul, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    omega
  have prefixCost := Nat.mul_le_mul_left B hH
  apply ((hB (Header.wire (a+1) s) env r).join (ok u env r)).mono
  change B*H + K*(t u+extra u+1)+2 ≤ (B+K*(coeff+1)+K+2)*(M+extra u)
  calc
    _ ≤ B*M + (K*(coeff+1)*M+K*extra u)+2 := by omega
    _ ≤ _ := by
      generalize K*(coeff+1) = J
      simp only [Nat.add_mul,Nat.mul_add]
      omega

/-- All five input parameters may vary in the generated source. The body
charges the compact polynomial setup and the actual emitted tape size. -/
theorem configuredMint {f : World → Z} (h : Mint regime f) :
    ∃ (R d : ℕ) (c : Control → Cmd), 1 ≤ d ∧ Effective ltr c ∧ (∀ k, Within R (c k)) ∧
      Configured f (size ∘ f) d c := by
  obtain ⟨t,small,body⟩ := h
  exact specialize t (size ∘ f) small body

end PhysicalWalshCompileSwapRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSound
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the exact command emitted by the prefix compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh KernelPass KernelPass.ComputableSyntax

variable {X U H R : Type}
  {m : _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Meter U}
  [Codec H]
  [Codec R]
  {l : Layout U H R}
  {u : X → U}

private theorem Scans.atInput {S T : Type} [Codec S] [Codec T] {c : Cmd} {f : S → T}
    (h : Scans c f) (a : X → S) (D : ℕ) (hd : ∀ x, size (a x) ≤ D*(m.arena (u x)+1)) :
    Runs c m 0 u (fun x => send (a x)) (fun x => send (f (a x))) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C*(D+1),fun x env t s _ p b hp => ?_⟩
  have hr : size (a x)+1 ≤ (D+1)*(m.arena (u x)+1) := by rw [Nat.succ_mul]; have := hd x; omega
  have hw := Nat.mul_le_mul_left C hr
  rw [← Nat.mul_assoc] at hw
  have ht := hw.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (m.arena_le _)))
  exact (h (a x) env p b hp).mono (by simpa using ht) (by omega) (by omega)

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryRaw
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Raw-template addressing of the named elementary XOR sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code PhysicalWalshNode
open PhysicalWalshCompileSwapRulers (World regime)
open KernelPass.ComputableSyntax KernelPass.ComputableSyntax.Packed CommonRegisters GeneratorSyntax

theorem primrec_rawKey : Primrec rawKey := by
  let T := ℕ × PhysicalWalshCompileXorSwap.Params
  have raw : Primrec (fun p : T => p.2.1) := Primrec.fst.comp Primrec.snd
  have arg : Primrec (fun p : T => p.2.2) := Primrec.snd.comp Primrec.snd
  have A := Primrec.fst.comp raw
  have parse := KernelPass.ComputableSyntax.Shape.primrec_algebra.comp A (Primrec.snd.comp raw)
  exact A.pair (((Primrec.fst.comp Primrec.fst).comp parse).pair
    ((Primrec.fst.comp arg).pair ((Primrec.snd.comp arg).pair Primrec.fst)))

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileGrade
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing a Walsh reserve degree from the runtime descriptor

A logarithmic degree gives a squared-logarithm reserve. Its value can be
supplied to the same universal header code as any literal degree, while the
physical caller retains one program for all shapes of its kernel template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileGrade
open IntegerMultiplication Code Strip Staff Carry PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileSwapRulers CommonRegisters GeneratorSyntax

theorem live_realizes : Realizes regime live := (Figure.of_spoken (scale.plus (Realizes.fix 1))).short_log

theorem regrade_input : regime.Has (input ∘ regrade) :=
  (arity.pair (batch.pair (src.pair (dst.pair live_realizes)))).pair wire

theorem mint {Z : Type} [Codec Z] {f : World → Z} (h : Mint regime f) : Mint regime (f ∘ regrade) := by
  obtain ⟨t,dt,p⟩ := h
  obtain ⟨b,db,gate⟩ := regrade_input
  have scale : Dom regime.scale (regime.scale ∘ regrade) := regrade_input.extent
  refine ⟨fun u => b u+t (regrade u),db.add ((dt.map regrade).sub scale),?_⟩
  convert gate.compose (p.on regrade) using 1
  all_goals try with_reducible_and_instances rfl
  funext u;change b u+t (regrade u) + size (f (regrade u)) = b u+(t (regrade u)+size (f (regrade u)));omega
  rfl

end PhysicalWalshCompileGrade

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapIdle
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing an empty interchange from a packed Walsh slot swap

The branch flag is computed from the unary width already in the compact
geometry. When neither wing contains a bit the underlying records retain
their physical order. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap

open IntegerMultiplication Code Strip Strip.Dims Adic Space

private theorem input_bound (t : Packet) (wide : 0 < t.width) :
    size (value t) ≤ 8*(t.volume+1) := by
  have sizeBits (l : List ℕ) : size (l.map t.bits) = l.length*(2*t.width+2)+1 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,size_cons,Bits.size_word,t.exactWidth,ih,List.length_cons,Nat.succ_mul]
      omega
  have exponent : t.geometry.pre+t.geometry.wing+t.geometry.gap+t.geometry.wing ≤ t.geometry.grid.count := by
    rw [geometry_count]; exact Nat.lt_two_pow_self.le
  have vol : t.geometry.grid.count ≤ t.volume := Nat.le_mul_of_pos_right _ wide
  simp only [value,size_prod,Geometry.header,size_tally,tally_length,sizeBits,List.length_range]
  unfold Packet.volume at vol ⊢
  ring_nf at vol ⊢
  omega

private theorem idle (t : Packet) (h : t.geometry.wing=0) :
    t.output = send (value t).2 := by
  have act (n : ℕ) : SwapOrdinal.source (2^t.geometry.wing) (room (field 2 t.geometry.gap)) 1 n = n := by
    simp [h,SwapOrdinal.source,SwapOrdinal.rank,Nat.mod_one,Nat.div_add_mod']
  unfold Packet.output value
  simp only [Function.comp_def,act]

end PhysicalWalshNode.SlotSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileRect
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the named native rectangle to a Walsh packet

The header converts each spectator width to a list of binary radix rulers.
The underlying series is the physical ordinal stream, so the record data
passes directly to the native command. Empty wings use the identity branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileRect
open IntegerMultiplication Code Strip Strip.Dims Loom Adic PhysicalWalsh
open PhysicalWalshNode PhysicalWalshNode.SlotSwap
open GeneratorSyntax CommonRegisters Filter Space
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.SlotSwap (value)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.SlotSwap (input_bound)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.SlotSwap (idle)

private theorem native_header (x : SlotSwap.Packet) :
    send (nativeHeader x.geometry.header) = (native x).description := by
  simp only [nativeHeader, Geometry.header, InterchangeROMAddress.shape_field]
  rfl

private theorem input_native (x : SlotSwap.Packet) : send (prep (value x)) = (native x).input := by
  change Tree.fork (send (nativeHeader x.geometry.header)) _ = Tree.fork (native x).description _
  rw [native_header]
  apply congrArg (Tree.fork _)
  rw [show (native x).bits = fun a => x.bits (x.geometry.grid.index a).val from rfl]
  change send ((List.range x.geometry.grid.count).map x.bits) = stripe x.geometry.grid (fun a => send (x.bits (x.geometry.grid.index a).val))
  rw [stripe_eq',SwapOrdinal.tab_range]

private theorem output_native (x : SlotSwap.Packet) : (native x).output = x.output := by
  change stripe (stock 2 _ _ [] _) (fun a => send (x.bits (x.geometry.grid.index (swapper _ _ _ a)).val)) = _
  rw [stripe_eq']
  exact congrArg send (SwapOrdinal.tab_swapped _ _ [] x.geometry.wing x.bits)

private theorem size_expand (l : Tally) : size (l.map (fun _ => tally 2)) = 6*l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,size_cons,size_tally,tally_length,List.length_cons,ih];omega

private theorem header_size (x : SlotSwap.Packet) :
    (native x).description.count+1 ≤ 4*(size x.geometry.header+1) := by
  rw [← native_header];change size (nativeHeader x.geometry.header)+1 ≤ _
  simp only [nativeHeader,Geometry.header,size_prod,size_expand,size_tally,tally_length,size_nil];omega

private theorem mass_bound (D M : ℕ) (x : SlotSwap.Packet) (fit : (size x.geometry.header+1)^D ≤ M*x.width) :
    (native x).mass D ≤ (1+4^D*M)*x.volume := by
  have pow := Nat.pow_le_pow_left (header_size x) D
  rw [Nat.mul_pow] at pow
  have bound := pow.trans (Nat.mul_le_mul_left (4^D) fit)
  change x.geometry.grid.count*(x.width+((native x).description.count+1)^D) ≤ _
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add_left bound x.width)).trans_eq
  unfold SlotSwap.Packet.volume;ring

/-- Literal command substitution leaves every layout and branch scanner fixed. -/
theorem effective {J : Type} [Primcodable J] {c : J → Cmd} (h : Effective ltr c) :
    Effective ltr (fun j => command (c j)) := by
  apply (effective_const ltr _).join
  apply KernelEffectiveFamily.effective_splitRoot _ (fun _ => effective_const _ _)
  apply KernelEffectiveFamily.effective_splitRoot _ _ (effective_const _ _)
  intro b;cases b
  · exact (effective_const ltr _).join h
  · exact effective_const ltr _

theorem registers : ∀ᶠ R in atTop, ∀ c : Cmd, Within R c → Within R (command c) := by
  filter_upwards [eventually_gt_atTop 0,RegisterSelect.within_eventually flagEasy.choose,
    RegisterSelect.within_eventually prepEasy.choose,RegisterSelect.within_eventually (Easy.snd (X:=GeometryWire) (Y:=List (List Bool))).choose] with R pos flagOK prepOK idOK
  intro c valid
  exact ⟨flagOK,RegisterWitness.splitRoot_within.mpr ⟨pos,trivial,trivial,
    RegisterWitness.splitRoot_within.mpr ⟨pos,⟨prepOK,valid⟩,idOK,trivial⟩⟩⟩

private theorem issue {I : Type} (x : I → SlotSwap.Packet) (wide : ∀ i, 0 < (x i).width)
    (T S : I → ℕ) (cost : ∀ i, (x i).volume ≤ T i) (space : ∀ i, (x i).volume ≤ S i)
    {c : Cmd} (body : let I' := {i : I // (tally (x i).geometry.wing).isEmpty=false}
      EffectiveBoundedTask.Runs c (fun i : I' => T i) (fun i => S i)
        (fun i => (native (x i)).input) (fun i => (x i).output)) :
    ClosedRuns (command c) T S (SlotSwap.Packet.input ∘ x) (SlotSwap.Packet.output ∘ x) := by
  let tag i := (tally (x i).geometry.wing).isEmpty
  have scan {A : Type} [Codec A] {f : Wire → A} (ez : Easy f) {J : Type} (v : J → I) :
      EffectiveBoundedTask.Runs ez.choose (fun j => T (v j)) (fun j => S (v j))
        (fun j => send (value (x (v j)))) (fun j => send (f (value (x (v j))))) := by
    apply (AgendaOps.easy ez (fun j => value (x (v j)))).bound 18 18 <;> intro j
    all_goals have h := input_bound _ (wide (v j)); have t := cost (v j); have s := space (v j)
    all_goals omega
  have pre := scan prepEasy (Subtype.val : {i : I // tag i=false} → I)
  have nonempty := pre.sequence (AgendaOps.conform body (fun _ => rfl) (fun _ => rfl)
    (fun i => (input_native (x i)).symm) (fun _ => rfl))
  have empty := scan (Easy.snd (X:=GeometryWire) (Y:=List (List Bool))) (Subtype.val : {i : I // tag i=true} → I)
  have equal (i : {i : I // tag i=true}) : (x i).geometry.wing=0 := by
    simpa only [tag,List.isEmpty_iff_length_eq_zero,tally_length] using i.property
  have proj := AgendaOps.conform empty (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun i=>(idle _ (equal i)).symm)
  have test := EffectiveBoundedTask.Runs.control (t:=T) (s:=S) (u:=SlotSwap.Packet.input ∘ x) (v:=SlotSwap.Packet.output ∘ x)
    tag nonempty proj
  have clean := test.bound (t':=T) (s':=S) 1 10 (fun _ => by simp) (fun i => by
    have h := input_bound _ (wide i); have b := space i
    change S i+size (value (x i))+1 ≤ 10*(S i+1);omega)
  exact (scan flagEasy id).sequence clean

private theorem volume_time {ρ : ℝ} (rate : 0 ≤ ρ) (x : SlotSwap.Packet) :
    x.volume ≤ InterchangeROMBinary.time ρ x.volume x.geometry.wing := by
  apply (Nat.cast_le (α:=ℝ)).mp
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
    (by exact_mod_cast Nat.le_add_left 1 x.geometry.wing) rate)).trans (Nat.le_ceil _)

/-- Compact Walsh geometry uses the very same reserve degree as the native
binary command. The degree-dependent radix-header expansion is constant for
a fixed emitted program. -/
theorem rectRunsScaled {c : Cmd} {ρ : ℝ} {D : ℕ} (rate : 0 ≤ ρ) (nativeRun : InterchangeROMBinary.RectPhysical c ρ D) :
    ∀ {I : Type} (data : I → SlotSwap.Packet) (M : ℕ), (∀ i, 0 < (data i).width) →
      (∀ i, (data i).geometry.wing=0 ∨ (size (data i).geometry.header+1)^D ≤ M*(data i).width) →
      ClosedRuns (command c) (fun i => InterchangeROMBinary.time ρ (data i).volume (data i).geometry.wing)
        (SlotSwap.Packet.volume ∘ data) (SlotSwap.Packet.input ∘ data) (SlotSwap.Packet.output ∘ data) := by
  intro I data M wid fit
  let T i := InterchangeROMBinary.time ρ (data i).volume (data i).geometry.wing
  let S i := (data i).volume
  apply issue data wid T S (fun i => volume_time rate _) (fun _=>le_rfl)
  let Q := {i : I // (tally (data i).geometry.wing).isEmpty=false}
  let K : ℕ := 1+4^D*M
  have bound (q : Q) : (native (data q)).mass D ≤ K*S q := by
    apply mass_bound
    apply (fit q).resolve_left
    intro h
    have b := q.property;rw [h] at b; contradiction
  have widen (q : Q) : InterchangeROMBinary.time ρ ((native (data q)).mass D) (data q).geometry.wing ≤ K*T q := by
    apply Nat.ceil_le.mpr
    let r : ℝ := (((data q).geometry.wing+1 : ℕ):ℝ)^ρ
    have hm : (((native (data q)).mass D : ℕ):ℝ) ≤ (K:ℝ)*(S q:ℝ) := by exact_mod_cast bound q
    have hr := Nat.le_ceil ((S q:ℝ)*r)
    have pr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc
      _ ≤ (K*(S q:ℝ))*r := mul_le_mul_of_nonneg_right hm pr
      _ = (K:ℝ)*((S q:ℝ)*r) := by ring
      _ ≤ K*(T q:ℝ) := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
      _ = _ := (Nat.cast_mul ..).symm
  have run : EffectiveBoundedTask.Runs c _ _ _ _ := nativeRun.on (fun q : Q => native (data q))
  exact AgendaOps.conform (run.bound (t':=fun q:Q=>T q) (s':=fun q:Q=>S q) (K+1) (K+1)
    (fun q => by have h := widen q; change InterchangeROMBinary.time ρ ((native (data q)).mass D) (data q).geometry.wing+1 ≤ (K+1)*(T q+1);rw [Nat.succ_mul,Nat.mul_succ];omega)
    (fun q => by have h := bound q;change (native (data q)).mass D+1 ≤ (K+1)*(S q+1);rw [Nat.succ_mul,Nat.mul_succ];omega))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun q => output_native _)

end PhysicalWalshCompileRect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapCodec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-width Walsh records on a binary interchange tape

The real and imaginary words are consecutive in each bitstring. They occupy
identical widths, so their boundary can be recovered by halving the length of
the stored bitstring. Both conversions run in linear time and space.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshSwapCodec

open IntegerMultiplication Code Strip Loom Space

variable {I : Type} (w : I → ℕ) (x : (i : I) → List (Dusk.Grain (w i)))

variable (b : I → ℕ) (gs : (i : I) → List (List (Dusk.Grain (w i))))
    (uniform : ∀ i g, g ∈ gs i → g.length = b i)

include uniform

omit uniform

variable (n : I → ℕ) (r : (i : I) → ℕ → Dusk.Grain (w i))

/-- A permutation of the high ordinal acts on complete suffix payloads. -/
theorem payload_map {w b : ℕ} (hb : 0 < b) (x : ℕ → Dusk.Grain w) (f : ℕ → ℕ) (n : ℕ) :
    payload b (fun k => x (f (k/b)*b+k%b)) n = payload b x (f n) := by
  unfold payload
  congr 1
  apply List.map_congr_left
  intro j hj
  have bound := List.mem_range.mp hj
  dsimp only
  rw [show (n*b+j)/b = n from by
    rw [Nat.mul_comm n b,Nat.mul_add_div hb,Nat.div_eq_of_lt bound,Nat.add_zero],Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt bound]

end PhysicalWalshSwapCodec

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapSource
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SwapWord

/-- Grouping the trailing spectator into the rectangular payload commutes
with reading back the physical source ordinal of the interchange. -/
theorem source_stride (H G B S n : ℕ) :
    SwapOrdinal.source H G (B*S) n = SwapOrdinal.source H G B (n/S)*S+n%S := by
  simp only [SwapOrdinal.source,SwapOrdinal.rank,show B*S = S*B by ring,
    ← Nat.div_div_eq_div_mul n S B,Nat.mod_mul]
  ring

/-- A rectangular interchange on the two high fields is exactly the packed
word operation, with the complete arbitrary suffix inside its low payload. -/
theorem rectangular (lo hi w : ℕ) (s : Shape) (n : ℕ) (apart : lo+w ≤ hi) :
    SwapOrdinal.source (2^w) (2^(hi-(lo+w))) (2^lo*s.suff) n = stride s (run lo hi w) n := by
  rw [source_stride]
  unfold stride
  apply congrArg (fun v => v*s.suff+n%s.suff)
  generalize n/s.suff = q
  simp only [SwapOrdinal.source,Nat.div_div_eq_div_mul, ← pow_add,
    show lo+w+(hi-(lo+w))=hi by omega]
  rfl

end PhysicalWalshNode.SwapWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapData
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Actual source ordinals and record volumes of the upper-slot interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap

open IntegerMultiplication Code Strip Strip.Dims Adic Space
open ElementarySchedule (slotWidth)

variable {a : ℕ} (W D : ℕ) (i j : Fin (a+1))

private theorem factors (s : Shape) (order : j.val < i.val) :
    let L := slotWidth (a+1) s
    let c := reserve D (a+1) s
    let lo := XorBits.offset L i+c
    let hi := XorBits.offset L j+c
    let z := geometry W i j s c
    lo+z.wing ≤ hi ∧ z.gap=hi-(lo+z.wing) ∧ stride i j s c = 2^lo*s.suff := by
  intro L c lo hi z
  have cut : c ≤ L := min_le_left ..
  have ix := i.isLt
  have jx := j.isLt
  have idx : a-i.val+1+(i.val-j.val-1)=a-j.val := by omega
  have h := congrArg (fun t => t*L) idx
  simp only [Nat.add_mul,Nat.one_mul] at h
  have mg : min i.val j.val = j.val := min_eq_right order.le
  have mx : max i.val j.val = i.val := max_eq_left order.le
  simp only [z,hi,lo,geometry,XorBits.offset,stride,trailBits,mg,mx,Nat.add_sub_cancel]
  dsimp only [L] at h cut ⊢
  omega

theorem moved_eq (s : Shape) (order : j.val < i.val) (k : ℕ) :
    let L := slotWidth (a+1) s
    let c := reserve D (a+1) s
    moved W D i j s k = SwapWord.stride s (SwapWord.run (XorBits.offset L i+c) (XorBits.offset L j+c) (L-c)) k := by
  obtain ⟨apart,gap,width⟩ := factors W D i j s order
  let c := reserve D (a+1) s
  let z := geometry W i j s c
  let b := stride i j s c
  have factor := SwapWord.source_stride (2^z.wing) (2^z.gap) 1 b k
  rw [one_mul] at factor
  change SwapOrdinal.source (2^z.wing) (room (field 2 z.gap)) 1 (k/b)*b+k%b = _
  rw [show room (field 2 z.gap)=2^z.gap from (space _).symm.trans (lineSize ..),← factor]
  dsimp only [b,c,z]
  rw [gap,width,SwapWord.rectangular _ _ _ _ _ apart]
  rfl

theorem moved_lt (s : Shape) (positive : 0 < s.level) (order : j.val < i.val) (k : ℕ)
    (hk : k<SwapPrefix.length (a+1) W s) : moved W D i j s k < SwapPrefix.length (a+1) W s := by
  let L := slotWidth (a+1) s
  let c := reserve D (a+1) s
  let lo := XorBits.offset L i+c
  let hi := XorBits.offset L j+c
  let z := geometry W i j s c
  have cut : c ≤ L := min_le_left ..
  obtain ⟨apart,_,_⟩ := factors W D i j s order
  have axes : (a+1)*L = grow (a+1) s.level := by
    dsimp [L,slotWidth,grow];rw [Nat.mul_left_comm (a+1) 2,← pow_succ',Nat.sub_add_cancel positive]
  have ix : (a-j.val)*L+L ≤ (a+1)*L := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right L (by omega)
  have inside : hi+(L-c) ≤ grow (a+1) s.level := by dsimp only [hi,XorBits.offset];omega
  have eq := (SwapWord.rectangular lo hi (L-c) s k apart).symm
  rw [moved_eq W D i j s order k,eq]
  rw [SwapPrefix.length,inner,← Nat.mul_assoc] at hk ⊢
  apply (SwapOrdinal.binary_source_lt_full lo hi (L-c) (grow (a+1) s.level) s.suff (groups W s) k s.suff_pos apart inside).mpr
  exact hk

theorem bank_volume (s : Shape) (x : Data s) (ne : i ≠ j) (hs : 0 < s.level) :
    (bank W D i j s x).volume = SwapPrefix.paddedSize (a+1) W s * (2*(s.w+1)) := by
  change (geometry _ _ _ _ _).grid.count * (stride _ _ _ _ * _) = _
  rw [← Nat.mul_assoc, volume_eq (W:=W) i j ne s hs (reserve D (a+1) s) (min_le_left ..)]
  rfl

theorem lane_volume_le (A W d : ℕ) (s : Shape) :
    (SwapPrefix.paddedSize A W s+1)*(s.w+1) ≤ 2*allowance A d s := by
  have n := (SwapPrefix.paddedSize_le A W s).trans (Nat.mul_le_mul_left 2 (SwapPrefix.length_le_count A W s))
  calc
    _ ≤ (2*(count A s+1))*(grow A s.level+s.w+1) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.le_add_right ..)

theorem bank_cost {ρ : ℝ} (nonneg : 0 ≤ ρ) (s : Shape) (x : Data s) (ne : i ≠ j) (hs : 0 < s.level) :
    let b := bank W D i j s x
    ⌈(b.volume : ℝ)*((b.geometry.wing+1:ℕ):ℝ)^ρ⌉₊+1 ≤ 5*(wideExtra ρ (a+1) s+1) := by
  intro b
  have n := (SwapPrefix.paddedSize_le (a+1) W s).trans (Nat.mul_le_mul_left 2 (SwapPrefix.length_le_count (a+1) W s))
  have volume : b.volume ≤ 4*((count (a+1) s+1)*(s.w+1)) := by
    rw [bank_volume W D i j s x ne hs]
    calc
      _ = (2*SwapPrefix.paddedSize (a+1) W s)*(s.w+1) := by ring
      _ ≤ (4*(count (a+1) s+1))*(s.w+1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have wing : b.geometry.wing+1 ≤ slotWidth (a+1) s+1 := Nat.succ_le_succ (Nat.sub_le ..)
  apply InterchangePayload.ceil_charge (C:=4)
  change (b.volume:ℝ)*((b.geometry.wing+1:ℕ):ℝ)^ρ ≤
    (4:ℝ)*(((((count (a+1) s+1)*(s.w+1):ℕ):ℝ))*((slotWidth (a+1) s+1:ℕ):ℝ)^ρ)
  rw [← mul_assoc]
  exact mul_le_mul (by exact_mod_cast volume)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast wing) nonneg) (by positivity) (by positivity)

end PhysicalWalshNode.SlotSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorSquare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable reserve independent of the native interpreter degree

When a field exceeds the square of the descriptor logarithm, its payload
absorbs every fixed polynomial up to a template-dependent constant. That
constant enlarges only the resource estimate and adds no bits to the tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorSquare
open IntegerMultiplication Code Strip Staff Carry Space Controlled XorThreshold XorReserve PhysicalWalshNode

theorem reserve_slack (D Q : ℕ) : payloadBits D Q ≤ cut Q+D^2 := by
  let z := Nat.clog 2 (Q+1)
  change D*z ≤ z^2+D^2
  rcases le_total D z with h | h
  · exact (Nat.mul_le_mul_right z h).trans (by rw [←sq]; omega)
  · exact (Nat.mul_le_mul_left D h).trans (by rw [←sq]; omega)

theorem reserve_le_extra {D Q B : ℕ} (room : cut Q ≤ B) : payloadBits D Q ≤ B+D^2 :=
  (reserve_slack D Q).trans (Nat.add_le_add_right room _)

theorem payload_slack {D Q B m : ℕ} (room : cut Q ≤ B) :
    2^(payloadBits D Q)*m ≤ 2^(D^2)*pack B m := by
  have le := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 2) (reserve_le_extra (D:=D) room))
  simpa only [XorReserve.pack,pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using le

theorem polynomial_slack {D Q B m : ℕ} (room : cut Q ≤ B) (pos : 0 < m) :
    (Q+1)^D ≤ 2^(D^2)*pack B m :=
  (payload_capacity D Q m pos).trans (payload_slack room)

end PhysicalWalsh.XorSquare

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileRectSquare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Degree-independent Walsh rectangles with a squared logarithmic reserve -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileRect
open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode PhysicalWalshNode.SlotSwap
open ElementarySchedule (slotWidth)

/-- A factor depending only on the cost degree absorbs the entire native
setup. Its value is never calculated or sent to the rectangular machine. -/
theorem square_fit_at (D a W : ℕ) (i j : Fin (a+1)) (ne : i ≠ j) (s : Shape) (step : 0 < s.level)
    (x : Data s) :
    let q := Header.scale (a+1) s
    let d := Nat.clog 2 (q+1)
    let b := bank W d i j s x
    b.geometry.wing=0 ∨ (size b.geometry.header+1)^D ≤ 2^(D^2)*b.width := by
  intro q d b
  let L := slotWidth (a+1) s
  let c := reserve d (a+1) s
  have guard : c = min L (XorSquare.cut q) := by
    simp only [c,reserve,Controlled.payloadBits,L,XorSquare.cut,d,q,pow_two]
  by_cases zero : b.geometry.wing = 0
  · exact Or.inl zero
  right
  change ¬ L-c = 0 at zero
  have cut_le : XorSquare.cut q ≤ c := by rw [guard] at zero ⊢;omega
  have lower := cut_le.trans (Nat.le_add_left c ((a+1-1-max i.val j.val)*L))
  have pos : 0 < s.suff*(2*(s.w+1)) := Nat.mul_pos s.suff_pos (by omega)
  have cap := XorSquare.polynomial_slack (D:=D) lower pos
  have header := SlotSwap.header_le (W:=W) i j ne s step c (min_le_left ..)
  apply (Nat.pow_le_pow_left (Nat.succ_le_succ header) D).trans
  simpa only [b,bank,wordWidth,stride,trailBits,XorReserve.pack,Nat.mul_assoc] using cap

end PhysicalWalshCompileRect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapCodec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two fixed programs for packing and unpacking arbitrary suffix widths -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapCodec
open IntegerMultiplication Code PhysicalWalsh PhysicalWalshSwapCodec

theorem fixed : (∃ c, Packs c) ∧ (∃ c, Unpacks c) :=
  ⟨packOrdinal Batch.w Batch.b Batch.n Batch.data Batch.npos Batch.bpos,
    unpackOrdinal Batch.w Batch.b Batch.n Batch.data Batch.npos Batch.bpos⟩

end PhysicalWalshCompileSwapCodec

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapKeys
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named ruler emitters for the three high-field interchange stages -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapKeys
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode PhysicalWalshCompileSwapRulers
open CommonRegisters GeneratorSyntax

private theorem ofConfigured {Z : Type} [Codec Z] {f : World → Z} {d : ℕ} {c : Control → Cmd}
    (h : Configured f (size ∘ f) d c) (e : ℕ) (one : 1 ≤ e) (le : d ≤ e)
    (cap : ∀ (a W : ℕ) (i j : Fin (a+1)), i ≠ j → ∀ D (t : XorInput W),
      size (f ⟨a,W,i,j,D,t.shape⟩) ≤ 20*(allowance (a+1) e t.shape+1)) :
    KeyRuns f e c := by
  intro a W i j ne D S
  obtain ⟨C,hc⟩ := h a W i j D
  let z (t : XorInput W) : World := ⟨a,W,i,j,D,t.shape⟩
  have hpow (t : XorInput W) {n : ℕ} (he : n ≤ e) : (Header.scale (a+1) t.shape+1)^n ≤ S t :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) he).trans (Nat.le_add_left ..)
  have clock : ∃ K, ∀ (t : XorInput W) env, Fits.value env (c (a+1,W,i.val,j.val,D)) 0
      (send (Header.wire (a+1) t.shape)) (send (f (z t))) (K*(S t+1)) := by
    refine ⟨C*21,fun t env r => (hc t.shape env r).mono ?_⟩
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have q := hpow t le
    have out := cap a W i j ne D t
    change size (f (z t)) ≤ 20*(S t+1) at out
    change _+size (f (z t)) ≤ _
    omega
  exact (EffectiveBoundedTask.Runs.of_time clock).bound 1 2 (fun _ => by simp) (fun t => by
    have q := hpow t one
    rw [pow_one] at q
    change Header.scale (a+1) t.shape+S t+1 ≤ 2*(S t+1)
    omega)

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.SlotSwap.Rulers (header_sizes)

/-- Choose the three emitted programs and one degree before fixing a shape,
a slot pair, or the degree used for the low-bit reserve. -/
theorem compileAt (g : World → ℕ)
    (pm : Mint regime (packHeader ∘ setGrade g))
    (rm : Mint regime (rectHeader ∘ setGrade g))
    (um : Mint regime (unpackHeader ∘ setGrade g)) : ∃ (pk rc up : Control → Cmd) (d R : ℕ), Effective ltr pk ∧ Effective ltr rc ∧ Effective ltr up ∧
    (∀ k, Within R (pk k) ∧ Within R (rc k) ∧ Within R (up k)) ∧ 1 ≤ d ∧
    KeyRuns (packHeader ∘ setGrade g) d pk ∧ KeyRuns (rectHeader ∘ setGrade g) d rc ∧ KeyRuns (unpackHeader ∘ setGrade g) d up := by
  obtain ⟨Rp,dp,pk,hp,ep,rp,cp⟩ := configuredMint pm
  obtain ⟨Rr,dr,rc,_,er,rr,cr⟩ := configuredMint rm
  obtain ⟨Ru,du,up,_,eu,ru,cu⟩ := configuredMint um
  let d := max dp (max dr du)
  have pd : dp ≤ d := le_max_left ..
  have rd : dr ≤ d := (le_max_left ..).trans (le_max_right ..)
  have ud : du ≤ d := (le_max_right ..).trans (le_max_right ..)
  let R := max Rp (max Rr Ru)
  have pR : Rp ≤ R := le_max_left ..
  have rR : Rr ≤ R := (le_max_left ..).trans (le_max_right ..)
  have uR : Ru ≤ R := (le_max_right ..).trans (le_max_right ..)
  have hd := hp.trans pd
  refine ⟨pk,rc,up,d,R,ep,er,eu,fun k => ⟨RegisterSelect.within_mono pR _ (rp k),
    RegisterSelect.within_mono rR _ (rr k),RegisterSelect.within_mono uR _ (ru k)⟩,hd,
    ofConfigured cp d hd pd ?_,ofConfigured cr d hd rd ?_,ofConfigured cu d hd ud ?_⟩
  · intro a W i j ne D t
    let E := g ⟨a,W,i,j,D,t.shape⟩
    have := (header_sizes E W i j ne t.shape t.positive d).1
    change size (SlotSwap.Rulers.packHeader E W i j t.shape) ≤ _
    omega
  · intro a W i j ne D t
    let E := g ⟨a,W,i,j,D,t.shape⟩
    have := SlotSwap.header_le (W:=W) i j ne t.shape t.positive (SlotSwap.reserve E _ t.shape) (min_le_left ..)
    have ineq : (Header.scale (a+1) t.shape+1)^1 ≤ allowance (a+1) d t.shape :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) hd).trans (Nat.le_add_left ..)
    rw [pow_one] at ineq
    change size (SlotSwap.geometry W i j t.shape (SlotSwap.reserve E (a+1) t.shape)).header ≤ _
    omega
  · intro a W i j ne D t
    let E := g ⟨a,W,i,j,D,t.shape⟩
    have := (header_sizes E W i j ne t.shape t.positive d).2
    change size (SlotSwap.Rulers.unpackHeader E W i j t.shape) ≤ _
    omega

end PhysicalWalshCompileSwapKeys

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supplying a generated local header to an ordered Walsh pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapStage

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshCompile
open KernelEffectiveFamily (leftCmd)
open CommonRegisters GeneratorSyntax Filter

theorem exists_frame : ∃ (F : Frame) (R : ℕ), Legal F R := by
  obtain ⟨p,h⟩ := exists_scanner (show Easy retain from Easy.identity.pair Easy.fst)
  obtain ⟨q,g⟩ := exists_scanner (Easy.exchange (X:=Tree) (Y:=Tree))
  obtain ⟨R,pos,rp,rq⟩ := ((eventually_gt_atTop 0).and ((RegisterSelect.within_eventually p).and (RegisterSelect.within_eventually q))).exists
  exact ⟨⟨p,q⟩,R,pos,rp,rq,h,g⟩

theorem Frame.effective_supply {I : Type} [Primcodable I] (F : Frame) {k c : I → Cmd}
    (ek : Effective ltr k) (ec : Effective ltr c) : Effective ltr (fun i => F.supply (k i) (c i)) :=
  ((effective_const ltr F.keep).join (KernelEffectiveFamily.effective_left
    ((KernelEffectiveFamily.effective_left ek).join ec))).join (effective_const ltr F.swap)

theorem Legal.within_supply {R M : ℕ} {F : Frame} (hf : Legal F R) (le : R≤M) {k c : Cmd}
    (hk : Within M k) (hc : Within M c) : Within M (F.supply k c) :=
  ⟨⟨RegisterSelect.within_mono le _ hf.keepReg,KernelEffectiveFamily.within_left (hf.positive.trans_le le)
    ⟨KernelEffectiveFamily.within_left (hf.positive.trans_le le) hk,hc⟩⟩,RegisterSelect.within_mono le _ hf.swapReg⟩

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile (Scans.atInput)

/-- Both the key emitter and the stage see their original inputs. Only the
outer header remains parked while the stage runs. -/
theorem Legal.supply_runs {I : Type} {R : ℕ} {F : Frame} (hf : Legal F R)
    {T S : I → ℕ} (cost : ∀ i,S i ≤ T i) {h k x y : I → Tree} {key body : Cmd}
    (keyRun : ClosedRuns key S S h k) (bodyRun : ClosedRuns body T S (fun i => .fork (k i) (x i)) y) :
    ClosedRuns (F.supply key body) T S (fun i => .fork (h i) (x i)) (fun i => .fork (h i) (y i)) := by
  let m : Meter I := ⟨T,S,cost,fun _ _ _ _ => True⟩
  obtain ⟨C,ch⟩ := (show BoundedTask S S h k from ⟨key,keyRun⟩).endpointSize
  obtain ⟨D,dr⟩ := (show BoundedTask T S (fun i => .fork (k i) (x i)) y from ⟨body,bodyRun⟩).endpointSize
  have head (i) : (h i).count ≤ C*(S i+1) := (Nat.le_max_left ..).trans (ch i)
  have row (i) : (x i).count ≤ D*(S i+1) := by
    have inBound := (Nat.le_max_left ..).trans (dr i); change (k i).count+(x i).count+1 ≤ _ at inBound; omega
  have out (i) : (y i).count ≤ D*(S i+1) := (Nat.le_max_right ..).trans (dr i)
  have prep := Scans.atInput (m:=m) (u:=id) hf.save (fun i => (h i,x i)) (C+D+1) (fun i => by
    change (h i).count+(x i).count+1 ≤ (C+D+1)*(S i+1)
    have := head i; have := row i; simp only [Nat.add_mul,Nat.one_mul]; omega)
  have runK : PhysicalWalsh.Runs key m 0 id h k := PhysicalWalsh.Runs.closed (keyRun.mono cost (fun _ => le_rfl))
  have runB : PhysicalWalsh.Runs body m 0 id (fun i => .fork (k i) (x i)) y := PhysicalWalsh.Runs.closed bodyRun
  have inside := (runK.left x D row).seq runB
  have swap := Scans.atInput (m:=m) (u:=id) hf.exchange (fun i => (y i,h i)) (C+D+1) (fun i => by
    change (y i).count+(h i).count+1 ≤ (C+D+1)*(S i+1)
    have := head i; have := out i; simp only [Nat.add_mul,Nat.one_mul]; omega)
  have whole := (prep.seq (inside.left h C head)).seq swap
  obtain ⟨K,run⟩ := whole
  refine ⟨K,?_⟩
  intro i env park b hb
  change BoundedFits env _ (pile 0 (send (h i,x i)) park) (pile 0 (send (y i,h i).swap) park) _ _ _
  simpa only [m,Nat.zero_mul,Nat.add_zero,id_eq,Frame.supply,KernelEffectiveFamily.leftCmd] using run i env 0 0 trivial park b hb

end PhysicalWalshCompileSwapStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapPadded
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The generated high-field interchange on a padded Walsh row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapPadded

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open PhysicalWalshNode.SlotSwap (Packet wideExtra)
open PhysicalWalshCompileSwapRulers (Control World)
open PhysicalWalshCompileSwapKeys (setGrade)
open CommonRegisters GeneratorSyntax Filter

private theorem assemble (g : World → ℕ) {R a W D d : ℕ} {frame : PhysicalWalshCompileSwapStage.Frame}
    (hf : PhysicalWalshCompileSwapStage.Legal frame R) {pk rc up : Control → Cmd}
    (hpk : PhysicalWalshCompileSwapKeys.KeyRuns (PhysicalWalshCompileSwapRulers.packHeader ∘ setGrade g) d pk)
    (hrc : PhysicalWalshCompileSwapKeys.KeyRuns (PhysicalWalshCompileSwapRulers.rectHeader ∘ setGrade g) d rc)
    (hup : PhysicalWalshCompileSwapKeys.KeyRuns (PhysicalWalshCompileSwapRulers.unpackHeader ∘ setGrade g) d up)
    {pack unpack rect : Cmd} (hp : PhysicalWalshCompileSwapCodec.Packs pack) (hu : PhysicalWalshCompileSwapCodec.Unpacks unpack)
    {ρ : ℝ} (nonneg : 0 ≤ ρ) (i j : Fin (a+1)) (order : j.val < i.val)
    (hr : RectOn g W D ρ i j rect) :
    Padded g W D d ρ i j (build frame pk rc up pack unpack rect (a+1,W,i.val,j.val,D)) := by
  intro x S row
  let T (t : XorInput W) := S t + wideExtra ρ (a+1) t.shape
  have cost (t : XorInput W) : S t ≤ T t := Nat.le_add_right ..
  let k : Control := (a+1,W,i.val,j.val,D)
  let key (t : XorInput W) := Header.wire (a+1) t.shape
  let E (t : XorInput W) := atShape g W D i j t.shape
  let c (t : XorInput W) := SlotSwap.reserve (E t) (a+1) t.shape
  let z (t : XorInput W) := SlotSwap.geometry W i j t.shape (c t)
  let b (t : XorInput W) := SlotSwap.stride i j t.shape (c t)
  let n (t : XorInput W) := (z t).grid.count
  let y (t : XorInput W) := x t ∘ SlotSwap.moved W (atShape g W D i j t.shape) i j t.shape
  let bank (t : XorInput W) := SlotSwap.bank W (E t) i j t.shape (x t)
  have ne : i ≠ j := fun eq => (Nat.ne_of_lt order) (congrArg Fin.val eq.symm)
  have hn (t) : 0 < n t := by change 0 < (z t).grid.count; rw [SlotSwap.geometry_count]; positivity
  have hb (t) : 0 < b t := Nat.mul_pos (Nat.two_pow_pos _) t.shape.suff_pos
  let batch (f : (t : XorInput W) → Data t.shape) (t : XorInput W) : PhysicalWalshCompileSwapCodec.Batch :=
    ⟨t.shape.w,b t,n t,hb t,hn t,f t⟩
  have volume (t) : n t*b t = SwapPrefix.paddedSize (a+1) W t.shape :=
    SlotSwap.volume_eq (W:=W) i j ne t.shape t.positive (c t) (min_le_left ..)
  have size (t) : (n t*b t+1)*(t.shape.w+1) ≤ 2*S t := by
    rw [volume t]; exact SlotSwap.lane_volume_le _ _ d _
  have wrapCodec {cmd : Cmd} {q r : XorInput W → Tree}
      (h : ClosedRuns cmd (fun t : XorInput W => (n t*b t+1)*(t.shape.w+1))
        (fun t => (n t*b t+1)*(t.shape.w+1)) q r) : ClosedRuns cmd T S q r := by
    apply EffectiveBoundedTask.Runs.bound h 2 2 <;> intro t <;> have := size t <;> have := cost t <;> omega
  have packRun := hf.supply_runs cost (hpk a W i j ne D) (wrapCodec (hp.on (batch x)))
  have unpackRun := hf.supply_runs cost (hup a W i j ne D) (wrapCodec (hu.on (batch y)))
  have rectRun := hr x
  have actual : ClosedRuns rect T S (Packet.input ∘ bank) (Packet.output ∘ bank) := by
    apply EffectiveBoundedTask.Runs.bound rectRun 5 4 <;> intro t
    · have h := SlotSwap.bank_cost W (E t) i j nonneg t.shape (x t) ne t.positive
      exact h.trans (Nat.mul_le_mul_left 5 (Nat.succ_le_succ (Nat.le_add_left ..)))
    · have h := SlotSwap.lane_volume_le (a+1) W d t.shape
      change (SlotSwap.bank W (E t) i j t.shape (x t)).volume+1 ≤ 4*(S t+1)
      rw [SlotSwap.bank_volume W (E t) i j _ _ ne t.positive]
      change (SwapPrefix.paddedSize (a+1) W t.shape+1)*(t.shape.w+1) ≤ 2*S t at h
      ring_nf at h ⊢
      omega
  have perm (t) : (bank t).output = send (batch y t).packed := by
    apply congrArg send
    apply List.map_congr_left
    intro l _
    exact (PhysicalWalshSwapCodec.payload_map (hb t) (x t) (SlotSwap.wingSource (z t)) l).symm
  have pass : ClosedRuns rect T S
      (fun t => .fork (send (z t).header) (send (batch x t).packed)) (fun t => send (batch y t).packed) := by
    rw [← show (Packet.output ∘ bank) = fun t => send (batch y t).packed from funext perm]
    exact actual
  have rectStage := hf.supply_runs cost (hrc a W i j ne D) pass
  have combine := EffectiveBoundedTask.Runs.sequence packRun (EffectiveBoundedTask.Runs.sequence rectStage unpackRun)
  have batches (f : (t : XorInput W) → Data t.shape) (t : XorInput W) : (batch f t).stream = row t (f t) := by
    change (List.range (n t*b t)).map _ = _
    rw [volume t]; rfl
  change ClosedRuns _ T S (fun t => send (key t,(batch x t).stream)) (fun t => send (key t,(batch y t).stream)) at combine
  simpa only [batches,build,T,key,y] using combine

/-- Insert a rectangular routine in the two fixed record codecs. The family
of source files is computable jointly in that routine and the five literals. -/
theorem compile (g : World → ℕ)
    (pm : Mint PhysicalWalshCompileSwapRulers.regime (PhysicalWalshCompileSwapRulers.packHeader ∘ setGrade g))
    (rm : Mint PhysicalWalshCompileSwapRulers.regime (PhysicalWalshCompileSwapRulers.rectHeader ∘ setGrade g))
    (um : Mint PhysicalWalshCompileSwapRulers.regime (PhysicalWalshCompileSwapRulers.unpackHeader ∘ setGrade g))
    {J : Type} [Primcodable J] (rect : J → Cmd) (eff : Effective ltr rect)
    (B : ℕ) (regs : ∀ j, Within B (rect j)) :
    ∃ (emit : J × Control → Cmd) (R d : ℕ), Effective ltr emit ∧ (∀ p, Within R (emit p)) ∧ 1 ≤ d ∧
      ∀ (p : J) (a W D : ℕ) (ρ : ℝ), 0 ≤ ρ →
        ∀ i j : Fin (a+1), j.val < i.val → RectOn g W D ρ i j (rect p) → Padded g W D d ρ i j (emit (p,a+1,W,i.val,j.val,D)) := by
  obtain ⟨F,L,hF⟩ := PhysicalWalshCompileSwapStage.exists_frame
  obtain ⟨pk,rc,up,d,H,ep,ec,eu,hs,hd,hp,hr,hu⟩ := PhysicalWalshCompileSwapKeys.compileAt g pm rm um
  obtain ⟨⟨pack,hPack⟩,⟨unpack,hUnpack⟩⟩ := PhysicalWalshCompileSwapCodec.fixed
  obtain ⟨R,lR,hR,bR,pr,ur⟩ := ((eventually_ge_atTop L).and ((eventually_ge_atTop H).and
    ((eventually_ge_atTop B).and ((RegisterSelect.within_eventually pack).and
    (RegisterSelect.within_eventually unpack))))).exists
  refine ⟨fun p => build F pk rc up pack unpack (rect p.1) p.2,R,d,
    (F.effective_supply (ep.comp Computable.snd) (effective_const _ pack)).join
      ((F.effective_supply (ec.comp Computable.snd) (eff.comp Computable.fst)).join
       (F.effective_supply (eu.comp Computable.snd) (effective_const _ unpack))),?_,hd,?_⟩
  · intro p
    obtain ⟨p₁,p₂,p₃⟩ := hs p.2
    exact ⟨hF.within_supply lR (RegisterSelect.within_mono hR _ p₁) pr,
      hF.within_supply lR (RegisterSelect.within_mono hR _ p₂) (RegisterSelect.within_mono bR _ (regs p.1)),
      hF.within_supply lR (RegisterSelect.within_mono hR _ p₃) ur⟩
  · intro p a W D ρ nonneg i j order engine
    exact assemble g hF hp hr hu hPack hUnpack nonneg i j order engine

end PhysicalWalshCompileSwapPadded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapPrefixCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective prefix extension and truncation for a Walsh lane

A shared program reads the radix and fanout beside the node descriptor,
computes the exact two row counts in binary, and materializes the required
tallies. Specialization to a candidate writes just its two literals.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SwapPrefixCmd

open IntegerMultiplication Code Space Strip Carry Staff PhysicalWalsh
open CommonRegisters GeneratorSyntax SwapPrefix

theorem effective_pre : Effective ltr pre := ParamLiterals.effective _
theorem effective_post : Effective ltr post := ParamLiterals.effective _

theorem within : ∃ R, 0 < R ∧ ∀ p, Within R (pre p) ∧ Within R (post p) := by
  obtain ⟨R,hr,hp,hc⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and ((RegisterSelect.within_eventually
    (interpreter true).choose).and (RegisterSelect.within_eventually (interpreter false).choose))).exists
  exact ⟨R,hr,fun _ => ⟨ParamLiterals.within hr hp _ _,ParamLiterals.within hr hc _ _⟩⟩

private theorem specialize {I : Type} (pad : Bool) (A W : ℕ) (s : I → Shape) (x : (i:I) → Data (s i)) :
    let f i : Frame := ⟨⟨A,W,s i⟩,x i⟩
    ClosedRuns (command pad (A,W)) (allowance A degree ∘ s) (allowance A degree ∘ s)
      (source pad ∘ f) (dest pad ∘ f) := by
  intro f
  let b i := budget d₀ (f i)
  let t i := b i + (source pad (f i)).count
  have run : EffectiveBoundedTask.Runs (interpreter pad).choose b b
      (fun i => .fork (ParamLiterals.literal A W) (source pad (f i))) (dest pad ∘ f) :=
    EffectiveBoundedTask.Runs.on (interpreter pad).choose_spec f
  have monotone : ∀ i, b i ≤ t i := fun _ => Nat.le_add_right ..
  have emitted := ParamLiterals.runs A W (run.mono monotone monotone) (fun i => Nat.le_add_left ..)
  let P := size (tally A,tally W)+2
  let K := P^d₀+P+2
  have step (i : I) : t i+1 ≤ (25*K+30)*(allowance A degree (s i)+1) := by
    let H := Header.scale A (s i)+1
    let B := allowance A degree (s i)
    have metaSize : regime.scale (f i).toWorld+1 ≤ P*H := by
      change size (tally A,tally W)+Header.scale A (s i)+1+1 ≤ (size (tally A,tally W)+2)*(Header.scale A (s i)+1)
      rw [Nat.mul_succ,Nat.add_mul]; omega
    have grow : H^d₀ ≤ H^degree := Nat.pow_le_pow_right (by dsimp [H]; omega) (Nat.le_succ _)
    have power : H^degree ≤ B := Nat.le_add_left ..
    have hbase : H ≤ B := (show H ≤ H^degree by simpa using
      (Nat.pow_le_pow_right (n:=H) (by dsimp [H]; omega) (show 1 ≤ degree by unfold degree; omega))).trans power
    have compact : (regime.scale (f i).toWorld+1)^d₀ ≤ P^d₀*B := by
      exact (Nat.pow_le_pow_left metaSize _).trans ((mul_pow ..).le.trans (Nat.mul_le_mul_left _ (grow.trans power)))
    have base : allowance A 1 (s i) ≤ B := allowance_mono (show 1 ≤ degree by unfold degree; omega) _
    have coeff : regime.scale (f i).toWorld+1 ≤ P*B := metaSize.trans (Nat.mul_le_mul_left _ hbase)
    have initialCost : b i ≤ K*B := by
      change (regime.scale (f i).toWorld+1)^d₀+regime.scale (f i).toWorld+allowance A 1 (s i) ≤ (P^d₀+P+2)*B
      rw [Nat.add_mul,Nat.add_mul]; omega
    have payload : (source pad (f i)).count ≤ 18*b i+2 := by
      let q := if pad then N else M
      have fit : q (f i) ≤ M (f i) := by cases pad <;> simp [q,length_le,N,M]
      have rs := rowSize d₀ (f i) (q (f i)) fit (f i).x
      have h := wireSize d₀ (f i)
      change size (desc (f i).toWorld)+size (stream (q (f i)) (f i).x)+1 ≤ 18*budget d₀ (f i)+2
      omega
    change b i+(source pad (f i)).count+1 ≤ (25*K+30)*(B+1)
    rw [Nat.add_mul,Nat.mul_assoc, Nat.mul_succ K]; omega
  exact emitted.bound _ _ step step

theorem pre_runs {I : Type} (A W : ℕ) (s : I → Shape) (x : (i:I) → Data (s i)) :
    ClosedRuns (pre (A,W)) (allowance A degree ∘ s) (allowance A degree ∘ s)
      (fun i => send (Header.wire A (s i),laneFlat A W (s i) (x i)))
      (fun i => send (Header.wire A (s i),stream (paddedSize A W (s i)) (extend A W (s i) (x i)))) :=
  specialize true A W s x

theorem post_runs {I : Type} (A W : ℕ) (s : I → Shape) (x : (i:I) → Data (s i)) :
    ClosedRuns (post (A,W)) (allowance A degree ∘ s) (allowance A degree ∘ s)
      (fun i => send (Header.wire A (s i),stream (paddedSize A W (s i)) (x i)))
      (fun i => send (laneFlat A W (s i) (x i))) :=
  specialize false A W s x

end PhysicalWalshNode.SwapPrefixCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapUpper
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An effective upper-field rectangle on a compact Walsh lane

The runtime header sets the reserved suffix to the smaller of the slot width
and the squared logarithm of the compact input size. Every native rectangle
degree can use this single program, including on the finite small-width range.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapUpper

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileXorRoute (Flat)
open PhysicalWalshCompileXorSwap (Params)
open PhysicalWalshCompileSwapPadded (Padded RectOn)
open PhysicalWalshCompileSwapRulers (Control)
open CommonRegisters GeneratorSyntax Filter
open KernelPass.ComputableSyntax (Op Packed)

private theorem rect_on {a W : ℕ} (i j : Fin (a+1)) (ne : i ≠ j) {ρ : ℝ} (nonneg : 0 ≤ ρ) {D : ℕ}
    {c : Cmd} (native : InterchangeROMBinary.RectPhysical c ρ D) :
    RectOn PhysicalWalshCompileGrade.live W 0 ρ i j (PhysicalWalshCompileRect.command c) := by
  intro x bank
  apply PhysicalWalshCompileRect.rectRunsScaled nonneg native bank (2^(D^2))
  · intro t
    change 0 < SlotSwap.stride i j t.shape _ * (2*(t.shape.w+1))
    exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) t.shape.suff_pos) (by omega)
  · exact fun t => PhysicalWalshCompileRect.square_fit_at D a W i j ne _ t.positive (x t)

private theorem whole {a W d e : ℕ} {ρ : ℝ} {i j : Fin (a+1)} (less : j.val < i.val) {body : Cmd}
    (run : Padded PhysicalWalshCompileGrade.live W 0 d ρ i j body) (large : max d SwapPrefixCmd.degree ≤ e) :
    Flat (a:=a) (W:=W) (nodeScan a W e (SlotSwap.wideExtra ρ (a+1))) (nodeArena a W e)
      (Route.upperSwap (cut (a+1)) i j) (route body (a+1,W,i.val,j.val,0)) := by
  let A := a+1
  let s := @XorInput.shape W
  let x (t : XorInput W) := SwapPrefix.extend A W (s t) t.row
  let E t := Nat.clog 2 (Header.scale A (s t)+1)
  let y (t : XorInput W) := x t ∘ SlotSwap.moved W (E t) i j (s t)
  let T t := nodeScan a W e (SlotSwap.wideExtra ρ A) (s t)
  let S t := nodeArena a W e (s t)
  have cap {b : ℕ} (he : b ≤ e) (t : XorInput W) : allowance A b (s t) ≤ S t :=
    (allowance_mono he _).trans (le_max_left ..)
  have cost (t : XorInput W) : S t ≤ T t := Nat.le_add_right ..
  have hpad := cap ((le_max_right ..).trans large)
  have hbody := cap ((le_max_left ..).trans large)
  have first := (SwapPrefixCmd.pre_runs A W s (fun t => t.row)).mono (fun t => (hpad t).trans (cost t)) hpad
  have last := (SwapPrefixCmd.post_runs A W s y).mono (fun t => (hpad t).trans (cost t)) hpad
  have middle := (run x).mono (time':=T) (space':=S) (fun t => Nat.add_le_add_right (hbody t) _) hbody
  have full := EffectiveBoundedTask.Runs.sequence first (EffectiveBoundedTask.Runs.sequence middle last)
  have eq (t : XorInput W) : laneFlat A W (s t) (y t) = laneFlat A W (s t) (Route.upperSwap (cut A) i j (s t) t.row) := by
    apply List.map_congr_left
    intro n mem
    have inside := SlotSwap.moved_lt W (E t) i j (s t) t.positive less n (List.mem_range.mp mem)
    change Dusk.mark (SwapPrefix.extend A W (s t) t.row (SlotSwap.moved W (E t) i j (s t) n)) = _
    rw [SwapPrefix.extend,ite_eq_left inside,SlotSwap.moved_eq W (E t) i j (s t) less n]
    rfl
  change ClosedRuns _ T S _ (fun t => send (laneFlat A W (s t) (y t))) at full
  simpa only [eq,Flat,route,AW,A,s,T,S] using full

/-- Source for every legal upper swap, jointly in the native rectangle source
index, raw template, and two axes. The native complexity degree serves only
in the correctness proof and can vary across candidates. -/
theorem compileSquare_q684_oai {J : Type} [Primcodable J] (c : J → Cmd) (eff : Effective ltr c)
    (B : ℕ) (regs : ∀ j, Within B (c j)) :
    ∃ (upper : J × Params → Cmd) (R d : ℕ), Effective ltr upper ∧ (∀ k, Within R (upper k)) ∧
      ∀ p a W (ops : List Op), (Packed.decode (a+1) ops).i = W → ∀ (e : ℕ), d ≤ e →
        ∀ (ρ : ℝ) (D : ℕ), 0 ≤ ρ → InterchangeROMBinary.RectPhysical (c p) ρ D →
        ∀ i j : Fin (a+1), j < i → Flat (a:=a) (W:=W) (nodeScan a W e (SlotSwap.wideExtra ρ (a+1)))
          (nodeArena a W e) (Route.upperSwap (cut (a+1)) i j) (upper (p,(a+1,ops),i.val,j.val)) := by
  obtain ⟨L,bL,rectReg⟩ := ((eventually_ge_atTop B).and PhysicalWalshCompileRect.registers).exists
  obtain ⟨cmd,F,d,emit,cmdReg,_,runs⟩ := PhysicalWalshCompileSwapPadded.compile PhysicalWalshCompileGrade.live
    (PhysicalWalshCompileGrade.mint PhysicalWalshCompileSwapRulers.packMint)
    (PhysicalWalshCompileGrade.mint PhysicalWalshCompileSwapRulers.rectMint)
    (PhysicalWalshCompileGrade.mint PhysicalWalshCompileSwapRulers.unpackMint)
    (fun p => PhysicalWalshCompileRect.command (c p)) (PhysicalWalshCompileRect.effective eff) L
    (fun p => rectReg _ (RegisterSelect.within_mono bL _ (regs p)))
  obtain ⟨H,_,hreg⟩ := SwapPrefixCmd.within
  let key (p : J × Params) := PhysicalWalshCompileElementaryRelease.rawKey (0,p.2)
  have hk : Computable key := PhysicalWalshCompileElementaryRelease.primrec_rawKey.to_comp.comp ((Computable.const 0).pair Computable.snd)
  have dims : Computable (fun p => AW (key p)) := (Computable.fst.comp hk).pair ((Computable.fst.comp Computable.snd).comp hk)
  let source (p : J × Params) := route (cmd (p.1,key p)) (key p)
  have e₁ : Effective ltr (fun p => SwapPrefixCmd.pre (AW (key p))) := SwapPrefixCmd.effective_pre.comp dims
  have e₂ : Effective ltr (fun p => cmd (p.1,key p)) := emit.comp (Computable.fst.pair hk)
  have e₃ : Effective ltr (fun p => SwapPrefixCmd.post (AW (key p))) := SwapPrefixCmd.effective_post.comp dims
  refine ⟨source,max H F,max d SwapPrefixCmd.degree,e₁.join (e₂.join e₃),?_,?_⟩
  · intro p
    exact ⟨RegisterSelect.within_mono (le_max_left ..) _ (hreg _).1,
      RegisterSelect.within_mono (le_max_right ..) _ (cmdReg _),RegisterSelect.within_mono (le_max_left ..) _ (hreg _).2⟩
  · intro p a W ops hW e he ρ D nonneg native i j lt
    have run := runs p a W 0 ρ nonneg i j lt (rect_on i j (ne_of_gt lt) nonneg native)
    dsimp only [source,key,PhysicalWalshCompileElementaryRelease.rawKey]
    rw [← Packed.decode_shape,show (Packed.decode (a+1) ops).shape.1.1 = W from hW]
    exact whole lt run he

end PhysicalWalshCompileSwapUpper

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.PhysicalWalshCompileSwapUpper.compileSquare_q684_oai := @OAI.Computability.NearSquareRoot.PhysicalWalshCompileSwapUpper.compileSquare_q684_oai
